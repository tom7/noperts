module

public import Compact.Main
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The reduction for solids with the rotations of the icosahedron

`icosa_reduces`: the domain `Symmetry.icosa` is enough for every group that contains two rotations, `fifthTurn` around the axis `(0, 1, φ)` and `thirdTurn`, the cyclic shift of
the coordinates. They generate the group of the 60 rotations of an icosahedron, but nothing here needs that: the other rotations in the proof are products of these two. The group
can also have reflections, and then a smaller domain would be enough.

It is simplest to multiply quaternions, of any length (`Turns`). Each of the six fivefold axes `a` gives `|a · u| ≤ (φ - 1) |q₀|` for the relative rotation, and the inequalities
of `Symmetry.icosa` follow from these. For the view, three half-turns `h` are used. Since a view has no sign, `-h` is as good as `h`, and it is a reflection. The three
mirrors bound the domain.
-/

namespace Compact

open scoped Matrix

/-- The golden ratio. -/
noncomputable def golden : ℝ := (1 + √5) / 2

local notation "φ" => golden

theorem golden_sq : φ ^ 2 = φ + 1 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold golden; linarith

theorem golden_one_lt : 1 < φ := by
  have := Real.lt_sqrt (x := 1) (y := 5) (by norm_num) |>.mpr (by norm_num)
  unfold golden; linarith

theorem golden_pos : 0 < φ := one_pos.trans golden_one_lt
theorem golden_lower : 144 / 89 ≤ φ := by nlinarith [golden_sq, golden_one_lt]
theorem golden_upper : φ ≤ 89 / 55 := by nlinarith [golden_sq, golden_one_lt]

/-- The inequalities of `Symmetry.icosa` for two axes, from the true ones. -/
theorem cell_of_axes {t a b : ℝ} (h1 : |a + φ * b| ≤ (φ - 1) * |t|) (h2 : |a - φ * b| ≤ (φ - 1) * |t|) : |55 * a + 89 * b| ≤ 34 * |t| ∧ |55 * a - 89 * b| ≤ 34 * |t| := by
  have g := golden_lower
  have g' := golden_upper
  rw [abs_le] at h1 h2
  have ht := abs_nonneg t
  -- `|b| ≤ (2 - φ) |t|`
  have hb : |b| ≤ (2 - φ) * |t| := by
    have e : (φ - 1) * |t| = φ * ((2 - φ) * |t|) := by linear_combination (|t|) * golden_sq
    rw [e] at h1 h2
    rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ golden_pos <;> linarith
  rw [abs_le] at hb
  have c1 := mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr (show 55 * φ ≤ 89 by linarith))
  have c2 := mul_le_mul_of_nonneg_left hb.1 (sub_nonneg.mpr (show 55 * φ ≤ 89 by linarith))
  have c3 : (55 * (φ - 1) + (89 - 55 * φ) * (2 - φ)) * |t| ≤ 34 * |t| := by
    refine mul_le_mul_of_nonneg_right ?_ ht
    linarith [golden_sq]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-! ### Rotations and quaternions -/

/-- The rotation with the quaternion `q₀ + u` is in `G`. -/
def Turns (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := 0 < qsq q₀ u ∧ (qsq q₀ u)⁻¹ • turnMat q₀ u ∈ G

variable {G : Set (Matrix (Fin 3) (Fin 3) ℝ)} {p₀ q₀ : ℝ} {u v : Fin 3 → ℝ}

theorem turnMat_mul (p₀ q₀ : ℝ) (u v : Fin 3 → ℝ) : turnMat p₀ u * turnMat q₀ v = turnMat (p₀ * q₀ - u ⬝ᵥ v) (p₀ • v + q₀ • u + u ⨯₃ v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, crossProduct] <;> ring

theorem qsq_mul (p₀ q₀ : ℝ) (u v : Fin 3 → ℝ) : qsq (p₀ * q₀ - u ⬝ᵥ v) (p₀ • v + q₀ • u + u ⨯₃ v) = qsq p₀ u * qsq q₀ v := by
  simp [qsq, dotProduct, Fin.sum_univ_three, crossProduct]; ring

theorem Turns.mul (hG : IsFiniteGroup G) (h : Turns G p₀ u) (h' : Turns G q₀ v) : Turns G (p₀ * q₀ - u ⬝ᵥ v) (p₀ • v + q₀ • u + u ⨯₃ v) := by
  refine ⟨by rw [qsq_mul]; exact mul_pos h.1 h'.1, ?_⟩
  have := hG.mul _ h.2 _ h'.2
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, turnMat_mul, ← mul_inv, ← qsq_mul] at this

theorem Turns.inv (hG : IsFiniteGroup G) (h : Turns G q₀ u) : Turns G q₀ (-u) := by
  have e : qsq q₀ (-u) = qsq q₀ u := by simp [qsq]
  refine ⟨e ▸ h.1, ?_⟩
  have := hG.inv _ h.2
  rw [Matrix.transpose_smul] at this
  rw [e]
  convert this using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat] <;> ring

/-- Only the direction of the quaternion matters. -/
theorem Turns.of_smul {k : ℝ} (hk : k ≠ 0) (h : Turns G q₀ u) (e₀ : q₀ = k * p₀) (e : u = k • v) : Turns G p₀ v := by
  subst e₀ e
  have e1 : qsq (k * p₀) (k • v) = k ^ 2 * qsq p₀ v := by simp [qsq]; ring
  have e2 : turnMat (k * p₀) (k • v) = k ^ 2 • turnMat p₀ v := by ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat] <;> ring
  obtain ⟨h0, h⟩ := h
  rw [e1] at h0
  refine ⟨pos_of_mul_pos_right h0 (sq_nonneg k), ?_⟩
  rwa [e1, e2, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hk), one_mul] at h

theorem Turns.det (h : Turns G q₀ u) : ((qsq q₀ u)⁻¹ • turnMat q₀ u).det = 1 := by
  have e : q₀ ^ 2 + u ⬝ᵥ u = qsq q₀ u := rfl
  rw [Matrix.det_smul, det_turnMat, Fintype.card_fin, e, ← mul_pow, inv_mul_cancel₀ h.1.ne', one_pow]

/-- If no image of the view, with either sign, has a larger product with `c`, then the view is on the side of `c` of the mirror of each half-turn. -/
theorem Turns.mirror {m c r : Fin 3 → ℝ} (hr : Turns G 0 r) (h : ∀ g ∈ G, -(c ⬝ᵥ (g *ᵥ m)) ≤ c ⬝ᵥ m) (hc : 0 < c ⬝ᵥ r) : 0 ≤ r ⬝ᵥ m := by
  have h1 := h _ hr.2
  have e : qsq 0 r = r ⬝ᵥ r := by simp [qsq]
  have h0 : 0 < r ⬝ᵥ r := e ▸ hr.1
  rw [Matrix.smul_mulVec, turnMat_mulVec, dotProduct_smul, e, smul_eq_mul, ← mul_neg, inv_mul_le_iff₀ h0] at h1
  have e2 : c ⬝ᵥ turn 0 r m = -(r ⬝ᵥ r) * (c ⬝ᵥ m) + 2 * (r ⬝ᵥ m) * (c ⬝ᵥ r) := by simp [turn, dotProduct_add, dotProduct_smul]
  rw [e2] at h1
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (r ⬝ᵥ m) * (c ⬝ᵥ r)) hc

/-! ### The group -/

/-- The rotation by a fifth of a turn around the axis `(0, 1, φ)`. -/
noncomputable def fifthTurn : Matrix (Fin 3) (Fin 3) ℝ := (qsq (φ ^ 2) ![0, 1, φ])⁻¹ • turnMat (φ ^ 2) ![0, 1, φ]

theorem fifthTurn_eq : fifthTurn = (1 / 2 : ℝ) • !![φ - 1, -φ, 1; φ, 1, φ - 1; -1, φ - 1, φ] := by
  have hq : qsq (φ ^ 2) ![0, 1, φ] = 4 * φ ^ 2 := by
    simp only [qsq, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    linear_combination (φ ^ 2 + φ - 1) * golden_sq
  have h4 : 4 * φ ^ 2 ≠ 0 := by simp [golden_pos.ne']
  rw [fifthTurn, hq, inv_smul_eq_iff₀ h4]
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat]
  · linear_combination (φ ^ 2 - φ + 1) * golden_sq
  · ring
  · ring
  · ring
  · linear_combination (φ ^ 2 + φ - 1) * golden_sq
  · linear_combination -2 * φ * golden_sq
  · ring
  · linear_combination -2 * φ * golden_sq
  · linear_combination (φ ^ 2 - φ + 1) * golden_sq

theorem fifthTurn_orth : fifthTurn * fifthTurnᵀ = 1 := by
  rw [fifthTurn_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | linear_combination (1 / 2) * golden_sq | linear_combination (1 / 4) * golden_sq | linear_combination (-1 / 4) * golden_sq

/-- The cyclic shift of the coordinates, a rotation around the axis `(1, 1, 1)`. -/
def thirdTurn : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The group contains the two rotations. -/
structure Icosahedral (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) : Prop extends IsFiniteGroup G where
  fifth : fifthTurn ∈ G
  third : thirdTurn ∈ G

namespace Icosahedral
variable (hG : Icosahedral G)
include hG

theorem turns_fifth : Turns G (φ ^ 2) ![0, 1, φ] := by
  refine ⟨?_, hG.fifth⟩
  simp only [qsq, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  linarith [sq_nonneg (φ ^ 2), mul_self_nonneg φ]

theorem turns_third : Turns G 1 ![1, 1, 1] := by
  refine ⟨by norm_num [qsq, dotProduct, Fin.sum_univ_three], ?_⟩
  convert hG.third using 1
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [qsq, turnMat, thirdTurn, dotProduct, Fin.sum_univ_three]

/-- The shift moves an axis. -/
theorem turns_shift {q a b c : ℝ} (h : Turns G q ![a, b, c]) : Turns G q ![c, a, b] := by
  have h' := (hG.turns_third.mul hG.toIsFiniteGroup h).mul hG.toIsFiniteGroup (hG.turns_third.inv hG.toIsFiniteGroup)
  refine h'.of_smul (k := 4) (by norm_num) ?_ ?_
  · simp [dotProduct, Fin.sum_univ_three, crossProduct]; ring
  · funext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, crossProduct] <;> ring

theorem turns_fifth_sq : Turns G 1 ![0, φ, φ ^ 2] := by
  refine (hG.turns_fifth.mul hG.toIsFiniteGroup hG.turns_fifth).of_smul (k := 2 * φ) (by simp [golden_pos.ne']) ?_ ?_
  · simp [dotProduct, Fin.sum_univ_three]
    linear_combination (φ ^ 2 + φ + 1) * golden_sq
  · funext i; fin_cases i <;> simp [crossProduct] <;> ring

/-- The other fivefold axis with `x = 0`. -/
theorem turns_fifth' : Turns G (φ ^ 2) ![0, 1, -φ] := by
  refine (hG.turns_third.mul hG.toIsFiniteGroup (hG.turns_fifth_sq.inv hG.toIsFiniteGroup)).of_smul (k := 2) two_ne_zero ?_ ?_
  · simp [dotProduct, Fin.sum_univ_three]
    linear_combination -golden_sq
  · funext i; fin_cases i <;> simp [crossProduct]
    · linear_combination -golden_sq
    · linear_combination golden_sq
    · linear_combination -golden_sq

/-- The half-turn around the `y`-axis. -/
theorem half_y : Turns G 0 ![0, 1, 0] := by
  refine (hG.turns_fifth.mul hG.toIsFiniteGroup (hG.turns_shift (hG.turns_shift hG.turns_fifth_sq))).of_smul (k := 4 * φ ^ 2) (by simp [golden_pos.ne']) ?_ ?_
  · simp [dotProduct, Fin.sum_univ_three]
  · funext i; fin_cases i <;> simp [crossProduct]
    · ring
    · linear_combination (φ ^ 2 + φ - 1) * golden_sq

/-- The half-turn that exchanges the axes `(0, 1, φ)` and `(-1, φ, 0)`. -/
theorem half_edge : Turns G 0 ![1, -φ ^ 2, -φ] := by
  refine (hG.turns_fifth_sq.mul hG.toIsFiniteGroup (hG.turns_shift (hG.turns_shift hG.turns_fifth))).of_smul (k := -2 * φ) (by simp [golden_pos.ne']) ?_ ?_
  · simp [dotProduct, Fin.sum_univ_three]; ring
  · funext i; fin_cases i <;> simp [crossProduct]
    · linear_combination (-φ - 1) * golden_sq
    · linear_combination (-φ) * golden_sq
    · linear_combination (φ ^ 2 + φ) * golden_sq

/-! ### The cell -/

/-- The inequality for a fivefold axis. -/
theorem wall {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsMax G n R) {t : ℝ} (hq : 0 < qsq t u) (hR : qsq t u • R = turnMat t u) {a : Fin 3 → ℝ}
    (ha : Turns G (φ ^ 2) a) (hn : a ⬝ᵥ a = 1 + φ ^ 2) : |u ⬝ᵥ a| ≤ (φ - 1) * |t| := by
  have e : qsq (φ ^ 2) a = (2 * φ) ^ 2 := by
    rw [qsq, hn]
    linear_combination (φ ^ 2 + φ - 1) * golden_sq
  have := h.turn_abs hq hR ha.2 (hG.inv _ ha.2) ha.det (mul_nonneg zero_le_two golden_pos.le) e (by rw [← e, smul_smul, mul_inv_cancel₀ ha.1.ne', one_smul])
  exact this.trans_eq (by rw [golden_sq]; ring)

theorem cell {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsMax G n R) {t : ℝ} (hq : 0 < qsq t u) (hR : qsq t u • R = turnMat t u) :
    Cell Symmetry.icosa.rad Symmetry.icosa.walls n t u := by
  have a1 := hG.turns_fifth
  have a2 := hG.turns_fifth'
  have w := fun {a : Fin 3 → ℝ} (ha : Turns G (φ ^ 2) a) hn => hG.wall h hq hR ha hn
  have b1 := w a1 (by simp [dotProduct, Fin.sum_univ_three]; ring)
  have b2 := w a2 (by simp [dotProduct, Fin.sum_univ_three]; ring)
  have b3 := w (hG.turns_shift a1) (by simp [dotProduct, Fin.sum_univ_three]; ring)
  have b4 := w (hG.turns_shift a2) (by simp [dotProduct, Fin.sum_univ_three]; ring)
  have b5 := w (hG.turns_shift (hG.turns_shift a1)) (by simp [dotProduct, Fin.sum_univ_three]; ring)
  have b6 := w (hG.turns_shift (hG.turns_shift a2)) (by simp [dotProduct, Fin.sum_univ_three]; ring)
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero, mul_neg, ← sub_eq_add_neg] at b1 b2 b3 b4 b5 b6
  have c1 := cell_of_axes (a := u 1) (b := u 2) (by convert b1 using 2; ring) (by convert b2 using 2; ring)
  have c2 := cell_of_axes (a := u 2) (b := u 0) (by convert b3 using 2; ring) (by convert b4 using 2; ring)
  have c3 := cell_of_axes (a := u 0) (b := u 1) (by convert b5 using 2; ring) (by convert b6 using 2; ring)
  simp only [Cell, Symmetry.icosa, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Wall.Holds, vec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert c1.1 using 2; ring
  · convert c1.2 using 2; ring
  · convert c2.1 using 2; ring
  · convert c2.2 using 2; ring
  · convert c3.1 using 2; ring
  · convert c3.2 using 2; ring

/-! ### The views -/

theorem view {n : Fin 3 → ℝ} (hn : n ≠ 0) : ∃ g ∈ G, ∃ c p q : ℝ, c ≠ 0 ∧ Symmetry.icosa.View p q ∧ c • (g *ᵥ n) = ![1, p, q] := by
  have g1 := golden_lower
  have g2 := golden_upper
  -- the image with the largest product with `c`
  let c : Fin 3 → ℝ := ![10, 1, 1]
  obtain ⟨g, hg, hmax⟩ := hG.finite.exists_maximalFor (fun g => |c ⬝ᵥ (g *ᵥ n)|) _ ⟨1, hG.one⟩
  have hmax : ∀ k ∈ G, |c ⬝ᵥ (k *ᵥ n)| ≤ |c ⬝ᵥ (g *ᵥ n)| := fun k hk => (le_total _ _).elim id (hmax hk)
  obtain ⟨s, hs, hs0, e⟩ : ∃ s : ℝ, |s| = 1 ∧ s ≠ 0 ∧ c ⬝ᵥ (s • (g *ᵥ n)) = |c ⬝ᵥ (g *ᵥ n)| := by
    rcases abs_cases (c ⬝ᵥ (g *ᵥ n)) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨1, by simp, one_ne_zero, by rw [one_smul, h]⟩
    · exact ⟨-1, by simp, by norm_num, by rw [neg_one_smul, dotProduct_neg, h]⟩
  set m := s • (g *ᵥ n) with hm
  have h : ∀ k ∈ G, -(c ⬝ᵥ (k *ᵥ m)) ≤ c ⬝ᵥ m := fun k hk => by
    rw [e]
    refine (neg_le_abs _).trans ?_
    rw [hm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, hs, one_mul, Matrix.mulVec_mulVec]
    exact hmax _ (hG.mul k hk g hg)
  have y0 := hG.half_y.mirror h (by simp [c, dotProduct, Fin.sum_univ_three])
  have z0 := (hG.turns_shift hG.half_y).mirror h (by simp [c, dotProduct, Fin.sum_univ_three])
  have x0 := hG.half_edge.mirror h (by simp [c, dotProduct, Fin.sum_univ_three]; linarith [golden_sq])
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero, golden_sq] at y0 z0 x0
  -- the first coordinate isn't 0
  have b1 : 144 * m 1 ≤ 89 * (φ * m 1) := by linarith [mul_le_mul_of_nonneg_right g1 y0]
  have b2 : 144 * m 2 ≤ 89 * (φ * m 2) := by linarith [mul_le_mul_of_nonneg_right g1 z0]
  have hm0 : 0 < m 0 := by
    refine lt_of_le_of_ne (by linarith) fun h0 => hn ?_
    have hm' : m = 0 := by funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;> linarith
    have : g *ᵥ n = 0 := (smul_eq_zero.mp hm').resolve_left hs0
    rw [← Matrix.one_mulVec n, ← mul_eq_one_comm.mp (hG.orth g hg), ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero]
  have d : ∀ x, m 0 * ((m 0)⁻¹ * x) = x := fun x => by rw [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]
  have p0 : 0 ≤ (m 0)⁻¹ * m 1 := mul_nonneg (inv_nonneg.mpr hm0.le) y0
  have q0 : 0 ≤ (m 0)⁻¹ * m 2 := mul_nonneg (inv_nonneg.mpr hm0.le) z0
  have r0 : 89 * ((m 0)⁻¹ * m 1) + 55 * ((m 0)⁻¹ * m 2) ≤ 34 := by
    refine le_of_mul_le_mul_left ?_ hm0
    rw [mul_add, mul_left_comm, mul_left_comm _ (55 : ℝ), d, d]
    linarith
  have low : ((Symmetry.icosa.low : ℤ) : ℝ) = 0 := by simp [Symmetry.icosa]
  refine ⟨g, hg, (m 0)⁻¹ * s, _, _, mul_ne_zero (inv_ne_zero hm0.ne') hs0, ⟨low ▸ p0, low ▸ q0, by linarith, by linarith, fun h => absurd h (by decide), ?_⟩, ?_⟩
  · simp only [Symmetry.icosa, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    push_cast
    linarith
  · rw [← smul_smul, ← hm]
    funext i; fin_cases i <;> simp [hm0.ne']

end Icosahedral

/-- In the cell, the scalar part of the quaternion is the largest coordinate. -/
theorem icosa_abs_le {n : Fin 3 → ℝ} {t : ℝ} (hc : Cell Symmetry.icosa.rad Symmetry.icosa.walls n t u) (i : Fin 3) : |u i| ≤ |t| := by
  simp only [Cell, Symmetry.icosa, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Wall.Holds, vec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val, abs_le] at hc
  push_cast at hc
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, a6, b6⟩ := hc
  have := abs_nonneg t
  refine abs_le.mpr ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;> linarith

/-- **The reduction for solids with the rotations of the icosahedron.** -/
theorem icosa_reduces (hG : Icosahedral G) : Symmetry.icosa.Reduces G where
  group := hG.toIsFiniteGroup
  low := by decide
  view _ hn := hG.view hn
  cell _ h _ _ hq hR := hG.cell h hq hR
  chart h hc := inChart_zero h (icosa_abs_le hc) (by decide)

/-! ### Noperts -/

section
variable {J : Type*} {V : J → Fin 3 → ℝ}

/-- The points of a plane satisfy an equation. -/
theorem exists_normal {S : Set ℝ³} (h : Coplanar ℝ S) : ∃ a : Fin 3 → ℝ, a ≠ 0 ∧ ∃ c, ∀ x ∈ S, a ⬝ᵥ x.ofLp = c := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨![1, 0, 0], fun h => by simpa using congrFun h 0, 0, fun _ h => absurd h (Set.notMem_empty _)⟩
  have hlt : vectorSpan ℝ S < ⊤ := lt_top_iff_ne_top.mpr fun e => by
    have := coplanar_iff_finrank_le_two.mp h
    rw [e, finrank_top, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have e : ∀ v : ℝ³, f v = (fun i => f (EuclideanSpace.single i 1)) ⬝ᵥ v.ofLp := fun v => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [dotProduct, mul_comm]
  refine ⟨fun i => f (EuclideanSpace.single i 1), fun h0 => hf (LinearMap.ext fun v => by rw [e, h0, zero_dotProduct, LinearMap.zero_apply]), f y, fun x hx => ?_⟩
  rw [← e, ← sub_eq_zero, ← map_sub]
  exact hle (vsub_mem_vectorSpan ℝ hx hy)

theorem thirdTurn_orth : thirdTurn * thirdTurnᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [thirdTurn, Matrix.mul_apply, Fin.sum_univ_three]

theorem thirdTurn_mulVec (v : Fin 3 → ℝ) : thirdTurn *ᵥ v = ![v 2, v 0, v 1] := by
  funext i; fin_cases i <;> simp [thirdTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The vertices of a solid with the cyclic shift as a symmetry span the space, unless they are all on the axis or all in the plane through the origin that the shift preserves. -/
theorem eq_zero_of_shift (h3 : ∀ j, ∃ j', thirdTurn *ᵥ V j = V j') {j : J} (hs : V j 0 + V j 1 + V j 2 ≠ 0) (hne : V j 0 ≠ V j 1) {a : Fin 3 → ℝ}
    (ha : ∀ j, a ⬝ᵥ V j = 0) : a = 0 := by
  obtain ⟨k, hk⟩ := h3 j
  obtain ⟨l, hl⟩ := h3 k
  have e0 := ha j; have e1 := ha k; have e2 := ha l
  rw [← hl, ← hk] at e2
  rw [← hk] at e1
  simp only [thirdTurn_mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val] at e0 e1 e2
  generalize V j 0 = x at *; generalize V j 1 = y at *; generalize V j 2 = z at *
  have hd : (x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) ≠ 0 :=
    mul_ne_zero hs (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne), sq_nonneg (y - z), sq_nonneg (z - x)])
  funext i
  refine (mul_eq_zero.mp ?_).resolve_left hd
  fin_cases i
  · change _ * a 0 = 0; linear_combination (x ^ 2 - y * z) * e0 + (z ^ 2 - x * y) * e1 + (y ^ 2 - x * z) * e2
  · change _ * a 1 = 0; linear_combination (y ^ 2 - x * z) * e0 + (x ^ 2 - y * z) * e1 + (z ^ 2 - x * y) * e2
  · change _ * a 2 = 0; linear_combination (z ^ 2 - x * y) * e0 + (y ^ 2 - x * z) * e1 + (x ^ 2 - y * z) * e2

/-- The vertices span the space, if only 0 is orthogonal to all of them. -/
theorem span_eq_top (h0 : ∀ {a : Fin 3 → ℝ}, (∀ j, a ⬝ᵥ V j = 0) → a = 0) : Submodule.span ℝ (Set.range V) = ⊤ := by
  by_contra hV
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hV)
  have e : ∀ v, f v = (fun i => f (Pi.single i 1)) ⬝ᵥ v := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]; congr 2; funext j; simp [Pi.single_apply, eq_comm]
  have h1 := h0 fun j => (e _).symm.trans (hle (Submodule.subset_span ⟨j, rfl⟩))
  exact hf (LinearMap.ext fun v => by rw [e, h1, zero_dotProduct, LinearMap.zero_apply])

/-- What the end theorems need of a solid with the rotations of the icosahedron: all its symmetries are a group with these rotations, and its vertices aren't in a plane. -/
theorem icosahedral_symmetries [Fintype J] (h5 : ∀ j, ∃ j', fifthTurn *ᵥ V j = V j') (h3 : ∀ j, ∃ j', thirdTurn *ᵥ V j = V j') {j : J}
    (hs : V j 0 + V j 1 + V j 2 ≠ 0) (hne : V j 0 ≠ V j 1) : Icosahedral (symmetries V) ∧ ¬ Coplanar ℝ (verts V : Set ℝ³) := by
  have h0 : ∀ {a : Fin 3 → ℝ}, (∀ j, a ⬝ᵥ V j = 0) → a = 0 := eq_zero_of_shift h3 hs hne
  refine ⟨{ symmetries_group (span_eq_top h0) with fifth := ⟨fifthTurn_orth, h5⟩, third := ⟨thirdTurn_orth, h3⟩ }, fun hcop => ?_⟩
  -- the normal of a plane with all vertices is invariant under the two rotations
  obtain ⟨a, ha0, c, ha⟩ := exists_normal hcop
  have ha' : ∀ j, a ⬝ᵥ V j = c := fun j => ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have inv : ∀ g : Matrix (Fin 3) (Fin 3) ℝ, (∀ j, ∃ j', g *ᵥ V j = V j') → a ᵥ* g = a := fun g hg =>
    sub_eq_zero.mp <| h0 fun j => by
      obtain ⟨j', h⟩ := hg j
      rw [sub_dotProduct, ← Matrix.dotProduct_mulVec, h, ha', ha', sub_self]
  have e3 := inv _ h3
  have e5 := inv _ h5
  have t0 := congrFun e3 0; have t1 := congrFun e3 1; have f0 := congrFun e5 0
  simp only [fifthTurn_eq, thirdTurn, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul] at t0 t1 f0
  have h1 : a 0 = 0 := by
    have : a 0 * (φ - 2) = 0 := by linear_combination f0 - (φ / 2) * t0 + (1 / 2) * (t0 + t1)
    exact (mul_eq_zero.mp this).resolve_right (by linarith [golden_upper])
  refine ha0 (funext fun i => ?_)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;> linarith

/-- **A solid with the rotations of the icosahedron is a nopert**, if its root box is covered. -/
theorem isNopert_of_covered_icosa [Fintype J] (h5 : ∀ j, ∃ j', fifthTurn *ᵥ V j = V j') (h3 : ∀ j, ∃ j', thirdTurn *ᵥ V j = V j') {j : J}
    (hs : V j 0 + V j 1 + V j 2 ≠ 0) (hne : V j 0 ≠ V j 1) (h : Covered V .icosa [] 0 Symmetry.icosa.root) : IsNopert (verts V) := by
  obtain ⟨hG, hcop⟩ := icosahedral_symmetries h5 h3 hs hne
  have : Nonempty J := ⟨j⟩
  exact ⟨hcop, not_isRupert_of_covered (icosa_reduces hG) (acts_symmetries V) (fun _ h => absurd h List.not_mem_nil) fun c hc => by
    obtain rfl := Nat.lt_one_iff.mp hc; exact h⟩

end

end Compact

end
