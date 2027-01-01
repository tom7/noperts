module

public import MinimalityExtra.LargeCycle
public import MinimalityExtra.CappedOctahedron.Statements2
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# Six vertices first: the common point of three planes

The solid is `tipAndTwoTriangles p q`. Let `s = 1 - ∑ m, c m`, and suppose that it is positive. The three planes of the faces `p j`, `p k`, `A i` have the common point `-C` with `C = s⁻¹ • ∑ m, c m • p m`. Let `P l = p l + C`.

- `coef q c i j` is `q i j - c j * R i`. `chart`: `A i + C = coef q c i j • P j + coef q c i k • P k`.
- `cycle_row`: the heights in the direction `P k`, if a coefficient is large. `numbers`: these inequalities contradict each other. `cycle_every`: three large coefficients in a cycle, for all lengths and angles, also for lower tips (`Every`).
- `small_row`: the heights in the direction `P k` for small coefficients. `tilt`: the same after a tilt. `acute`: the products of the `P l` are positive.
- `sum_of_closed`: `1 < b l + g l` for all `l` follows from the condition on the six vertices.
- `faces`: the nine faces, from the coefficients at the common point. `tips`: all possible tips. `closed`: the condition on the six vertices, from the nine faces.
- `one_tip`: finitely many tips are in the solid with one tip near the common point.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.SixVertices

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.LargeCycle

variable {x : Fin 7 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {t f g' : Fin 3 → ℝ³} {p P : Fin 3 → ℝ³} {u v w C : ℝ³} {b g c h : Fin 3 → ℝ} {i j k : Fin 3}

/-! ## The coordinates -/

/-- The coefficients of `A i` if the common point of the three planes is the origin. -/
noncomputable def coef (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (i j : Fin 3) : ℝ := q i j - c j * (∑ m, q i m - 1)

theorem coef_pos (S : Shape q n c) (hij : i ≠ j) : 0 < coef q c i j := sub_pos.2 (S.off j i hij.symm)

/-- The sum of the two coefficients. -/
theorem coef_sum (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : (1 - ∑ m, c m) * (∑ m, q i m - 1) = coef q c i j + coef q c i k - 1 := by
  have d := S.diag i
  have e : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  rw [coef, coef, sum_three hij hjk hik c]
  linear_combination e - d

/-- If one coefficient is at least `1`, the three planes meet in one point on the correct side of the tip. -/
theorem sum_lt (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : 1 ≤ coef q c i j) : ∑ m, c m < 1 :=
  sub_pos.1 (pos_of_mul_pos_left (by rw [coef_sum S hij hjk hik]; linarith [coef_pos S hik]) (Shape.R_pos S i).le)

theorem chart (S : Shape q n c) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∑ m, q i m • p m + C = coef q c i j • P j + coef q c i k • P k := by
  have d := S.diag i
  have s := coef_sum S hij hjk hik
  have s0 := (sub_pos.2 hs).ne'
  have a : (coef q c i j + coef q c i k) • C = (∑ m, q i m - 1) • ∑ m, c m • p m + C := by
    rw [show coef q c i j + coef q c i k = (∑ m, q i m - 1) * (1 - ∑ m, c m) + 1 by linarith, add_smul, one_smul, mul_smul, hC, smul_inv_smul₀ s0]
  have e : coef q c i j • P j + coef q c i k • P k = coef q c i j • p j + coef q c i k • p k + (coef q c i j + coef q c i k) • C := by rw [hP, hP]; module
  rw [e, a, sum_vec hij hjk hik fun m => q i m • p m, sum_vec hij hjk hik fun m => c m • p m, ← d, coef, coef]
  module

/-- The view of `cycle_view` and of `pierce_row` is a multiple of `P k`. -/
theorem view (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    c i • p i + c j • p j + (1 - c i - c j) • p k = (1 - ∑ m, c m) • P k := by
  rw [hP, smul_add, hC, smul_inv_smul₀ (sub_pos.2 hs).ne', sum_vec hij hjk hik fun m => c m • p m, sum_three hij hjk hik c]; module

/-- A comparison of heights does not depend on the origin. -/
theorem shift {a b : ℝ³} {s : ℝ} (hs : 0 < s) (h : ⟪a, s • v⟫ ≤ ⟪b, s • v⟫) : ⟪a + C, v⟫ ≤ ⟪b + C, v⟫ := by
  rw [real_inner_smul_right, real_inner_smul_right] at h
  rw [inner_add_left, inner_add_left]
  linarith [le_of_mul_le_mul_left h hs]

/-! ## Three large coefficients in a cycle -/

/-- **The heights in the direction `P k`.** The coefficient of `A k` at `P i` and the one of `A i` at `P j` are at least `1`. The coefficients of `A i` at `P k` and of `A j` at `P i` are at most `1`. -/
theorem cycle_row (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (bk : 1 ≤ coef q c k i) (bi : 1 ≤ coef q c i j) (gi : coef q c i k ≤ 1) (gj : coef q c j i ≤ 1) :
    0 ≤ (coef q c k i - 1) * ⟪P k, P i⟫ + coef q c k j * ⟪P j, P k⟫ ∧
    (coef q c i j - coef q c k j) * ⟪P j, P k⟫ + coef q c i k * ⟪P k, P k⟫ ≤ coef q c k i * ⟪P k, P i⟫ ∧
    coef q c i j * ⟪P j, P k⟫ ≤ (1 - coef q c i k) * ⟪P k, P k⟫ := by
  have s0 := sub_pos.2 hs
  have si := coef_sum S hij hjk hik
  have sk := coef_sum S hik.symm hij hjk.symm
  have gk := coef_pos S hjk.symm
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik (c i) (c j) (1 - c i - c j)
  have V := cycle_view S hh hij hjk hik (by rw [← sum_three hij hjk hik c]; exact hs.le) (by rw [coef] at gj; linarith) (S.c_pos j).le le_rfl (by rw [coef] at bi; linarith) (.inl rfl) ri rj rk
  have hv : (1 - ∑ m, c m) • P k = ∑ l, r l • p l := by rw [← view hs hC hP hij hjk hik, sum_vec hij hjk hik fun l => r l • p l, ri, rj, rk]
  have D : q k j * (q i k + q i i - 1) ≤ q i j * (q k k + q k i - 1) := by
    have e1 : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
    have e2 : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
    have a : coef q c k j * ((1 - ∑ m, c m) * (∑ m, q i m - 1)) ≤ coef q c i j * ((1 - ∑ m, c m) * (∑ m, q k m - 1)) := by
      rw [si, sk]
      have a1 := mul_nonneg gk.le (sub_nonneg.2 gi)
      have a2 := mul_nonneg (zero_le_one.trans bi) (sub_nonneg.2 bk)
      linarith
    have a' : coef q c k j * (∑ m, q i m - 1) ≤ coef q c i j * (∑ m, q k m - 1) := le_of_mul_le_mul_left (by linarith) s0
    rw [coef, coef, e1, e2] at a'
    linarith
  obtain ⟨⟨-, a2⟩, a3, a4⟩ := (view_row hp S hh hij.symm hik hjk hN V (by rw [rj]; exact S.c_pos j) hv).1 D
  have k2 := shift (C := C) s0 a2
  have k3 := shift (C := C) s0 a3
  have k4 := shift (C := C) s0 a4
  rw [chart S hs hC hP hij hjk hik] at k2 k4
  rw [chart S hs hC hP hik.symm hij hjk.symm] at k3 k4
  rw [← hP] at k2 k3
  simp only [inner_add_left, real_inner_smul_left] at k2 k3 k4
  rw [real_inner_comm (P k) (P i)] at k3 k4
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `E` is positive. -/
theorem number_pos {b b' g g' D E E' : ℝ} (b1 : 1 ≤ b) (b1' : 1 ≤ b') (g0 : 0 < g) (g1 : g ≤ 1) (g0' : 0 < g') (D0 : 0 < D) (h1 : 0 ≤ (b - 1) * E + g * E') (h2 : (b' - g) * E' + g' * D ≤ b * E) : 0 < E := by
  by_contra! C
  have a : 0 ≤ E' := nonneg_of_mul_nonneg_right (a := g) (by linarith [mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 C)]) g0
  linarith [mul_nonneg (show 0 ≤ b' - g by linarith) a, mul_pos g0' D0, mul_nonneg (zero_le_one.trans b1) (neg_nonneg.2 C)]

/-- `F` is positive. -/
theorem number_pos' {b b' g g' D D' E E' E'' : ℝ} (b1 : 1 ≤ b) (b1' : 1 ≤ b') (g0' : 0 < g') (D0 : 0 < D) (D0' : 0 < D') (E0' : 0 < E') (h2 : (b' - g) * E' + g' * D ≤ b * E) (h3 : b * E'' ≤ (1 - g) * D') : 0 < D' * E - E'' * E' := by
  refine pos_of_mul_pos_right (a := b) ?_ (zero_le_one.trans b1)
  have a1 := mul_nonneg E0'.le (sub_nonneg.2 h3)
  have a2 : 0 < b * E - (1 - g) * E' := by linarith [mul_pos g0' D0, mul_nonneg (sub_nonneg.2 b1') E0'.le]
  linarith [mul_pos D0' a2]

/-- **Nine inequalities that contradict each other.** The numbers `D` are squared lengths, and the numbers `E` are the products of the other two vectors. In the sum with the weights `E` the terms with `b` cancel. -/
theorem numbers {b0 b1 b2 g0 g1 g2 D0 D1 D2 E0 E1 E2 : ℝ} (hb : 1 ≤ b0 ∧ 1 ≤ b1 ∧ 1 ≤ b2) (hg : 0 < g0 ∧ 0 < g1 ∧ 0 < g2) (hg' : g0 ≤ 1 ∧ g1 ≤ 1 ∧ g2 ≤ 1) (hD : 0 < D0 ∧ 0 < D1 ∧ 0 < D2)
    (r0 : 0 ≤ (b0 - 1) * E2 + g0 * E1 ∧ (b1 - g0) * E1 + g1 * D0 ≤ b0 * E2 ∧ b1 * E1 ≤ (1 - g1) * D0)
    (r1 : 0 ≤ (b1 - 1) * E0 + g1 * E2 ∧ (b2 - g1) * E2 + g2 * D1 ≤ b1 * E0 ∧ b2 * E2 ≤ (1 - g2) * D1)
    (r2 : 0 ≤ (b2 - 1) * E1 + g2 * E0 ∧ (b0 - g2) * E0 + g0 * D2 ≤ b2 * E1 ∧ b0 * E0 ≤ (1 - g0) * D2) : False := by
  obtain ⟨b0', b1', b2'⟩ := hb
  obtain ⟨g0', g1', g2'⟩ := hg
  obtain ⟨k0, k1, k2⟩ := hg'
  obtain ⟨d0, d1, d2⟩ := hD
  have e2 := number_pos b0' b1' g0' k0 g1' d0 r0.1 r0.2.1
  have e0 := number_pos b1' b2' g1' k1 g2' d1 r1.1 r1.2.1
  have e1 := number_pos b2' b0' g2' k2 g0' d2 r2.1 r2.2.1
  have f0 := mul_pos g0' (number_pos' b0' b1' g1' d0 d2 e1 r0.2.1 r2.2.2)
  have f1 := mul_pos g1' (number_pos' b1' b2' g2' d1 d0 e2 r1.2.1 r0.2.2)
  have f2 := mul_pos g2' (number_pos' b2' b0' g0' d2 d1 e0 r2.2.1 r1.2.2)
  linarith [mul_nonneg e0.le (sub_nonneg.2 r0.2.1), mul_nonneg e1.le (sub_nonneg.2 r1.2.1), mul_nonneg e2.le (sub_nonneg.2 r2.2.1)]

/-- The vectors `P l` are not zero. -/
theorem ne_zero (hp : LinearIndependent ℝ p) (hc : ∀ l, 0 < c l) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C) (l : Fin 3) : P l ≠ 0 := by
  obtain ⟨i, j, hij, hjl, hil⟩ : ∃ i j : Fin 3, i ≠ j ∧ j ≠ l ∧ i ≠ l := by revert l; decide
  intro z
  have e := view hs hC hP hij hjl hil
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjl hil (c i) (c j) (1 - c i - c j)
  rw [z, smul_zero, ← ri, ← rj, show 1 - r i - r j = r l by rw [ri, rj, rk], ← sum_vec hij hjl hil fun l => r l • p l] at e
  exact (hc i).ne' (ri ▸ Fintype.linearIndependent_iff.1 hp r e i)

/-- **Three large coefficients in a cycle, all lengths and angles**, also for lower tips. -/
theorem cycle_every {π : Equiv.Perm (Fin 3)} (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (large : ∀ l, 1 ≤ coef q c (π l) (π (l + 1))) (small : ∀ l, coef q c (π (l + 1)) (π l) ≤ 1) : Every p q := by
  by_contra hN
  have N : ∀ {a b : Fin 3}, a ≠ b → π a ≠ π b := fun h => π.injective.ne h
  have n01 := N (a := 0) (b := 1) (by decide)
  have n12 := N (a := 1) (b := 2) (by decide)
  have n20 := N (a := 2) (b := 0) (by decide)
  have b0 : 1 ≤ coef q c (π 0) (π 1) := large 0
  have b1 : 1 ≤ coef q c (π 1) (π 2) := large 1
  have b2 : 1 ≤ coef q c (π 2) (π 0) := large 2
  have g1 : coef q c (π 1) (π 0) ≤ 1 := small 0
  have g2 : coef q c (π 2) (π 1) ≤ 1 := small 1
  have g0 : coef q c (π 0) (π 2) ≤ 1 := small 2
  have g0' := coef_pos S n20.symm
  have hs : ∑ m, c m < 1 := by
    have := coef_sum S n01 n12 n20.symm
    exact sub_pos.1 (pos_of_mul_pos_left (by rw [this]; linarith) (Shape.R_pos S (π 0)).le)
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → ℝ³, ∀ l, P l = p l + C := ⟨_, fun _ => rfl⟩
  have D : ∀ l, 0 < ⟪P l, P l⟫ := fun l => real_inner_self_pos.2 (ne_zero hp S.c_pos hs hC hP l)
  exact numbers ⟨b0, b1, b2⟩ ⟨g0', coef_pos S n01.symm, coef_pos S n12.symm⟩ ⟨g0, g1, g2⟩ ⟨D _, D _, D _⟩ (cycle_row hp S hh hN hs hC hP n12 n20 n01.symm b0 b1 g1 g2)
    (cycle_row hp S hh hN hs hC hP n20 n01 n12.symm b1 b2 g2 g0) (cycle_row hp S hh hN hs hC hP n01 n12 n20.symm b2 b0 g0 g1)

/-! ## Small coefficients -/

/-- **The heights in the direction `P k`**, if the coefficients of `A i` at `P j` and of `A j` at `P i` are less than `1`. -/
theorem small_row (hp : LinearIndependent ℝ p) (S : Shape q n c) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : coef q c i j < 1) (h2 : coef q c j i < 1) :
    (⟪P i, P k⟫ ≤ ⟪P k, P k⟫ ∧ ⟪P j, P k⟫ ≤ ⟪P k, P k⟫) ∧ ⟪P i, P k⟫ ≤ coef q c k i * ⟪P i, P k⟫ + coef q c k j * ⟪P j, P k⟫ ∧ ⟪P j, P k⟫ ≤ coef q c k i * ⟪P i, P k⟫ + coef q c k j * ⟪P j, P k⟫ := by
  have s0 := sub_pos.2 hs
  have di := S.diag i
  have dj := S.diag j
  have ei : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have ej : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  rw [coef] at h1 h2
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := pierce_row hp S hij hjk hik hN (by linarith) (by linarith) (view hs hC hP hij hjk hik).symm
  have k1 := shift (C := C) s0 a1
  have k2 := shift (C := C) s0 a2
  have k3 := shift (C := C) s0 a3
  have k4 := shift (C := C) s0 a4
  rw [chart S hs hC hP hik.symm hij hjk.symm, ← hP, inner_add_left, real_inner_smul_left, real_inner_smul_left] at k3 k4
  rw [← hP, ← hP] at k1 k2
  exact ⟨⟨k1, k2⟩, k3, k4⟩

/-- The outline is `x 1`, `x 2`, `x 0`, `x 5`, as in `Nine.pierce`, after a tilt in the plane of the face `x 1`, `x 2`, `x 3`. -/
theorem tilt_model (N : Nine x q n c t f g') (hs : c 0 + c 1 + c 2 < 1) (hu : u = c 0 • (x 0 - x 6) + c 1 • (x 1 - x 6) + (1 - c 0 - c 1) • (x 2 - x 6)) (g0 : 0 < ⟪g' 0, u⟫) (g1 : 0 < ⟪g' 1, u⟫)
    (hw : w = (-c 0) • (x 0 - x 6) + (-(1 - c 0 - c 2)) • (x 1 - x 6) + (-c 2) • (x 2 - x 6)) : ∀ᶠ s : ℝ in 𝓝[>] 0, ⟪x 5 - x 6, u + s • w⟫ < ⟪x 0 - x 6, u + s • w⟫ → Opens x := by
  obtain ⟨H, S, hD, -, f0, f1, f2⟩ := N
  have c0 := S.c_pos 0
  have c1 := S.c_pos 1
  have c2 := S.c_pos 2
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, -⟩ := H.tip
  have i0 : c 0 * (1 / c 0) = 1 := mul_one_div_cancel c0.ne'
  have i1 : c 1 * (1 / c 1) = 1 := mul_one_div_cancel c1.ne'
  have i2 : c 2 * (1 / c 2) = 1 := mul_one_div_cancel c2.ne'
  have d1 : 0 < 1 / c 1 := one_div_pos.2 c1
  have d2 : 0 < 1 / c 2 := one_div_pos.2 c2
  have z : 0 < 1 - c 0 - c 1 - c 2 := by linarith
  have L : ∀ (N : ℝ³) (s : ℝ), ⟪N, u + s • w⟫ = ⟪N, u⟫ + s * ⟪N, w⟫ := fun N s => by rw [inner_add_right, real_inner_smul_right]
  have F0 : ⟪f 0, u⟫ = 0 := by rw [hu, comb, H.nf0, a1, f0]; linarith
  have F0' : ⟪f 0, w⟫ = 0 := by rw [hw, comb, H.nf0, a1, f0]; linarith
  have F1 : ⟪f 1, u⟫ = 0 := by rw [hu, comb, H.nf1, a2, f1]; linarith
  have F1' : 0 < ⟪f 1, w⟫ := by
    have : ⟪f 1, w⟫ = (1 - c 0 - c 1 - c 2) * (1 / c 1) := by rw [hw, comb, H.nf1, a2, f1]; linear_combination i1
    rw [this]; exact mul_pos z d1
  have F2 : ⟪f 2, u⟫ < 0 := by
    have : ⟪f 2, u⟫ = -((1 - c 0 - c 1 - c 2) * (1 / c 2)) := by rw [hu, comb, H.nf2, a3, f2]; linear_combination -i2
    rw [this]; exact neg_neg_of_pos (mul_pos z d2)
  have T0 : ⟪t 0, u⟫ < 0 := by rw [hu, comb, H.nt0, t1, t2]; linarith
  have T1 : ⟪t 1, u⟫ < 0 := by rw [hu, comb, H.nt1, t3, t4]; linarith
  filter_upwards [self_mem_nhdsWithin, near_pos (-⟪f 2, w⟫) (neg_pos.2 F2), near_pos (-⟪t 0, w⟫) (neg_pos.2 T0), near_pos (-⟪t 1, w⟫) (neg_pos.2 T1), near_pos ⟪g' 0, w⟫ g0, near_pos ⟪g' 1, w⟫ g1] with s s0 e2 e3 e4 e5 e6 h
  have s0 : 0 < s := s0
  obtain ⟨-, -, -, m20, -⟩ := H.sides hD (u + s • w) (x 2 - x 6)
  obtain ⟨m12, m51, m05, -⟩ := H.sides' hD (u + s • w) (x 2 - x 6)
  have G2 : ⟪f 2, u + s • w⟫ < 0 := by rw [L]; linarith
  refine four H.injective (a := 1) (b := 2) (c := 0) (d := 5) (by decide) (by decide) (m12 (.inr ⟨by rw [L, F0, F0']; ring, by rw [a1]; exact one_pos⟩) (.inl (by rw [L]; linarith))) (m20 (.inl (by rw [L, F1, zero_add]; exact mul_pos s0 F1')) (.inl (by rw [L]; linarith)))
    (m05 (.inl (by rw [L]; exact e5)) (.inl G2)) (m51 (.inl (by rw [L]; exact e6)) (.inl G2)) ?_ (.inr (.inr (.inr h)))
  have e1 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) := by module
  have e2 : x 0 - x 1 = (1 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := by module
  have e3 : x 5 - x 1 = q 2 0 • (x 0 - x 6) + (q 2 1 - 1) • (x 1 - x 6) + q 2 2 • (x 2 - x 6) := by rw [show x 5 - x 1 = (x 5 - x 6) - (x 1 - x 6) by abel, H.a2]; module
  rw [e1, e2, e3, det_lin]
  refine mul_nonneg ?_ hD.le
  have := Shape.R_pos S 2
  rw [Fin.sum_univ_three] at this
  linarith

/-- **The heights in the direction `P k - s • P j`** for a small positive `s`, with the hypotheses of `small_row`. -/
theorem tilt (hp : LinearIndependent ℝ p) (S : Shape q n c) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : coef q c i j < 1) (h2 : coef q c j i < 1) :
    ∃ s : ℝ, 0 < s ∧ ⟪P i, P k - s • P j⟫ ≤ ⟪coef q c k i • P i + coef q c k j • P j, P k - s • P j⟫ := by
  have s0 := sub_pos.2 hs
  have hs' := hs
  rw [sum_three hij hjk hik c] at hs'
  have dj := S.diag j
  have di := S.diag i
  have ei : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have ej : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  rw [coef] at h1 h2
  have v1 : 0 < c i * n i i + c j * n i j + (1 - c i - c j) * n i k := by
    have := plane_value S hij hjk hik (S.face i j hij).2
    refine pos_of_mul_pos_right (a := ∑ m, q j m - 1) ?_ (Shape.R_pos S j).le
    rw [this, S.one, sub_self, zero_mul, zero_add]
    exact mul_pos (sub_pos.2 (S.face i k hik).1) (by linarith)
  have v2 : 0 < c i * n j i + c j * n j j + (1 - c i - c j) * n j k := by
    have := plane_value S hij.symm hik hjk (S.face j i hij.symm).2
    refine pos_of_mul_pos_right (a := ∑ m, q i m - 1) ?_ (Shape.R_pos S i).le
    have e : (∑ m, q i m - 1) * (c i * n j i + c j * n j j + (1 - c i - c j) * n j k) = (1 - n j k) * (q i k - (1 - c i - c j) * (∑ m, q i m - 1)) := by
      rw [S.one] at this ⊢; linear_combination this
    rw [e]
    exact mul_pos (sub_pos.2 (S.face j k hjk).1) (by linarith)
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, N, ⟨x0, x1, x2⟩, ⟨-, -, x5⟩, ho, -⟩ := frame hp S hij hjk hik
  have eu : σ • ((1 - ∑ m, c m) • P (π 2)) = (c ∘ π) 0 • (x 0 - x 6) + (c ∘ π) 1 • (x 1 - x 6) + (1 - (c ∘ π) 0 - (c ∘ π) 1) • (x 2 - x 6) := by
    rw [← view hs hC hP hij hjk hik, x0, x1, x2]; simp only [Function.comp]; module
  have ew : σ • (-((1 - ∑ m, c m) • P (π 1))) = (-(c ∘ π) 0) • (x 0 - x 6) + (-(1 - (c ∘ π) 0 - (c ∘ π) 2)) • (x 1 - x 6) + (-(c ∘ π) 2) • (x 2 - x 6) := by
    rw [← view hs hC hP hik hjk.symm hij, x0, x1, x2]; simp only [Function.comp]; module
  have key := tilt_model N hs' eu (by rw [eu, comb, (N.gn 0).1, (N.gn 0).2.1, (N.gn 0).2.2]; exact v1) (by rw [eu, comb, (N.gn 1).1, (N.gn 1).2.1, (N.gn 1).2.2]; exact v2) ew
  obtain ⟨s, k, sp⟩ := (key.and self_mem_nhdsWithin).exists
  refine ⟨s, sp, ?_⟩
  have k := not_lt.1 fun a => hN (ho (k a))
  have e : σ • ((1 - ∑ m, c m) • P (π 2)) + s • σ • (-((1 - ∑ m, c m) • P (π 1))) = σ • ((1 - ∑ m, c m) • (P (π 2) - s • P (π 1))) := by module
  rw [e, x0, x5, scale_inner hσ, scale_inner hσ] at k
  have k := shift (C := C) s0 k
  rwa [chart S hs hC hP hik.symm hij hjk.symm, ← hP] at k

/-- Two numbers at one corner. -/
theorem two_numbers {b g y z : ℝ} (g0 : 0 < g) (b1 : b < 1) (g1 : g < 1) (bg : 1 < b + g) (h1 : y ≤ b * y + g * z) (h2 : z ≤ b * y + g * z) : (0 ≤ y ∧ 0 ≤ z) ∧ (y = 0 ↔ z = 0) := by
  have y0 : 0 ≤ y := by
    by_contra! C
    have a1 : (1 - g) * z < (1 - g) * y := by linarith [mul_pos (sub_pos.2 bg) (neg_pos.2 C)]
    have a2 := lt_of_mul_lt_mul_left a1 (sub_pos.2 g1).le
    linarith [mul_pos (sub_pos.2 bg) (neg_pos.2 C), mul_pos g0 (sub_pos.2 a2)]
  have z0 : 0 ≤ z := nonneg_of_mul_nonneg_right (a := g) (by linarith [mul_nonneg (sub_pos.2 b1).le y0]) g0
  refine ⟨⟨y0, z0⟩, fun e => le_antisymm ?_ z0, fun e => le_antisymm ?_ y0⟩
  · rw [e] at h2; exact nonpos_of_mul_nonpos_right (a := 1 - g) (by linarith) (sub_pos.2 g1)
  · rw [e] at h1; exact nonpos_of_mul_nonpos_right (a := 1 - b) (by linarith) (sub_pos.2 b1)

/-- **All coefficients less than `1`:** the products of the `P l` are positive. -/
theorem acute (hp : LinearIndependent ℝ p) (S : Shape q n c) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C) (small : ∀ l m, l ≠ m → coef q c l m < 1) (hik : i ≠ k) :
    0 < ⟪P i, P k⟫ ∧ ⟪P i, P k⟫ ≤ ⟪P i, P i⟫ := by
  have row := fun {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) => small_row hp S hN hs hC hP hij hjk hik (small i j hij) (small j i hij.symm)
  have num := fun {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) => two_numbers (coef_pos S hjk.symm) (small k i hik.symm) (small k j hjk.symm) (by
    have := mul_pos (sub_pos.2 hs) (Shape.R_pos S k)
    rw [coef_sum S hik.symm hij hjk.symm] at this; linarith) (row hij hjk hik).2.1 (row hij hjk hik).2.2
  obtain ⟨j, hij, hjk⟩ : ∃ j : Fin 3, i ≠ j ∧ j ≠ k := by revert i k; decide
  refine ⟨(num hij hjk hik).1.1.lt_of_ne fun z => ?_, by rw [real_inner_comm]; exact (row hjk.symm hij.symm hik.symm).1.1⟩
  have z1 := (num hij hjk hik).2.1 z.symm
  have z2 := (num hik hjk.symm hij).2.2 (by rw [real_inner_comm]; exact z1)
  obtain ⟨s, s0, k⟩ := tilt hp S hN hs hC hP hij hjk hik (small i j hij) (small j i hij.symm)
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at k
  rw [← z, z1, z2] at k
  linarith [mul_pos (coef_pos S hjk.symm) (mul_pos s0 (real_inner_self_pos.2 (ne_zero hp S.c_pos hs hC hP j)))]

/-! ## All possible tips -/

/-- The coefficients of `A l`, if the common point of the three planes is the origin. -/
def rows (b g : Fin 3 → ℝ) (l m : Fin 3) : ℝ := if m = l then 0 else if m = l + 1 then b l else g l

/-- The coefficients of `A l`, if the tip `∑ m, c m • P m` is the origin. -/
noncomputable def tipRows (b g c : Fin 3 → ℝ) (l m : Fin 3) : ℝ := rows b g l m + c m * ((b l + g l - 1) / (1 - ∑ m, c m))

/-- The numbers of the plane of `P i`, `A (i + 1)`, `A (i + 2)`, with the common point as the origin. -/
noncomputable def sides (b g : Fin 3 → ℝ) (i m : Fin 3) : ℝ := if m = i then 1 else if m = i + 1 then (1 - b (i + 2)) / g (i + 2) else (1 - g (i + 1)) / b (i + 1)

/-- The numbers of a plane, if the tip is the origin. -/
noncomputable def move (c F : Fin 3 → ℝ) (m : Fin 3) : ℝ := (F m - ∑ m, F m * c m) / (1 - ∑ m, F m * c m)

theorem sum_rows (F : Fin 3 → ℝ) (l : Fin 3) : ∑ m, F m * rows b g l m = b l * F (l + 1) + g l * F (l + 2) := by
  fin_cases l <;> simp [rows, Fin.sum_univ_three] <;> ring

theorem sum_rows_vec (l : Fin 3) : ∑ m, rows b g l m • P m = b l • P (l + 1) + g l • P (l + 2) := by
  fin_cases l <;> simp [rows, Fin.sum_univ_three, add_comm]

theorem sum_rows_one (l : Fin 3) : ∑ m, rows b g l m = b l + g l := by simpa using sum_rows (b := b) (g := g) (fun _ => 1) l

theorem rows_next (l : Fin 3) : rows b g l (l + 1) = b l := by rw [rows, ite_eq_right (by revert l; decide), ite_eq_left rfl]

theorem rows_before (l : Fin 3) : rows b g (l + 1) l = g (l + 1) := by rw [rows, ite_eq_right (by revert l; decide), ite_eq_right (by revert l; decide)]

theorem sum_tipRows (hs : ∑ m, c m ≠ 1) (l : Fin 3) : ∑ m, tipRows b g c l m - 1 = (b l + g l - 1) / (1 - ∑ m, c m) := by
  have s0 : 1 - ∑ m, c m ≠ 0 := sub_ne_zero.2 hs.symm
  simp only [tipRows, Finset.sum_add_distrib, sum_rows_one, ← Finset.sum_mul]
  field_simp; ring

theorem coef_tipRows (hs : ∑ m, c m ≠ 1) (l m : Fin 3) : coef (tipRows b g c) c l m = rows b g l m := by
  rw [coef, sum_tipRows hs, tipRows]; ring

/-- The points from the tip. -/
theorem tipRows_vec (hs : ∑ m, c m ≠ 1) (l : Fin 3) : ∑ m, tipRows b g c l m • (P m - ∑ m, c m • P m) = b l • P (l + 1) + g l • P (l + 2) - ∑ m, c m • P m := by
  have e := sum_tipRows (b := b) (g := g) hs l
  have a : ∑ m, tipRows b g c l m • P m = b l • P (l + 1) + g l • P (l + 2) + ((b l + g l - 1) / (1 - ∑ m, c m)) • ∑ m, c m • P m := by
    rw [Finset.smul_sum, ← sum_rows_vec, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [tipRows]; module
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [a, show ∑ m, tipRows b g c l m = (b l + g l - 1) / (1 - ∑ m, c m) + 1 by linarith]
  module

theorem value_lt {F : Fin 3 → ℝ} (hc : ∀ l, 0 < c l) (hs : ∑ m, c m < 1) (hF : ∀ l, F l ≤ 1) : 0 < 1 - ∑ m, F m * c m := by
  have : ∑ m, F m * c m ≤ ∑ m, c m := Finset.sum_le_sum fun m _ => by have := mul_le_mul_of_nonneg_right (hF m) (hc m).le; linarith
  linarith

/-- The value of a plane at `A l`, from the tip. -/
theorem move_value {F : Fin 3 → ℝ} (hs : ∑ m, c m ≠ 1) (hF : 1 - ∑ m, F m * c m ≠ 0) (l : Fin 3) : ∑ m, move c F m * tipRows b g c l m = 1 - (1 - (b l * F (l + 1) + g l * F (l + 2))) / (1 - ∑ m, F m * c m) := by
  have e := sum_tipRows (b := b) (g := g) hs l
  have a : ∑ m, F m * tipRows b g c l m = b l * F (l + 1) + g l * F (l + 2) + (∑ m, F m * c m) * ((b l + g l - 1) / (1 - ∑ m, c m)) := by
    simp only [tipRows, mul_add, Finset.sum_add_distrib, sum_rows, ← mul_assoc, ← Finset.sum_mul]
  have a' : ∑ m, move c F m * tipRows b g c l m = (∑ m, F m * tipRows b g c l m - (∑ m, F m * c m) * ∑ m, tipRows b g c l m) / (1 - ∑ m, F m * c m) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => by rw [move]; ring
  rw [a', a, show ∑ m, tipRows b g c l m = (b l + g l - 1) / (1 - ∑ m, c m) + 1 by linarith]
  generalize (b l + g l - 1) / (1 - ∑ m, c m) = R
  field_simp; ring

theorem move_lt {F : Fin 3 → ℝ} (hF : 0 < 1 - ∑ m, F m * c m) {m : Fin 3} (h : F m < 1) : move c F m < 1 := by
  rw [move, div_lt_one hF]; linarith

/-- The values at the two vertices `A l` of a side face. -/
theorem sides_value (hb : ∀ l, 0 < b l) (hg : ∀ l, 0 < g l) {i l : Fin 3} (h : i ≠ l) : b l * sides b g i (l + 1) + g l * sides b g i (l + 2) = 1 := by
  have b0 := (hb 0).ne'
  have b1 := (hb 1).ne'
  have b2 := (hb 2).ne'
  have g0 := (hg 0).ne'
  have g1 := (hg 1).ne'
  have g2 := (hg 2).ne'
  fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [sides]; field_simp; ring)

theorem sides_lt (hb : ∀ l, 0 < b l) (hg : ∀ l, 0 < g l) (ha : ∀ l, 1 < b l + g l) {i l : Fin 3} (h : i ≠ l) : sides b g i l < 1 := by
  rw [sides, ite_eq_right h.symm]
  split_ifs
  · rw [div_lt_one (hg _)]; linarith [ha (i + 2)]
  · rw [div_lt_one (hb _)]; linarith [ha (i + 1)]

/-- The value at the vertex `A i` that is not on the side face. -/
theorem sides_below (hb : ∀ l, 0 < b l) (hg : ∀ l, 0 < g l) {i : Fin 3} (h : b i * b (i + 1) * (1 - b (i + 2)) + g i * g (i + 2) * (1 - g (i + 1)) < b (i + 1) * g (i + 2)) : b i * sides b g i (i + 1) + g i * sides b g i (i + 2) < 1 := by
  have i1 : i + 1 ≠ i := by clear h; revert i; decide
  have i2 : i + 2 ≠ i := by clear h; revert i; decide
  have i3 : i + 2 ≠ i + 1 := by clear h; revert i; decide
  have e1 : sides b g i (i + 1) = (1 - b (i + 2)) / g (i + 2) := by rw [sides, ite_eq_right i1, ite_eq_left rfl]
  have e2 : sides b g i (i + 2) = (1 - g (i + 1)) / b (i + 1) := by rw [sides, ite_eq_right i2, ite_eq_right i3]
  have b1 := hb (i + 1)
  have g2 := hg (i + 2)
  rw [e1, e2]
  have : b i * ((1 - b (i + 2)) / g (i + 2)) + g i * ((1 - g (i + 1)) / b (i + 1)) = (b i * b (i + 1) * (1 - b (i + 2)) + g i * g (i + 2) * (1 - g (i + 1))) / (b (i + 1) * g (i + 2)) := by
    have := b1.ne'
    have := g2.ne'
    field_simp
  rw [this, div_lt_one (mul_pos b1 g2)]; exact h

theorem rows_pos (hb : ∀ l, 0 < b l) (hg : ∀ l, 0 < g l) {l m : Fin 3} (h : m ≠ l) : 0 < rows b g l m := by
  rw [rows, ite_eq_right h]; split_ifs
  exacts [hb l, hg l]

/-- The two inequalities that contain `(p, q)`, a row of coefficients, say that its sum is larger than `1`. -/
theorem one_lt_of_closed {a b u v p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q) (h1 : a * v * (1 - p) + u * q * (1 - b) < v * q) (h2 : v * p * (1 - a) + b * u * (1 - q) < p * u) : 1 < p + q := by
  by_contra! H
  have k1 : (a - 1) * v < (b - 1) * u := lt_of_mul_lt_mul_left (by linarith [mul_nonneg (mul_pos ha hv).le (sub_nonneg.2 H)]) hq.le
  have k2 : (b - 1) * u < (a - 1) * v := lt_of_mul_lt_mul_left (by linarith [mul_nonneg (mul_pos hb hu).le (sub_nonneg.2 H)]) hp.le
  exact lt_asymm k1 k2

/-- **The points `A l` are on the outer side of the plane of the `P l`.** This follows from the other condition on the six vertices. -/
theorem sum_of_closed (hb : ∀ l, 0 < b l) (hg : ∀ l, 0 < g l) (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2)) (l : Fin 3) : 1 < b l + g l := by
  have e : ∀ l : Fin 3, l + 1 + 1 = l + 2 ∧ l + 1 + 2 = l ∧ l + 2 + 1 = l ∧ l + 2 + 2 = l + 1 := by decide
  obtain ⟨e1, e2, e3, e4⟩ := e l
  have h1 := hcl (l + 1)
  have h2 := hcl (l + 2)
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  exact one_lt_of_closed (hb _) (hg _) (hg _) (hb _) (hb _) (hg _) h1 h2

/-- **The nine faces, from the six vertices and the tip.** -/
theorem faces (hb : ∀ l, 0 < b l) (hg : ∀ l, 0 < g l) (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2)) (hc : ∀ l, 0 < c l) (hs : ∑ m, c m < 1) :
    HasFacesAroundTheTip (tipRows b g c) (fun i => move c (sides b g i)) c := by
  have ha := sum_of_closed hb hg hcl
  have a0 : ∀ l, 0 < (b l + g l - 1) / (1 - ∑ m, c m) := fun l => div_pos (by linarith [ha l]) (sub_pos.2 hs)
  have le : ∀ i l, sides b g i l ≤ 1 := fun i l => by
    by_cases h : i = l
    · rw [h, sides, ite_eq_left rfl]
    · exact (sides_lt hb hg ha h).le
  have v := fun i => value_lt hc hs (le i)
  have dg : ∀ l, tipRows b g c l l = c l * ((b l + g l - 1) / (1 - ∑ m, c m)) := fun l => by rw [tipRows, rows, ite_eq_left rfl, zero_add]
  refine ⟨fun l m => ?_, hc, fun l => ?_, fun m l h => ?_, fun i => ?_, fun i l h => ⟨move_lt (v i) (sides_lt hb hg ha h), ?_⟩, fun i => ?_⟩
  · by_cases h : m = l
    · rw [h, dg]; exact mul_pos (hc l) (a0 l)
    · exact add_pos (rows_pos hb hg h) (mul_pos (hc m) (a0 l))
  · rw [sum_tipRows hs.ne, dg]
  · rw [sum_tipRows hs.ne, tipRows]; linarith [rows_pos (b := b) (g := g) hb hg h]
  · change move c (sides b g i) i = 1
    rw [move, show sides b g i i = 1 by rw [sides, ite_eq_left rfl]]; exact div_self (v i).ne'
  · rw [move_value hs.ne (v i).ne', sides_value hb hg h]; simp
  · rw [move_value hs.ne (v i).ne']
    linarith [div_pos (sub_pos.2 (sides_below hb hg (hcl i))) (v i)]

/-- The vectors from the tip are independent. -/
theorem independent (hP : LinearIndependent ℝ P) (hs : ∑ m, c m ≠ 1) : LinearIndependent ℝ fun l => P l - ∑ m, c m • P m := by
  rw [Fintype.linearIndependent_iff] at hP ⊢
  intro y e
  have k := hP (fun l => y l - (∑ m, y m) * c l) (by
    rw [← e]
    simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, mul_smul, ← Finset.smul_sum])
  have k' : ∑ l, (y l - (∑ m, y m) * c l) = 0 := Finset.sum_eq_zero fun l _ => k l
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at k'
  have z : ∑ m, y m = 0 := (mul_eq_zero.1 (show (∑ m, y m) * (1 - ∑ m, c m) = 0 by linarith)).resolve_right (sub_ne_zero.2 hs.symm)
  intro l
  have := k l
  rwa [z, zero_mul, sub_zero] at this

/-- **All possible tips.** This direction does not need the last condition on the six vertices. -/
theorem tips {d : Fin 3 → ℝ} (ha : ∀ l, 1 < b l + g l) (hI : LinearIndependent ℝ fun l => P l - ∑ m, c m • P m) (hA : ∀ l, ∑ m, q l m • (P m - ∑ m, c m • P m) = b l • P (l + 1) + g l • P (l + 2) - ∑ m, c m • P m)
    (S : Shape q n d) : ((∀ l, 0 < c l) ∧ ∑ m, c m < 1) ∧ q = tipRows b g c ∧ d = c := by
  have hs : ∑ m, c m ≠ 1 := fun e => by
    have k := Fintype.linearIndependent_iff.1 hI c (by rw [show ∑ l, c l • (P l - ∑ m, c m • P m) = ∑ l, c l • P l - (∑ l, c l) • ∑ m, c m • P m by simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul], e, one_smul, sub_self])
    simp [k] at e
  have hq : ∀ l m, q l m = tipRows b g c l m := fun l m => by
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hI (fun m => q l m - tipRows b g c l m) ?_ m)
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [hA, tipRows_vec hs, sub_self]
  have e : q = tipRows b g c := funext fun l => funext fun m => hq l m
  have R := fun l => Shape.R_pos S l
  simp only [e, fun l => sum_tipRows (b := b) (g := g) hs l] at R
  have s0 : 0 < 1 - ∑ m, c m := by
    by_contra! C
    exact absurd (R 0) (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by linarith [ha 0]) C))
  have dg : ∀ l, q l l = c l * ((b l + g l - 1) / (1 - ∑ m, c m)) := fun l => by rw [hq, tipRows, rows, ite_eq_left rfl, zero_add]
  refine ⟨⟨fun l => pos_of_mul_pos_left (by rw [← dg]; exact S.pos l l) (R l).le, by linarith⟩, e, funext fun l => ?_⟩
  have k := S.diag l
  rw [dg, e, sum_tipRows hs] at k
  exact mul_right_cancel₀ (R l).ne' k

/-- The value of the plane of `p i`, `A (i + 1)`, `A (i + 2)` at `A l`, with the coefficients at the common point. -/
theorem side_value (l : Fin 3) : 1 - ∑ m, n i m * q l m = ∑ m, (1 - n i m) * coef q c l m - (∑ m, q l m - 1) * (1 - ∑ m, c m * (1 - n i m)) := by
  simp only [coef, Fin.sum_univ_three]; ring

/-- **The condition on the six vertices**, from the nine faces. With `chart` and `coef_sum` this is the converse of `faces`: Every solid with these faces and `∑ m, c m < 1` is given by six vertices and a tip. -/
theorem closed (S : Shape q n c) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    coef q c i j * coef q c j k * (1 - coef q c k i) + coef q c i k * coef q c k j * (1 - coef q c j i) < coef q c j k * coef q c k j := by
  have z : ∀ l, coef q c l l = 0 := fun l => sub_eq_zero.2 (S.diag l).symm
  have s0 := sub_pos.2 hs
  have V := fun l => side_value (q := q) (n := n) (c := c) (i := i) l
  have T := fun l => sum_three hij hjk hik fun m => (1 - n i m) * coef q c l m
  have vi := V i
  have vj := V j
  have vk := V k
  rw [T, S.one, z] at vi vj vk
  rw [(S.face i j hij).2] at vj
  rw [(S.face i k hik).2] at vk
  have y := sub_pos.2 (S.below i)
  rw [vi] at y
  have xk := sub_pos.2 (S.face i k hik).1
  have bj := coef_pos S hjk
  have bk := coef_pos S hjk.symm
  have si := coef_sum S hij hjk hik
  have sj := coef_sum S hij.symm hik hjk
  have sk := coef_sum S hik.symm hij hjk.symm
  generalize 1 - ∑ m, c m * (1 - n i m) = Z at *
  have Z0 : 0 < Z := pos_of_mul_pos_right (a := ∑ m, q j m - 1) (by linarith [mul_pos xk bj]) (Shape.R_pos S j).le
  have main := mul_pos (mul_pos s0 (mul_pos bj bk)) y
  refine sub_pos.1 (pos_of_mul_pos_right (a := Z) ?_ Z0.le)
  refine main.trans_eq ?_
  linear_combination -(1 - ∑ m, c m) * coef q c i j * coef q c j k * vk - (1 - ∑ m, c m) * coef q c i k * coef q c k j * vj + Z * coef q c i j * coef q c j k * sk + Z * coef q c i k * coef q c k j * sj - Z * coef q c j k * coef q c k j * si

/-! ## Many tips -/

/-- **Finitely many tips are in the solid with one tip** near the common point. -/
theorem one_tip {W : Set ℝ³} {V : Finset ℝ³} (hW : ∀ l, P l ∈ W) (hV : ∀ v ∈ V, v ∈ convexHull ℝ W ∨ ∃ c : Fin 3 → ℝ, (∀ l, 0 < c l) ∧ ∑ l, c l < 1 ∧ v = ∑ l, c l • P l) :
    ∃ c : Fin 3 → ℝ, (∀ l, 0 < c l) ∧ ∑ l, c l < 1 ∧ ∀ v ∈ V, v ∈ convexHull ℝ (insert (∑ l, c l • P l) W) := by
  have key : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ v ∈ V, v ∈ convexHull ℝ (insert (∑ l, e • P l) W) := by
    refine (Filter.eventually_all_finset V).2 fun v hv => ?_
    rcases hV v hv with a | ⟨c, c0, c1, rfl⟩
    · exact .of_forall fun e => convexHull_mono (Set.subset_insert _ _) a
    · have E := fun l => near_pos (-3 * c l - (1 - ∑ m, c m)) (c0 l)
      filter_upwards [near_pos (-3) one_pos, E 0, E 1, E 2] with e e0 h0 h1 h2
      obtain ⟨r, hr⟩ : ∃ r, r = (1 - ∑ m, c m) / (1 + e * -3) := ⟨_, rfl⟩
      have hr' : r * (1 + e * -3) = 1 - ∑ m, c m := by rw [hr]; exact div_mul_cancel₀ _ e0.ne'
      have r0 : 0 < r := by rw [hr]; exact div_pos (sub_pos.2 c1) e0
      have pos : ∀ l, 0 < c l + e * (-3 * c l - (1 - ∑ m, c m)) → 0 ≤ c l - r * e := fun l h => by
        refine (pos_of_mul_pos_left (b := 1 + e * -3) ?_ e0.le).le
        have : (c l - r * e) * (1 + e * -3) = c l + e * (-3 * c l - (1 - ∑ m, c m)) := by linear_combination -e * hr'
        rw [this]; exact h
      have k := (convex_convexHull ℝ (insert (∑ l, e • P l) W)).sum_mem (t := univ) (w := ![r, c 0 - r * e, c 1 - r * e, c 2 - r * e]) (z := ![∑ l, e • P l, P 0, P 1, P 2])
        (by intro a _; fin_cases a; exacts [r0.le, pos 0 h0, pos 1 h1, pos 2 h2])
        (by rw [Fin.sum_univ_four]; change r + (c 0 - r * e) + (c 1 - r * e) + (c 2 - r * e) = 1; rw [Fin.sum_univ_three] at hr'; linarith)
        (by intro a _; fin_cases a; exacts [subset_convexHull ℝ _ (.inl rfl), subset_convexHull ℝ _ (.inr (hW 0)), subset_convexHull ℝ _ (.inr (hW 1)), subset_convexHull ℝ _ (.inr (hW 2))])
      convert k using 1
      rw [Fin.sum_univ_four]
      change _ = r • (∑ l, e • P l) + (c 0 - r * e) • P 0 + (c 1 - r * e) • P 1 + (c 2 - r * e) • P 2
      rw [Fin.sum_univ_three, Fin.sum_univ_three]; module
  obtain ⟨e, ⟨h, e1⟩, e0⟩ := ((key.and (near_pos (-3) one_pos)).and self_mem_nhdsWithin).exists
  have e0 : 0 < e := e0
  exact ⟨fun _ => e, fun _ => e0, by rw [Fin.sum_univ_three]; linarith, h⟩

/-- **From the tip as the origin back to the six vertices.** -/
theorem of_every {V : Finset ℝ³} (hs : ∑ m, c m ≠ 1) (hE : Every (fun l => P l - ∑ m, c m • P m) (tipRows b g c)) (h1 : ∀ l, P l ∈ V) (h2 : ∀ l, b l • P (l + 1) + g l • P (l + 2) ∈ V)
    (h3 : ∀ v ∈ V, v ∈ convexHull ℝ (insert (∑ l, c l • P l) (Set.range P ∪ Set.range fun l => b l • P (l + 1) + g l • P (l + 2)))) : IsLocallyRupert V := by
  refine isLocallyRupert_of_isLocallyRupert_image_add (-∑ m, c m • P m) V (hE _ (fun l => Finset.mem_image.2 ⟨_, h1 l, neg_add_eq_sub _ _⟩) (fun l => Finset.mem_image.2 ⟨_, h2 l, ?_⟩) ?_)
  · rw [tipRows_vec hs, neg_add_eq_sub]
  · have conv := (convex_convexHull ℝ (tipAndTwoTriangles (fun l => P l - ∑ m, c m • P m) (tipRows b g c) : Set ℝ³)).translate_preimage_right (-∑ m, c m • P m)
    rw [Finset.coe_image]
    rintro _ ⟨v, hv, rfl⟩
    refine convexHull_min ?_ conv (h3 v hv)
    rintro y (rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩) <;> refine subset_convexHull ℝ _ ?_
    · change -∑ m, c m • P m + ∑ m, c m • P m ∈ _
      rw [neg_add_cancel]; simp [tipAndTwoTriangles]
    · change -∑ m, c m • P m + P l ∈ _
      rw [neg_add_eq_sub]; fin_cases l <;> simp [tipAndTwoTriangles]
    · change -∑ m, c m • P m + (b l • P (l + 1) + g l • P (l + 2)) ∈ _
      rw [neg_add_eq_sub, ← tipRows_vec hs]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))

/-! ## The triangle `A 0`, `A 1`, `A 2`, if three coefficients are large -/

/-- The numbers of the plane of `A 0`, `A 1`, `A 2`. -/
noncomputable def top (b g : Fin 3 → ℝ) (l : Fin 3) : ℝ := (b l * b (l + 1) - g (l + 2) * b (l + 1) + g l * g (l + 2)) / (b 0 * b 1 * b 2 + g 0 * g 1 * g 2)

theorem top_value (h : b 0 * b 1 * b 2 + g 0 * g 1 * g 2 ≠ 0) (l : Fin 3) : b l * top b g (l + 1) + g l * top b g (l + 2) = 1 := by
  fin_cases l <;> simp [top] <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq h] <;> ring

theorem small_product (hb : ∀ l, 1 ≤ b l) (hg : ∀ l, 0 < g l ∧ g l ≤ 1) (l : Fin 3) : g l * (1 - g (l + 1)) < b (l + 1) := by
  have a := mul_nonneg (sub_nonneg.2 (hg l).2) (sub_nonneg.2 (hg (l + 1)).2)
  linarith [hb (l + 1), (hg (l + 1)).1]

theorem top_lt (hb : ∀ l, 1 ≤ b l) (hg : ∀ l, 0 < g l ∧ g l ≤ 1) (l : Fin 3) : top b g l < 1 := by
  have b0 : ∀ l, 0 < b l := fun l => one_pos.trans_le (hb l)
  have e : b 0 * b 1 * b 2 + g 0 * g 1 * g 2 = b l * b (l + 1) * b (l + 2) + g l * g (l + 1) * g (l + 2) := by fin_cases l <;> simp <;> ring
  have a := mul_nonneg (mul_pos (b0 l) (b0 (l + 1))).le (sub_nonneg.2 (hb (l + 2)))
  have a' := mul_pos (hg (l + 2)).1 (sub_pos.2 (small_product hb hg l))
  rw [top, e, div_lt_one (add_pos (mul_pos (mul_pos (b0 _) (b0 _)) (b0 _)) (mul_pos (mul_pos (hg _).1 (hg _).1) (hg _).1))]
  linarith

/-! ## The statements -/

theorem _root_.MinimalityExtra.threeLargeCoefficientsInCycleLocally : ThreeLargeCoefficientsInCycleLocally := by
  intro p q b c H π hp S hH large small
  exact (cycle_every (π := π) hp (shape_of S) hH (fun l => by have := large l; rw [coef]; linarith) (fun l => by have := small l; rw [coef]; linarith)).self

theorem _root_.MinimalityExtra.sixVerticesThreeLargeCoefficientsLocally : SixVerticesThreeLargeCoefficientsLocally := by
  intro P b g V hP hb hg A h1 h2 h3
  obtain ⟨c, c0, cs, h⟩ := one_tip (fun l => Set.mem_union_left _ (Set.mem_range_self l)) h3
  have b0 : ∀ l, 0 < b l := fun l => one_pos.trans_le (hb l)
  have g0 := fun l => (hg l).1
  have F := faces (b := b) (g := g) (c := c) b0 g0 (fun l => by
    have a := mul_nonneg (mul_pos (b0 l) (b0 (l + 1))).le (sub_nonneg.2 (hb (l + 2)))
    have a' := mul_pos (g0 (l + 2)) (sub_pos.2 (small_product hb hg l))
    linarith) c0 cs
  have v := value_lt c0 cs fun l => (top_lt hb hg l).le
  refine of_every cs.ne (cycle_every (π := 1) (h := move c (top b g)) (independent hP cs.ne) (shape_of F) (fun l => ⟨move_lt v (top_lt hb hg l), ?_⟩) (fun l => ?_) fun l => ?_) h1 h2 h
  · rw [move_value cs.ne v.ne', top_value (add_pos (mul_pos (mul_pos (b0 _) (b0 _)) (b0 _)) (mul_pos (mul_pos (g0 _) (g0 _)) (g0 _))).ne']; simp
  · rw [coef_tipRows cs.ne]; exact (hb l).trans_eq (rows_next l).symm
  · rw [coef_tipRows cs.ne]; exact (rows_before l).trans_le (hg (l + 1)).2

theorem _root_.MinimalityExtra.tipsOfSixVertices : TipsOfSixVertices := by
  intro P b g c hP h hcl T
  have hb := fun l => (h l).1
  have hg := fun l => (h l).2
  exact ⟨fun ⟨q, n, d, hI, hA, F⟩ => (tips (sum_of_closed hb hg hcl) hI hA (shape_of F)).1, fun ⟨c0, cs⟩ => ⟨_, _, c, independent hP cs.ne, tipRows_vec cs.ne, faces hb hg hcl c0 cs⟩⟩

theorem _root_.MinimalityExtra.anglesAtCommonPointOfThreePlanesAreAcute : AnglesAtCommonPointOfThreePlanesAreAcute := by
  intro P b g V hP h hcl small A h1 h2 h3 hN l m hlm
  obtain ⟨c, c0, cs, hc⟩ := one_tip (fun l => Set.mem_union_left _ (Set.mem_range_self l)) h3
  have F := faces (fun l => (h l).1) (fun l => (h l).2) hcl c0 cs
  refine acute (C := ∑ m, c m • P m) (independent hP cs.ne) (shape_of F) (fun hE => hN (of_every cs.ne hE h1 h2 hc)) cs ?_ (fun l => (sub_add_cancel _ _).symm) (fun l m _ => ?_) hlm
  · have : ∑ l, c l • (P l - ∑ m, c m • P m) = (1 - ∑ l, c l) • ∑ m, c m • P m := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
    rw [this, inv_smul_smul₀ (sub_pos.2 cs).ne']
  · rw [coef_tipRows cs.ne, rows]; split_ifs
    exacts [one_pos, (small l).1, (small l).2]

/-! ## Examples -/

/-- An example for `threeLargeCoefficientsInCycleLocally`: all lengths and all angles. -/
theorem threeRows_all (hp : LinearIndependent ℝ p) : IsLocallyRupert (tipAndTwoTriangles p threeRows) := by
  refine threeLargeCoefficientsInCycleLocally p threeRows _ _ _ 1 hp threeRows_faces threeRows_top (fun l => ?_) (fun l => ?_) <;> fin_cases l <;> norm_num [threeRows, Fin.sum_univ_three]

/-- An example for `sixVerticesThreeLargeCoefficientsLocally`: six vertices and two tips, for all lengths and all angles. -/
theorem halfRows_all (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => (1 : ℝ) • P (l + 1) + (1 / 2 : ℝ) • P (l + 2)) ∪ {∑ l, (1 / 4 : ℝ) • P l, ∑ l, (![1 / 2, 1 / 4, 1 / 5] : Fin 3 → ℝ) l • P l}) := by
  refine sixVerticesThreeLargeCoefficientsLocally P (fun _ => 1) (fun _ => 1 / 2) _ hP (fun _ => le_rfl) (fun _ => by norm_num) (fun l => ?_) (fun l => ?_) fun v hv => ?_
  · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ l)))
  · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun l => (1 : ℝ) • P (l + 1) + (1 / 2 : ℝ) • P (l + 2)) (mem_univ l)))
  · simp only [mem_union, mem_image, mem_univ, true_and, mem_insert, mem_singleton] at hv
    rcases hv with (⟨l, rfl⟩ | ⟨l, rfl⟩) | rfl | rfl
    · exact .inl (subset_convexHull ℝ _ (.inl ⟨l, rfl⟩))
    · exact .inl (subset_convexHull ℝ _ (.inr ⟨l, rfl⟩))
    · exact .inr ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num [Fin.sum_univ_three], rfl⟩
    · exact .inr ⟨_, fun l => by fin_cases l <;> norm_num, by norm_num [Fin.sum_univ_three], rfl⟩

/-- An example for `anglesAtCommonPointOfThreePlanesAreAcute`: three perpendicular vectors of any lengths, and one tip. -/
theorem rightRows_all (hP : LinearIndependent ℝ P) (hr : ∀ l m, l ≠ m → ⟪P l, P m⟫ = 0) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => (3 / 4 : ℝ) • P (l + 1) + (3 / 4 : ℝ) • P (l + 2)) ∪ {∑ l, (1 / 4 : ℝ) • P l}) := by
  by_contra hN
  have k := anglesAtCommonPointOfThreePlanesAreAcute P (fun _ => 3 / 4) (fun _ => 3 / 4) _ hP (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun l => ?_) (fun l => ?_) (fun v hv => ?_) hN 0 1 (by decide)
  · rw [hr 0 1 (by decide)] at k; exact lt_irrefl _ k.1
  · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ l)))
  · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun l => (3 / 4 : ℝ) • P (l + 1) + (3 / 4 : ℝ) • P (l + 2)) (mem_univ l)))
  · simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton] at hv
    rcases hv with (⟨l, rfl⟩ | ⟨l, rfl⟩) | rfl
    · exact .inl (subset_convexHull ℝ _ (.inl ⟨l, rfl⟩))
    · exact .inl (subset_convexHull ℝ _ (.inr ⟨l, rfl⟩))
    · exact .inr ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num [Fin.sum_univ_three], rfl⟩

end MinimalityExtra.SixVertices
