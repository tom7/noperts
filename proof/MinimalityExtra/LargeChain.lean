module

public import MinimalityExtra.ThreeLargeEntries

/-!
# Six vertices, and a chain of large coefficients

Proofs of `SixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert` and `SixVerticesWithAShortChainOfLargeCoefficientsAreLocallyRupert`. The common point of three planes is the origin, as in `SixVertices.lean`. `e i j` is `coef q c i j`, the coefficient of `A i` at `P j`. The large coefficients are `e i j` and `e j k`, and `e i k` can be large too.

- `setup`: a view `∑ l, r l • P l`, with the signs of all faces and the heights of all vertices.
- `wide_rows`: the heights at a view with the outline `P j`, `P k`, `A j`, `A k`. The coordinate of `P i` can be negative, as long as the tip is hidden.
- `pierce_row`: the heights at a view with the outline `P j`, `P k`, `P i`, `A k`.
- `first_row`: the view from `P k` to `P i`. The outline is `P j`, `A i`, `A j`, `P k` and the tip. So the tip is not lower than `P j` and `P k`.
- `tops`, `numbers_*`: inequalities without geometry.
- `corners`: the directions `P i` and `P k`. `short`: the theorem for every tip. `chain`: the theorem for one tip.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LargeChain

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices MinimalityExtra.EdgeShadowRules MinimalityExtra.ThreeLargeEntries

variable {x : Fin 7 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {t f g' : Fin 3 → ℝ³} {p P : Fin 3 → ℝ³} {u v m C : ℝ³} {b g c h r : Fin 3 → ℝ} {i j k : Fin 3}

/-! ## The numbers -/

/-- The values of the plane of `A i`, `A j`, `A k` in the directions `P i`, `P j`, `P k`. The rows of the coefficients are `(0, a, u)`, `(b, 0, v)`, `(p, q, 0)`. -/
theorem tops {a b u v p q Hi Hj Hk T : ℝ} (ha : 1 ≤ a) (hv : 1 ≤ v) (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1) (hD : q ≤ a * (1 - p) + q * u)
    (e1 : a * Hj + u * Hk = T) (e2 : b * Hi + v * Hk = T) (e3 : p * Hi + q * Hj = T) (li : Hi < T) (lj : Hj < T) (T0 : 0 < T) : 0 < Hi ∧ 0 < Hk ∧ Hk < Hi := by
  have a0 : 0 < a := by linarith
  have v0 : 0 < v := by linarith
  refine ⟨pos_of_mul_pos_right (a := p) ?_ hp.le, pos_of_mul_pos_right (a := v) ?_ v0.le, sub_pos.1 (pos_of_mul_pos_right (a := q * u * b + a * p * v) ?_ (by positivity))⟩
  · linarith [mul_pos hq (sub_pos.2 lj), mul_pos (sub_pos.2 hq1) T0]
  · linarith [mul_pos hb (sub_pos.2 li), mul_pos (sub_pos.2 hb1) T0]
  · have e : (q * u * b + a * p * v) * (Hi - Hk) = T * ((b + v - 1) * (a - q) + (a * (1 - p) + q * u - q)) := by
      linear_combination q * u * e2 - v * (q * e1 - a * e3) - b * (q * e1 - a * e3) - a * p * e2
    rw [e]
    exact mul_pos T0 (add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (by linarith))

/-- The contradiction at the view `P j`. -/
theorem numbers_short {a b u v p q D0 E0 E1 E2 : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hv : 0 < v) (hq : 0 < q) (cl : a * v * (1 - p) + u * q * (1 - b) < v * q) (E1p : 0 < E1)
    (r2 : q * E0 + p * E1 ≤ E1) (r3 : v * E1 + b * D0 ≤ D0) (r4 : v * E1 + b * D0 ≤ u * E1 + a * E2) (s : E2 ≤ b * E2 + v * E0) : False := by
  linarith [mul_pos E1p (sub_pos.2 cl), mul_nonneg (mul_pos hv ha).le (sub_nonneg.2 r2), mul_nonneg (mul_pos ha hq).le (sub_nonneg.2 s), mul_nonneg (mul_pos hq (sub_pos.2 hb1)).le (sub_nonneg.2 r4), mul_nonneg (mul_pos hq hb).le (sub_nonneg.2 r3)]

/-- The first view hides the tip in the second one, if `u ≤ v`. -/
theorem numbers_gate {a b u v p q D0 E0 E1 E2 : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 1 ≤ v) (hq : 0 < q) (cl : a * v * (1 - p) + u * q * (1 - b) < v * q) (uv : u ≤ v) (E1p : 0 < E1)
    (r2 : q * E0 + p * E1 ≤ E1) (r4 : v * E1 + b * D0 ≤ u * E1 + a * E2) : b * (D0 - E1) < a * (E2 - E0) := by
  have v0 : 0 < v := by linarith
  have k : 0 < q * (b + v - u) - a * (1 - p) := by
    refine pos_of_mul_pos_right (a := v) ?_ v0.le
    linarith [mul_nonneg hq.le (mul_nonneg (sub_nonneg.2 uv) (show 0 ≤ v - 1 + b by linarith))]
  refine sub_pos.1 (pos_of_mul_pos_right (a := q) ?_ hq.le)
  linarith [mul_pos E1p k, mul_nonneg ha.le (sub_nonneg.2 r2), mul_nonneg hq.le (sub_nonneg.2 r4)]

/-- The first view hides the tip in the second one, if `v ≤ u`. -/
theorem numbers_gate' {a b u v p q D0 E0 E1 E2 : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hv : 0 < v) (cl : a * v * (1 - p) + u * q * (1 - b) < v * q) (uv : v ≤ u) (hB : a * (1 - p) + q * u ≤ q * (b + v)) (E1p : 0 < E1) (D0E : E1 < D0)
    (r2 : q * E0 + p * E1 ≤ E1) (r4 : v * E1 + b * D0 ≤ u * E1 + a * E2) : E0 < E2 ∧ b * (D0 - E1) < (a + (u - v)) * (E2 - E0) := by
  have B := mul_nonneg E1p.le (sub_nonneg.2 hB)
  have R2 := mul_nonneg ha.le (sub_nonneg.2 r2)
  have R4 := mul_nonneg hq.le (sub_nonneg.2 r4)
  have l : E0 < E2 := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := q * a) ?_ (mul_pos hq ha).le)
    linarith [mul_pos (mul_pos hq hb) (sub_pos.2 D0E)]
  refine ⟨l, sub_pos.1 (pos_of_mul_pos_right (a := q) ?_ hq.le)⟩
  rcases uv.lt_or_eq with w | w
  · linarith [mul_pos hq (mul_pos (sub_pos.2 w) (sub_pos.2 l))]
  · subst w
    have k : 0 < q * b - a * (1 - p) := pos_of_mul_pos_right (a := v) (by linarith) hv.le
    linarith [mul_pos E1p k]

/-- If the tip is not hidden in the second view, it is lower than one of its neighbors in the first one. -/
theorem numbers_tip {a b c0 c1 c2 h0 h1 h2 : ℝ} (ha : 0 < a) (c1p : 0 < c1) (c2p : 0 < c2) (hc : c1 + c2 < 1) (G : b * h0 < a * h1) (h0p : 0 < h0) (hT : c0 * a ≤ b * (1 - c1 - c2))
    (t1 : h1 ≤ c0 * h0 + c1 * h1 + c2 * h2) (t2 : h2 ≤ c0 * h0 + c1 * h1 + c2 * h2) : False := by
  have k : (1 - c1 - c2) * h1 ≤ c0 * h0 := by
    rcases le_total h2 h1 with w | w
    · linarith [mul_nonneg c2p.le (sub_nonneg.2 w)]
    · linarith [mul_nonneg (show 0 ≤ 1 - c2 by linarith) (sub_nonneg.2 w)]
  linarith [mul_nonneg ha.le (sub_nonneg.2 k), mul_nonneg h0p.le (sub_nonneg.2 hT), mul_pos (show 0 < 1 - c1 - c2 by linarith) (sub_pos.2 G)]

/-- `A j` is lower than `P i` in the second view, if `u ≤ v`. -/
theorem numbers_low {a b u v p q D0 E0 E1 E2 : ℝ} (ha : 0 < a) (hb1 : b < 1) (hv : 0 < v) (hq : 0 < q) (cl : a * v * (1 - p) + u * q * (1 - b) < v * q) (E1p : 0 < E1)
    (r2 : q * E0 + p * E1 ≤ E1) (r4 : v * E1 + b * D0 ≤ u * E1 + a * E2) : b * (a * E2 - b * D0) + v * (a * E0 - b * E1) < a * E2 - b * D0 := by
  refine sub_pos.1 (pos_of_mul_pos_right (a := q) ?_ hq.le)
  linarith [mul_pos E1p (sub_pos.2 cl), mul_nonneg (mul_pos hv ha).le (sub_nonneg.2 r2), mul_nonneg (mul_pos hq (sub_pos.2 hb1)).le (sub_nonneg.2 r4)]

/-- The rows of the second view, if `A k` is lower than `P j` and `A j`. -/
theorem numbers_row {b v p q h0 h1 h2 : ℝ} (hq : 0 < q) (hq1 : q < 1) (hpq : 1 < p + q) (h0p : 0 ≤ h0) (s1 : p * h0 + q * h1 ≤ h1) (s2 : p * h0 + q * h1 ≤ b * h0 + v * h2) : h0 ≤ b * h0 + v * h2 := by
  refine le_of_mul_le_mul_left (a := 1 - q) ?_ (sub_pos.2 hq1)
  linarith [mul_nonneg hq.le (sub_nonneg.2 s1), mul_nonneg (sub_pos.2 hq1).le (sub_nonneg.2 s2), mul_nonneg (sub_pos.2 hpq).le h0p]

/-- All heights in the second view are zero, if `v ≤ u`. -/
theorem numbers_zero {a b u v p q D2 E0 E1 h0 h1 h2 : ℝ} (ha : 0 < a) (hb1 : b < 1) (hv : 0 < v) (hq : 0 < q) (hq1 : q < 1) (hpq : 1 < p + q) (uv : v ≤ u) (hB : a * (1 - p) + q * u ≤ q * (b + v)) (E1p : 0 < E1)
    (r1 : D2 ≤ E1) (r2 : q * E0 + p * E1 ≤ E1) (e2 : h2 = a * E0 - b * E1 + (u - v) * D2) (h0p : 0 ≤ h0) (s1 : p * h0 + q * h1 ≤ h1) (s2 : p * h0 + q * h1 ≤ b * h0 + v * h2) : h0 = 0 ∧ h1 = 0 ∧ h2 = 0 := by
  have k := numbers_row hq hq1 hpq h0p s1 s2
  have l2 : h2 ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := q) ?_ hq
    rw [e2]
    linarith [mul_nonneg E1p.le (sub_nonneg.2 hB), mul_nonneg ha.le (sub_nonneg.2 r2), mul_nonneg (mul_nonneg hq.le (sub_nonneg.2 uv)) (sub_nonneg.2 r1)]
  have l2' := mul_nonneg hv.le (neg_nonneg.2 l2)
  have z0 : h0 = 0 := le_antisymm (nonpos_of_mul_nonpos_right (a := 1 - b) (by linarith) (sub_pos.2 hb1)) h0p
  subst z0
  have l1 : 0 ≤ h1 := nonneg_of_mul_nonneg_right (a := 1 - q) (by linarith) (sub_pos.2 hq1)
  have z1 : h1 = 0 := le_antisymm (nonpos_of_mul_nonpos_right (a := q) (by linarith) hq) l1
  subst z1
  exact ⟨rfl, rfl, le_antisymm l2 (nonneg_of_mul_nonneg_right (a := v) (by linarith) hv)⟩

/-! ## A view in the coordinates of the common point -/

/-- The tip. -/
theorem tip_vec (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : C = c i • P i + c j • P j + c k • P k := by
  have e : (1 - ∑ m, c m) • C = ∑ m, c m • p m := by rw [hC, smul_inv_smul₀ (sub_pos.2 hs).ne']
  rw [sum_vec hij hjk hik fun m => c m • p m, sum_three hij hjk hik c] at e
  rw [hP, hP, hP]
  have : C = (1 - (c i + c j + c k)) • C + (c i + c j + c k) • C := by module
  rw [e] at this
  refine this.trans ?_; module

/-- **The view `∑ l, r l • P l`**, for the indices `0`, `1`, `2` and a positive determinant: the signs of the faces and the heights from the tip. -/
theorem setup (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hv : v = r i • P i + r j • P j + r k • P k) :
    ∃ (x : Fin 7 → ℝ³) (q' n' : Fin 3 → Fin 3 → ℝ) (c' h' : Fin 3 → ℝ) (t f g' : Fin 3 → ℝ³) (m u : ℝ³), Model x q' n' c' h' t f g' m ∧ (c' 0 = c i ∧ c' 1 = c j ∧ c' 2 = c k) ∧ u = dir c r i • (x 0 - x 6) + dir c r j • (x 1 - x 6) + dir c r k • (x 2 - x 6) ∧
      (⟪g' 0, u⟫ = ∑ l, level c (n i) l * r l ∧ ⟪g' 1, u⟫ = ∑ l, level c (n j) l * r l ∧ ⟪g' 2, u⟫ = ∑ l, level c (n k) l * r l ∧ ⟪m, u⟫ = ∑ l, level c h l * r l) ∧
      (⟪x 0 - x 6, u⟫ = (1 - ∑ m, c m) * (⟪P i, v⟫ - ⟪C, v⟫) ∧ ⟪x 1 - x 6, u⟫ = (1 - ∑ m, c m) * (⟪P j, v⟫ - ⟪C, v⟫) ∧ ⟪x 2 - x 6, u⟫ = (1 - ∑ m, c m) * (⟪P k, v⟫ - ⟪C, v⟫)) ∧
      (⟪x 3 - x 6, u⟫ = (1 - ∑ m, c m) * (⟪coef q c i j • P j + coef q c i k • P k, v⟫ - ⟪C, v⟫) ∧ ⟪x 4 - x 6, u⟫ = (1 - ∑ m, c m) * (⟪coef q c j i • P i + coef q c j k • P k, v⟫ - ⟪C, v⟫) ∧
        ⟪x 5 - x 6, u⟫ = (1 - ∑ m, c m) * (⟪coef q c k i • P i + coef q c k j • P j, v⟫ - ⟪C, v⟫)) ∧ (Opens x → Every p q) ∧ (IsLocallyRupert (univ.image x) → IsLocallyRupert (tipAndTwoTriangles p q)) := by
  have hv' : (1 - ∑ m, c m) • v = ∑ l, dir c r l • p l := by rw [← dir_vec hs hC hP, sum_vec hij hjk hik fun l => r l • P l, hv]
  obtain ⟨π, σ, x, t, f, g', ⟨rfl, rfl, rfl⟩, hσ, -, ⟨x0, x1, x2⟩, ⟨x3, x4, x5⟩, ho, back, hM⟩ := frame hp S hij hjk hik
  obtain ⟨m, M⟩ := hM h hh
  have eu : σ • ((1 - ∑ m, c m) • v) = dir c r (π 0) • (x 0 - x 6) + dir c r (π 1) • (x 1 - x 6) + dir c r (π 2) • (x 2 - x 6) := by
    rw [hv', sum_vec hij hjk hik fun l => dir c r l • p l, x0, x1, x2]; module
  have val : ∀ (N : ℝ³) (F : Fin 3 → ℝ), ⟪N, x 0 - x 6⟫ = F (π 0) → ⟪N, x 1 - x 6⟫ = F (π 1) → ⟪N, x 2 - x 6⟫ = F (π 2) → ⟪N, σ • ((1 - ∑ m, c m) • v)⟫ = ∑ l, level c F l * r l := fun N F e0 e1 e2 => by
    rw [eu, comb, e0, e1, e2, ← sum_dir, sum_three hij hjk hik fun l => F l * dir c r l]; ring
  have ht : ∀ a a' : ℝ³, a + C = a' → ⟪σ • a, σ • ((1 - ∑ m, c m) • v)⟫ = (1 - ∑ m, c m) * (⟪a', v⟫ - ⟪C, v⟫) := fun a a' e => by
    rw [scale_inner hσ, real_inner_smul_right, ← e, inner_add_left]; ring
  refine ⟨x, _, _, _, _, t, f, g', m, _, M, ⟨rfl, rfl, rfl⟩, eu, ⟨val _ (n (π 0)) (M.gn 0).1 (M.gn 0).2.1 (M.gn 0).2.2, val _ (n (π 1)) (M.gn 1).1 (M.gn 1).2.1 (M.gn 1).2.2, val _ (n (π 2)) (M.gn 2).1 (M.gn 2).2.1 (M.gn 2).2.2, val m h M.mn.1 M.mn.2.1 M.mn.2.2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ho, back⟩
  · rw [x0]; exact ht _ _ (hP _).symm
  · rw [x1]; exact ht _ _ (hP _).symm
  · rw [x2]; exact ht _ _ (hP _).symm
  · rw [x3]; exact ht _ _ (chart S hs hC hP hij hjk hik)
  · rw [x4]; exact ht _ _ (chart S hs hC hP hij.symm hik hjk)
  · rw [x5]; exact ht _ _ (chart S hs hC hP hik.symm hij hjk.symm)

/-- The values of the normals of the faces next to the edges from `x 0`, `x 1`, `x 2` to each other. -/
theorem tip_faces (M : Model x q n c h t f g' m) {y0 y1 y2 : ℝ} (hu : u = y0 • (x 0 - x 6) + y1 • (x 1 - x 6) + y2 • (x 2 - x 6)) :
    (⟪t 0, u⟫ = -y0 ∧ ⟪t 1, u⟫ = -y1 ∧ ⟪t 2, u⟫ = -y2) ∧ ⟪f 0, u⟫ = y0 + y1 + y2 - y0 / c 0 ∧ ⟪f 1, u⟫ = y0 + y1 + y2 - y1 / c 1 ∧ ⟪f 2, u⟫ = y0 + y1 + y2 - y2 / c 2 := by
  obtain ⟨H, S, -, -, -, -, ⟨f0, f1, f2⟩, -⟩ := M
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5, t6⟩ := H.tip
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hu, comb, H.nt0, t1, t2]; ring
  · rw [hu, comb, H.nt1, t3, t4]; ring
  · rw [hu, comb, H.nt2, t5, t6]; ring
  · rw [hu, comb, H.nf0, a1, f0]; ring
  · rw [hu, comb, H.nf1, a2, f1]; ring
  · rw [hu, comb, H.nf2, a3, f2]; ring

/-! ## The outline `P j`, `P k`, `A j`, `A k` -/

/-- **The heights at the view `z • P j + w • P k - y • P i`**, if the tip and the face `P i`, `A j`, `A k` are hidden and the other faces next to the outline are visible. The diagonal from `P k` to `A k` is the higher one. For `y = 0` this is `edge_rows`. -/
theorem wide_rows (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {y z w : ℝ} (y0 : 0 ≤ y) (z0 : 0 ≤ z) (w0 : 0 ≤ w) (hT : y * (1 - ∑ m, c m) < (z + w - y) * c i) (hi : z * level c (n i) j + w * level c (n i) k ≤ y * level c (n i) i) (hj : y * level c (n j) i ≤ z * level c (n j) j + w * level c (n j) k)
    (hk : y * level c (n k) i ≤ z * level c (n k) j + w * level c (n k) k) (hH : y * level c h i < z * level c h j + w * level c h k) (D : coef q c k i * (coef q c j k - 1) ≤ coef q c j i * (coef q c k j - 1)) (hv : v = (-y) • P i + z • P j + w • P k) :
    (⟪P j, v⟫ ≤ ⟪P k, v⟫ ∧ ⟪coef q c j i • P i + coef q c j k • P k, v⟫ ≤ ⟪P k, v⟫) ∧
    ⟪P j, v⟫ ≤ ⟪coef q c k i • P i + coef q c k j • P j, v⟫ ∧ ⟪coef q c j i • P i + coef q c j k • P k, v⟫ ≤ ⟪coef q c k i • P i + coef q c k j • P j, v⟫ := by
  have s0 := sub_pos.2 hs
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik (-y) z w
  have sr : ∑ l, r l = z + w - y := by rw [sum_three hij hjk hik r, ri, rj, rk]; ring
  have E : ∀ F : Fin 3 → ℝ, ∑ l, F l * dir c r l = z * level c F j + w * level c F k - y * level c F i := fun F => by
    rw [sum_dir, sum_three hij hjk hik fun l => level c F l * r l, ri, rj, rk]; ring
  have di : 0 < dir c r i := by rw [dir, ri, sr]; linarith
  have V : View n c h i j k (dir c r) := by
    refine ⟨di.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sum_dir_one, dir, ri, sr]; linarith [mul_nonneg s0.le y0]
    · rw [sum_dir_one, dir, rj, sr]; linarith [mul_nonneg s0.le z0]
    · rw [sum_dir_one, dir, rk, sr]; linarith [mul_nonneg s0.le w0]
    all_goals rw [E]; linarith
  have hv' : (1 - ∑ m, c m) • v = ∑ l, dir c r l • p l := by rw [← dir_vec hs hC hP, sum_vec hij hjk hik fun l => r l • P l, ri, rj, rk, hv]
  have D' : q k i * (q j k + q j j - 1) ≤ q j i * (q k k + q k j - 1) := by
    have sj := coef_sum S hij.symm hik hjk
    have sk := coef_sum S hik.symm hij hjk.symm
    have e1 : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
    have e2 : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
    have x1 : q j i = coef q c j i + c i * (∑ m, q j m - 1) := by rw [SixVertices.coef]; ring
    have x2 : q k i = coef q c k i + c i * (∑ m, q k m - 1) := by rw [SixVertices.coef]; ring
    have a : 0 ≤ q j i * (∑ m, q k m - 1) - q k i * (∑ m, q j m - 1) := by
      refine nonneg_of_mul_nonneg_right (a := 1 - ∑ m, c m) ((sub_nonneg.2 D).trans_eq ?_) s0
      rw [x1, x2]
      linear_combination coef q c k i * sj - coef q c j i * sk
    rw [e1, e2] at a
    linarith
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (view_row hp S hh hij hjk hik hN V di hv').1 D'
  have k1 := shift (C := C) s0 a1
  have k2 := shift (C := C) s0 a2
  have k3 := shift (C := C) s0 a3
  have k4 := shift (C := C) s0 a4
  rw [chart S hs hC hP hij.symm hik hjk] at k2 k4
  rw [chart S hs hC hP hik.symm hij hjk.symm] at k3 k4
  simp only [← hP] at k1 k2 k3
  exact ⟨⟨k1, k2⟩, k3, k4⟩

/-! ## The outline `P j`, `P k`, `P i`, `A k` -/

/-- **The heights at the view `P k - y • P i`**, if the tip is hidden and the faces `P i`, `A j`, `A k` and `P j`, `A i`, `A k` are visible. The diagonal from `P k` to `A k` is the higher one. -/
theorem pierce_row (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {y w : ℝ} (y0 : 0 ≤ y) (yw : y < w) (hT : y * (1 - ∑ m, c m) < (w - y) * c i) (hi : y * level c (n i) i < w * level c (n i) k) (hj : y * level c (n j) i < w * level c (n j) k) (hv : v = (-y) • P i + w • P k) :
    ⟪P i, v⟫ ≤ ⟪coef q c k i • P i + coef q c k j • P j, v⟫ := by
  have s0 := sub_pos.2 hs
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik (-y) 0 w
  have sr : ∑ l, r l = w - y := by rw [sum_three hij hjk hik r, ri, rj, rk]; ring
  obtain ⟨x, q', n', c', h', t, f, g', m, u, M, ⟨c0, c1, c2⟩, hu, ⟨G0, G1, -, -⟩, ⟨y0', -, -⟩, ⟨-, -, y5⟩, ho, -⟩ := setup (r := r) hp S hh hs hC hP hij hjk hik (v := v) (by rw [hv, ri, rj, rk]; module)
  rw [sum_three hij hjk hik fun l => level c (n i) l * r l, ri, rj, rk] at G0
  rw [sum_three hij hjk hik fun l => level c (n j) l * r l, ri, rj, rk] at G1
  obtain ⟨⟨T0, T1, -⟩, F0, F1, F2⟩ := tip_faces M hu
  have sd : dir c r i + dir c r j + dir c r k = w - y := by rw [← sum_three hij hjk hik (dir c r), sum_dir_one, sr]
  have di : dir c r i = (1 - ∑ m, c m) * -y + (w - y) * c i := by rw [dir, ri, sr]
  have dj : dir c r j = (w - y) * c j := by rw [dir, rj, sr]; ring
  have dk : dir c r k = (1 - ∑ m, c m) * w + (w - y) * c k := by rw [dir, rk, sr]
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  rw [sd, c0] at F0
  rw [sd, c1, dj, mul_div_assoc, div_self cj.ne', mul_one, sub_self] at F1
  rw [sd, c2] at F2
  have F0' : 0 ≤ ⟪f 0, u⟫ := by
    rw [F0, sub_nonneg, div_le_iff₀ ci, di]; linarith [mul_nonneg s0.le y0]
  have F2' : ⟪f 2, u⟫ < 0 := by
    rw [F2, sub_neg, lt_div_iff₀ ck, dk]; linarith [mul_pos s0 (y0.trans_lt yw)]
  have T0' : ⟪t 0, u⟫ < 0 := by rw [T0, di]; linarith
  have T1' : ⟪t 1, u⟫ < 0 := by rw [T1, dj]; linarith [mul_pos (sub_pos.2 yw) cj]
  obtain ⟨H, S', hD, -⟩ := M
  by_contra! K
  obtain ⟨-, -, -, m20, -⟩ := H.sides hD u (x 2 - x 6)
  obtain ⟨m12, m51, m05, -⟩ := H.sides' hD u (x 2 - x 6)
  refine hN (ho (four H.injective (a := 1) (b := 2) (c := 0) (d := 5) (by decide) (by decide) (m12 (F0'.lt_or_eq.imp id fun e => ⟨e.symm, by rw [H.next.1.1]; exact one_pos⟩) (.inl T0')) (m20 (.inr ⟨F1, by rw [H.nf1]; exact one_pos⟩) (.inl T1'))
    (m05 (.inl (by rw [G0]; linarith)) (.inl F2')) (m51 (.inl (by rw [G1]; linarith)) (.inl F2')) ?_ (.inr (.inr (.inr (by rw [y5, y0']; exact mul_lt_mul_of_pos_left (by linarith) s0))))))
  have e1 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) := by module
  have e2 : x 0 - x 1 = (1 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := by module
  have e3 : x 5 - x 1 = q' 2 0 • (x 0 - x 6) + (q' 2 1 - 1) • (x 1 - x 6) + q' 2 2 • (x 2 - x 6) := by rw [show x 5 - x 1 = (x 5 - x 6) - (x 1 - x 6) by abel, H.a2]; module
  rw [e1, e2, e3, det_lin]
  refine mul_nonneg ?_ hD.le
  have := Shape.R_pos S' 2
  rw [Fin.sum_univ_three] at this
  linarith

/-! ## The outline `P j`, `A i`, `A j`, `P k` and the tip -/

/-- The outline is `x 1`, `x 3`, `x 4`, `x 2`, `x 6`. The only possible peaks are `x 3` and `x 4`. -/
theorem model_first (M : Model x q n c h t f g' m) {y0 y1 y2 : ℝ} (hu : u = y0 • (x 0 - x 6) + y1 • (x 1 - x 6) + y2 • (x 2 - x 6)) (sy : y0 + y1 + y2 = 0) (n0 : 0 < y0) (n1 : y1 < 0) (n2 : y2 < 0) (h1 : 0 < ⟪g' 1, u⟫) (h2 : ⟪g' 2, u⟫ < 0) (hm : 0 < ⟪m, u⟫)
    (k1 : ⟪x 1 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (k2 : ⟪x 2 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) (kT : 0 < ⟪x 1 - x 6, u⟫ ∨ 0 < ⟪x 2 - x 6, u⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨⟨T0, T1, T2⟩, F0, F1, -⟩ := tip_faces M hu
  have F0' : ⟪f 0, u⟫ < 0 := by rw [F0, sy, zero_sub, neg_lt_zero]; exact div_pos n0 (M.shape.c_pos 0)
  have F1' : 0 < ⟪f 1, u⟫ := by rw [F1, sy, zero_sub, neg_pos]; exact div_neg_of_neg_of_pos n1 (M.shape.c_pos 1)
  obtain ⟨H, S, hD, hmn, nm, -⟩ := M
  have hu0 : u ≠ 0 := fun h => by rw [h, inner_zero_right] at hm; exact lt_irrefl _ hm
  obtain ⟨-, s13, -, -, -, -, s61, s26⟩ := H.sides hD u 0
  obtain ⟨-, -, -, -, s24, -⟩ := H.sides hD (-u) (-0)
  have c13 := s13 (.inl h1) (.inl F0')
  have c34 := side34 H hD hmn nm u 0 (.inl hm) (.inl h2)
  have c42 : Side x u 0 4 2 := side_rev (s24 (.inl (by rw [inner_neg_right]; linarith)) (.inl (by rw [inner_neg_right]; linarith)))
  have c26 := s26 (.inl (by rw [T1]; linarith)) (.inl (by rw [T0]; linarith))
  have c61 := s61 (.inl (by rw [T2]; linarith)) (.inl (by rw [T0]; linarith))
  have K1 := not_le.2 k1
  have K2 := not_le.2 k2
  have KT : ⟪x 2, u⟫ ≤ ⟪x 6, u⟫ → ⟪x 1, u⟫ ≤ ⟪x 6, u⟫ → False := fun a b => by
    rw [heights, sub_self, inner_zero_left] at a b
    rcases kT with w | w <;> linarith
  rw [← heights] at K1 K2
  have inj : Function.Injective (![1, 3, 4, 2, 6] : Fin 5 → Fin 7) := by decide
  refine rim (v := 0) H.injective hu0 5 (by norm_num) (![1, 3, 4, 2, 6] : Fin 5 → Fin 7) inj ?_ ?_
  · intro i; fin_cases i
    exacts [c13, c34, c42, c26, c61]
  · intro i j e1 e2 e3
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl e1
    | exact absurd rfl e2
    | exact absurd rfl e3
    | exact fun k1 k2 k3 k4 => K1 k2
    | exact fun k1 k2 k3 k4 => K1 k4
    | exact fun k1 k2 k3 k4 => K2 k1
    | exact fun k1 k2 k3 k4 => K2 k3
    | exact fun k1 k2 k3 k4 => KT k1 k2
    | exact fun k1 k2 k3 k4 => KT k3 k4

/-- **The view from `P k` to `P i`.** The tip is not lower than `P j` and `P k`, if `A i` is higher than `P j` and `A j` is higher than `P k`. The first of these can be a tie. -/
theorem first_row (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : level c (n j) k < level c (n j) i) (h2 : level c (n k) i < level c (n k) k) (hH : level c h k < level c h i)
    (k1 : 0 < ⟪coef q c i j • P j + coef q c i k • P k - P j, P i - P k⟫ ∨ ⟪coef q c i j • P j + coef q c i k • P k - P j, P i - P k⟫ = 0 ∧ 0 < ⟪coef q c i j • P j + coef q c i k • P k - P j, P k - P j⟫)
    (k2 : 0 < ⟪coef q c j i • P i + coef q c j k • P k - P k, P i - P k⟫) : ⟪P j, P i - P k⟫ ≤ ⟪C, P i - P k⟫ ∧ ⟪P k, P i - P k⟫ ≤ ⟪C, P i - P k⟫ := by
  have s0 := sub_pos.2 hs
  by_contra! K
  have K' : 0 < ⟪P j - C, P i - P k⟫ ∨ 0 < ⟪P k - C, P i - P k⟫ := by
    rw [inner_sub_left, inner_sub_left, sub_pos, sub_pos]
    exact (lt_or_ge _ _).imp id K
  have near : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < ⟪P j - C, P i - P k + s • (P k - P j)⟫ ∨ 0 < ⟪P k - C, P i - P k + s • (P k - P j)⟫ := by
    rcases K' with w | w
    · exact (pos_near (.inl w)).mono fun _ => .inl
    · exact (pos_near (.inl w)).mono fun _ => .inr
  obtain ⟨s, ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, sp⟩ := ((((((((near_pos (level c (n j) k - level c (n j) j) (sub_pos.2 h1)).and (near_pos (level c (n k) j - level c (n k) k) (sub_pos.2 h2))).and (near_pos (level c h k - level c h j) (sub_pos.2 hH))).and
    (pos_near k1)).and (pos_near (v := P k - P j) (.inl k2))).and near).and (near_pos (-1) one_pos)).and self_mem_nhdsWithin).exists
  have sp : 0 < s := sp
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik 1 (-s) (s - 1)
  have sr : ∑ l, r l = 0 := by rw [sum_three hij hjk hik r, ri, rj, rk]; ring
  obtain ⟨x, q', n', c', h', t, f, g', m, u, M, -, hu, ⟨-, G1, G2, Gm⟩, ⟨-, y1, y2⟩, ⟨y3, y4, -⟩, -, back⟩ := setup (r := r) hp S hh hs hC hP hij hjk hik (v := P i - P k + s • (P k - P j)) (by rw [ri, rj, rk]; module)
  rw [sum_three hij hjk hik fun l => level c (n j) l * r l, ri, rj, rk] at G1
  rw [sum_three hij hjk hik fun l => level c (n k) l * r l, ri, rj, rk] at G2
  rw [sum_three hij hjk hik fun l => level c h l * r l, ri, rj, rk] at Gm
  rw [inner_sub_left] at a4 a5
  rw [inner_sub_left, inner_sub_left (P k)] at a6
  refine hN (back (model_first M hu ?_ ?_ ?_ ?_ (by rw [G1]; linarith) (by rw [G2]; linarith) (by rw [Gm]; linarith) ?_ ?_ ?_))
  · rw [← sum_three hij hjk hik (dir c r), sum_dir_one, sr]
  · rw [dir, sr, ri]; linarith
  · rw [dir, sr, rj]; linarith [mul_pos s0 sp]
  · rw [dir, sr, rk]; linarith [mul_pos s0 (show 0 < 1 - s by linarith)]
  · rw [y1, y3]; exact mul_lt_mul_of_pos_left (by linarith) s0
  · rw [y2, y4]; exact mul_lt_mul_of_pos_left (by linarith) s0
  · rw [y1, y2]; exact a6.imp (mul_pos s0) (mul_pos s0)

/-! ## The theorems -/

/-- **The directions `P k` and `P i`**, if `e i j` and `e j k` are at least `1`, the coefficients `e j i` and `e k j` are less than `1`, and `A i` is not on the inner side of the plane of `P i`, `P k`, `A k`. The first part has the values of the plane of the `A l`. -/
theorem corners (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : 1 ≤ coef q c i j) (e2 : 1 ≤ coef q c j k) (e3 : coef q c j i < 1) (e5 : coef q c k j < 1) (hA : coef q c k j ≤ coef q c i j * (1 - coef q c k i) + coef q c k j * coef q c i k) :
    (0 < level c h k ∧ level c h k < level c h i) ∧ (⟪P k, P k⟫ ≤ ⟪P i, P k⟫ ∧ coef q c k j * ⟪P j, P k⟫ + coef q c k i * ⟪P i, P k⟫ ≤ ⟪P i, P k⟫) ∧
    coef q c j k * ⟪P i, P k⟫ + coef q c j i * ⟪P i, P i⟫ ≤ ⟪P i, P i⟫ ∧ coef q c j k * ⟪P i, P k⟫ + coef q c j i * ⟪P i, P i⟫ ≤ coef q c i k * ⟪P i, P k⟫ + coef q c i j * ⟪P i, P j⟫ := by
  have pb := coef_pos S hij.symm
  have pu := coef_pos S hik
  have pp := coef_pos S hik.symm
  have pq := coef_pos S hjk.symm
  have lt := fun l => level_lt (c := c) hs (hh l).1
  obtain ⟨t0, t2, t3⟩ := tops e1 e2 pb e3 pu pp pq e5 hA (level_row S hij hjk hik (hh i).2) (level_row S hij.symm hik hjk (hh j).2) (level_row S hik.symm hij hjk.symm (hh k).2) (lt i) (lt j) (total_pos S hs hij hjk hik (hh i).2 (hh j).1 (hh k).1.le)
  have K := (edge_rows hp S hh hN hs hC hP hjk hik.symm hij.symm (y := 1) (z := 0) zero_le_one le_rfl (by norm_num) (by linarith [mul_nonneg (sub_nonneg.2 e1) pp.le]) (by linarith) (by linarith) (by linarith) (by linarith) rfl).1
  have L := edge_rows hp S hh hN hs hC hP hjk.symm hij.symm hik.symm (y := 0) (z := 1) le_rfl zero_le_one (by norm_num) (by linarith [mul_nonneg (sub_nonneg.2 e2) (zero_le_one.trans e1)]) (by linarith) (by linarith) (by linarith)
    (by linarith [mul_nonneg pu.le (sub_pos.2 e3).le, mul_nonneg (zero_le_one.trans e2) (sub_nonneg.2 e1)]) rfl
  simp only [zero_smul, one_smul, zero_add, add_zero] at K L
  rw [real_inner_comm (P i) (P k), real_inner_comm (P i) (P j)] at L
  exact ⟨⟨t2, t3⟩, K, L.1.2, L.2.2⟩

/-- **A short chain**, for all orders of the indices, also for lower tips. -/
theorem short (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : 1 ≤ coef q c i j) (e2 : 1 ≤ coef q c j k) (e3 : coef q c j i < 1) (e4 : coef q c k i < 1) (e5 : coef q c k j < 1)
    (e6 : coef q c i k ≤ 1) (e7 : coef q c i k < 1 ∨ 1 < coef q c j k) (hA : coef q c k j ≤ coef q c i j * (1 - coef q c k i) + coef q c k j * coef q c i k) : Every p q := by
  by_contra hN
  obtain ⟨h, hh⟩ := top_exists S
  have hs := sum_lt S hij hjk hik e1
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → ℝ³, ∀ l, P l = p l + C := ⟨_, fun _ => rfl⟩
  have pa : 0 < coef q c i j := zero_lt_one.trans_le e1
  have pb := coef_pos S hij.symm
  have pq := coef_pos S hjk.symm
  obtain ⟨-, ⟨r1, r2⟩, r3, r4⟩ := corners hp S hh hN hs hC hP hij hjk hik e1 e2 e3 e5 hA
  obtain ⟨zi, -, i2, -⟩ := side_levels S hs hij hjk hik
  obtain ⟨zk, -, k2, k3⟩ := side_levels S hs hik.symm hij hjk.symm
  have Lij : 0 < level c (n i) j := pos_of_mul_pos_right (a := coef q c k j) (by rw [i2]; exact mul_pos (sub_pos.2 e4) zi) pq.le
  have Lk : 0 < level c (n k) j ∨ level c (n k) j = 0 ∧ 0 < -level c (n k) i := by
    rcases e6.lt_or_eq with w | w
    · exact .inl (pos_of_mul_pos_right (a := coef q c i j) (by rw [k3]; exact mul_pos (sub_pos.2 w) zk) pa.le)
    · refine .inr ⟨?_, neg_pos.2 (neg_of_mul_neg_right (a := coef q c j i) ?_ pb.le)⟩
      · rw [w, sub_self, zero_mul] at k3; exact (mul_eq_zero.1 k3).resolve_left pa.ne'
      · rw [k2]; exact mul_neg_of_neg_of_pos (sub_neg.2 (e7.resolve_left w.not_lt)) zk
  have K : ⟪P i, P j⟫ ≤ ⟪coef q c j i • P i + coef q c j k • P k, P j⟫ := by
    refine limit (w := -P i) ?_
    have Lk' : ∀ᶠ s : ℝ in 𝓝[>] 0, -level c (n k) j + s * level c (n k) i < 0 := near_neg (Lk.imp (fun a => by linarith) fun a => ⟨by linarith [a.1], by linarith [a.2]⟩)
    filter_upwards [self_mem_nhdsWithin, near_pos (-level c (n i) i) Lij, Lk', near_pos (-1) one_pos, near_pos (-c i - (1 - ∑ m, c m)) (S.c_pos i)] with s s0 a1 a2 a3 a4
    exact pierce_row hp S hh hN hs hC hP hik hjk.symm hij (y := s) (w := 1) (le_of_lt s0) (by linarith) (by linarith) (by linarith) (by linarith) (by module)
  rw [inner_two, real_inner_comm (P j) (P k)] at K
  exact numbers_short pa pb e3 (zero_lt_one.trans_le e2) pq (closed S hs hij hjk hik) ((real_inner_self_pos.2 (ne_zero hp S.c_pos hs hC hP k)).trans_le r1) r2 r3 r4 K

/-- **A chain of large coefficients**, for all orders of the indices. `A i` is not on the inner side of the plane of `P i`, `P k`, `A k`, and not farther on the outer side than `A j`. -/
theorem chain (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : 1 ≤ coef q c i j) (e2 : 1 ≤ coef q c j k) (e3 : coef q c j i < 1) (e4 : coef q c k i < 1) (e5 : coef q c k j < 1)
    (hA : coef q c k j ≤ coef q c i j * (1 - coef q c k i) + coef q c k j * coef q c i k) (hB : coef q c i j * (1 - coef q c k i) + coef q c k j * coef q c i k ≤ coef q c k j * (coef q c j i + coef q c j k)) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hN
  have hE : ¬ Every p q := fun h => hN h.self
  obtain ⟨h, hh⟩ := top_exists S
  have hs := sum_lt S hij hjk hik e1
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → ℝ³, ∀ l, P l = p l + C := ⟨_, fun _ => rfl⟩
  have s0 := sub_pos.2 hs
  have ss := sum_three hij hjk hik c
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have pa : 0 < coef q c i j := zero_lt_one.trans_le e1
  have pv : 0 < coef q c j k := zero_lt_one.trans_le e2
  have pb := coef_pos S hij.symm
  have pu := coef_pos S hik
  have pp := coef_pos S hik.symm
  have pq := coef_pos S hjk.symm
  have cl := closed S hs hij hjk hik
  obtain ⟨⟨Hk, Hki⟩, ⟨r1, r2⟩, r3, r4⟩ := corners hp S hh hE hs hC hP hij hjk hik e1 e2 e3 e5 hA
  have Hij := level_row S hij hjk hik (hh i).2
  have Hji := level_row S hij.symm hik hjk (hh j).2
  have sw : ∀ a b : Fin 3, ⟪P a, P b⟫ = ⟪P b, P a⟫ := fun a b => real_inner_comm _ _
  have E1p : 0 < ⟪P i, P k⟫ := (real_inner_self_pos.2 (ne_zero hp S.c_pos hs hC hP k)).trans_le r1
  have D0E : ⟪P i, P k⟫ < ⟪P i, P i⟫ := by
    have D0 := real_inner_self_pos.2 (ne_zero hp S.c_pos hs hC hP i)
    linarith [mul_nonneg (sub_nonneg.2 e2) E1p.le, mul_pos pb D0]
  have pq1 : 1 < coef q c k i + coef q c k j := by
    have a := mul_pos (mul_pos pu pq) (sub_pos.2 e3)
    have a' : 0 < coef q c k j - coef q c i j * (1 - coef q c k i) := pos_of_mul_pos_right (a := coef q c j k) (by linarith) pv.le
    linarith [mul_nonneg (sub_nonneg.2 e1) (sub_pos.2 e4).le]
  -- the three side faces
  obtain ⟨zi, i1, i2, i3⟩ := side_levels S hs hij hjk hik
  obtain ⟨zj, j1, j2, j3⟩ := side_levels S hs hij.symm hik hjk
  obtain ⟨zk, k1, k2, k3⟩ := side_levels S hs hik.symm hij hjk.symm
  have Lji : 0 < level c (n j) i := pos_of_mul_pos_right (a := coef q c k i) (by rw [j2]; exact mul_pos (sub_pos.2 e5) zj) pp.le
  have Lji' : level c (n j) i < total c (n j) := level_lt hs (S.face j i hij.symm).1
  have Ljk : level c (n j) k ≤ 0 := nonpos_of_mul_nonpos_right (a := coef q c i k) (by rw [j3]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) zj.le) pu
  have Lki : level c (n k) i ≤ 0 := nonpos_of_mul_nonpos_right (a := coef q c j i) (by rw [k2]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) zk.le) pb
  -- the first view
  have first : ⟪P j, P k⟫ < ⟪P i, P j⟫ → ⟪P i, P j⟫ - ⟪P j, P k⟫ ≤ ⟪C, P i - P k⟫ ∧ ⟪P i, P k⟫ - ⟪P k, P k⟫ ≤ ⟪C, P i - P k⟫ := fun l => by
    have F := first_row hp S hh hN hs hC hP hij hjk hik (by linarith) (by rw [k1]; linarith) Hki ?_ ?_
    · simp only [inner_sub_right] at F ⊢
      rwa [sw j i, sw k i] at F
    · simp only [inner_sub_left, inner_sub_right, inner_two]
      rw [sw j i, sw k i, sw k j]
      have a1 := mul_nonneg (sub_nonneg.2 e1) (sub_pos.2 l).le
      have a2 := mul_nonneg pu.le (sub_nonneg.2 r1)
      rcases (add_nonneg a1 a2).lt_or_eq with w | w
      · exact .inl (by linarith)
      · refine .inr ⟨by linarith, ?_⟩
        have z1 : coef q c i j = 1 := by linarith [(mul_eq_zero.1 (show (coef q c i j - 1) * (⟪P i, P j⟫ - ⟪P j, P k⟫) = 0 by linarith)).resolve_right (sub_pos.2 l).ne']
        have z2 : ⟪P i, P k⟫ - ⟪P k, P k⟫ = 0 := (mul_eq_zero.1 (show coef q c i k * (⟪P i, P k⟫ - ⟪P k, P k⟫) = 0 by linarith)).resolve_left pu.ne'
        have z3 : ⟪P j, P k⟫ < ⟪P k, P k⟫ := by
          refine sub_pos.1 (pos_of_mul_pos_right (a := coef q c k j) ?_ pq.le)
          linarith [mul_pos (show 0 < coef q c k i + coef q c k j - 1 by linarith) E1p, congrArg (coef q c k j * ·) z2]
        rw [z1]; linarith [mul_pos pu (sub_pos.2 z3)]
    · simp only [inner_sub_left, inner_sub_right, inner_two]
      rw [sw k i]
      linarith [mul_pos pb (sub_pos.2 D0E), mul_nonneg (sub_nonneg.2 e2) (sub_nonneg.2 r1)]
  have eC : ⟪C, P i - P k⟫ = c i * (⟪P i, P i⟫ - ⟪P i, P k⟫) + c j * (⟪P i, P j⟫ - ⟪P j, P k⟫) + c k * (⟪P i, P k⟫ - ⟪P k, P k⟫) := by
    nth_rewrite 1 [tip_vec hs hC hP hij hjk hik]
    rw [inner_add_left, inner_two, real_inner_smul_left, inner_sub_right, inner_sub_right, inner_sub_right, sw j i, sw k i]
  -- it hides the tip in the second view
  have gate : ∀ a : ℝ, 0 < a → ⟪P j, P k⟫ < ⟪P i, P j⟫ → coef q c j i * (⟪P i, P i⟫ - ⟪P i, P k⟫) < a * (⟪P i, P j⟫ - ⟪P j, P k⟫) → coef q c j i * (1 - ∑ m, c m) < (a - coef q c j i) * c i := fun a a0 l G => by
    by_contra! w
    rw [ss] at w s0
    obtain ⟨t1, t2⟩ := first l
    rw [eC] at t1 t2
    exact numbers_tip a0 cj ck (by linarith) G (sub_pos.2 D0E) (by linarith) t1 t2
  have DR : coef q c j i * (coef q c k j - 1) ≤ coef q c k i * (coef q c j k - 1) := by linarith [mul_nonneg pb.le (sub_pos.2 e5).le, mul_nonneg pp.le (sub_nonneg.2 e2)]
  have e6 : coef q c j i * level c (n j) i < coef q c i j * total c (n j) - (coef q c i j - 1) * total c (n j) := by
    linarith [mul_lt_mul_of_pos_left Lji' pb, mul_pos (sub_pos.2 e3) zj]
  rcases lt_or_ge (coef q c i k) (coef q c j k) with uv | uv
  · have G := numbers_gate pa pb e2 pq cl uv.le E1p r2 r4
    have l : ⟪P j, P k⟫ < ⟪P i, P j⟫ := sub_pos.1 (pos_of_mul_pos_right ((mul_pos pb (sub_pos.2 D0E)).trans G) pa.le)
    have T := gate _ pa l G
    have low := numbers_low pa e3 pv pq cl E1p r2 r4
    have Nk : coef q c j i * level c (n k) i < coef q c i j * level c (n k) j := by rw [k2, k3]; exact mul_lt_mul_of_pos_right (by linarith) zk
    refine not_lt.2 ?_ low
    rcases le_or_gt (coef q c i j * (1 - coef q c k i)) (coef q c j i * coef q c k j) with w | w
    · have Ni : coef q c i j * level c (n i) j ≤ coef q c j i * level c (n i) i := by
        refine le_of_mul_le_mul_left (a := coef q c k j) ?_ pq
        rw [i1]; linarith [mul_nonneg (sub_nonneg.2 w) zi.le, congrArg (coef q c i j * ·) i2]
      have HX : coef q c j i * level c h i < coef q c i j * level c h j := by linarith [mul_pos (sub_pos.2 uv) Hk]
      obtain ⟨⟨-, x1⟩, -, x2⟩ := wide_rows hp S hh hE hs hC hP hik hjk.symm hij (y := coef q c j i) (z := 0) (w := coef q c i j) pb.le le_rfl pa.le (by linarith) (by linarith) (by linarith) (by rw [j1]; linarith [mul_nonneg (sub_nonneg.2 e1) zj.le]) (by linarith) DR rfl
      simp only [inner_two, inner_add_right, real_inner_smul_right] at x1 x2
      rw [sw j i, sw k i, sw k j] at x2
      rw [sw j i] at x1
      refine (numbers_row (h1 := coef q c i j * ⟪P j, P j⟫ - coef q c j i * ⟪P i, P j⟫) (h2 := coef q c i j * ⟪P j, P k⟫ - coef q c j i * ⟪P i, P k⟫) pq e5 pq1 ?_ (by linarith) (by linarith))
      linarith [mul_pos (sub_pos.2 uv) E1p]
    · have Ni : coef q c j i * level c (n i) i < coef q c i j * level c (n i) j := by
        refine lt_of_mul_lt_mul_left (a := coef q c k j) ?_ pq.le
        rw [i1]; linarith [mul_pos (sub_pos.2 w) zi, congrArg (coef q c i j * ·) i2]
      have K := pierce_row hp S hh hE hs hC hP hik hjk.symm hij (y := coef q c j i) (w := coef q c i j) pb.le (by linarith) T Ni Nk rfl
      simp only [inner_two, inner_add_right, real_inner_smul_right] at K
      rw [sw k i, sw k j] at K
      linarith
  · obtain ⟨l, G⟩ := numbers_gate' pa pb pq pv cl uv hB E1p D0E r2 r4
    have m0 := sub_nonneg.2 uv
    have T := gate _ (by linarith) l G
    obtain ⟨X, hX⟩ : ∃ X, X = (-coef q c j i) • P i + (coef q c i k - coef q c j k) • P k + coef q c i j • P j := ⟨_, rfl⟩
    have Ni : (coef q c i k - coef q c j k) * level c (n i) k + coef q c i j * level c (n i) j < coef q c j i * level c (n i) i := by
      refine lt_of_mul_lt_mul_left (a := coef q c j k * coef q c k j) ?_ (mul_pos pv pq).le
      rw [i1]; linarith [mul_pos (sub_pos.2 cl) zi, congrArg (coef q c i j * coef q c j k * ·) i2, congrArg (coef q c k j * (coef q c i k - coef q c j k) * ·) i3]
    have Nj : coef q c j i * level c (n j) i < (coef q c i k - coef q c j k) * level c (n j) k + coef q c i j * level c (n j) j := by
      rw [j1]; linarith [mul_nonneg pv.le (neg_nonneg.2 Ljk)]
    have rows : ∀ᶠ s : ℝ in 𝓝[>] 0, ⟪coef q c k i • P i + coef q c k j • P j, X + s • P k⟫ ≤ ⟪P j, X + s • P k⟫ ∧ ⟪coef q c k i • P i + coef q c k j • P j, X + s • P k⟫ ≤ ⟪coef q c j i • P i + coef q c j k • P k, X + s • P k⟫ := by
      filter_upwards [self_mem_nhdsWithin, near_pos (-level c (n i) k) (sub_pos.2 Ni), near_pos (level c (n j) k) (sub_pos.2 Nj), near_pos (c i) (sub_pos.2 T)] with s sp a1 a2 a3
      have sp : 0 < s := sp
      obtain ⟨⟨-, x1⟩, -, x2⟩ := wide_rows hp S hh hE hs hC hP hik hjk.symm hij (y := coef q c j i) (z := coef q c i k - coef q c j k + s) (w := coef q c i j) (v := X + s • P k) pb.le (by linarith) pa.le (by linarith) (by linarith)
        (by rw [k1]; linarith [mul_pos sp zk]) (by linarith) (by linarith [mul_pos sp Hk]) DR (by rw [hX]; module)
      exact ⟨x1, x2⟩
    have x1 := limit (rows.mono fun _ => And.left)
    have x2 := limit (rows.mono fun _ => And.right)
    rw [inner_two] at x1 x2
    rw [inner_two] at x2
    have hi : ⟪P i, X⟫ = coef q c i j * ⟪P i, P j⟫ - coef q c j i * ⟪P i, P i⟫ + (coef q c i k - coef q c j k) * ⟪P i, P k⟫ := by
      rw [hX]; simp only [inner_add_right, real_inner_smul_right]; ring
    have hk : ⟪P k, X⟫ = coef q c i j * ⟪P j, P k⟫ - coef q c j i * ⟪P i, P k⟫ + (coef q c i k - coef q c j k) * ⟪P k, P k⟫ := by
      rw [hX]; simp only [inner_add_right, real_inner_smul_right]; rw [sw k i, sw k j]; ring
    obtain ⟨z0, z1, z2⟩ := numbers_zero pa e3 pv pq e5 pq1 uv hB E1p r1 r2 hk (by rw [hi]; linarith) x1 x2
    have XX : ⟪X, X⟫ = 0 := by
      nth_rewrite 1 [hX]
      rw [inner_add_left, inner_two, real_inner_smul_left, z0, z1, z2]; ring
    obtain ⟨r, ri, rk, rj⟩ := exists_three hik hjk.symm hij (-coef q c j i) (coef q c i k - coef q c j k) (coef q c i j)
    have e := dir_vec hs hC hP r
    rw [sum_vec hik hjk.symm hij fun l => r l • P l, ri, rk, rj, ← hX, inner_self_eq_zero.1 XX, smul_zero] at e
    have z := Fintype.linearIndependent_iff.1 hp _ e.symm j
    rw [dir, sum_three hik hjk.symm hij r, ri, rk, rj] at z
    linarith [mul_pos s0 pa, mul_pos (show 0 < -coef q c j i + (coef q c i k - coef q c j k) + coef q c i j by linarith) cj]

/-- The other two conditions on the six vertices follow from the first one. -/
theorem closed_all (h0 : ∀ l, 0 < b l ∧ 0 < g l) (hcl : b 0 * b 1 * (1 - b 2) + g 0 * g 2 * (1 - g 1) < b 1 * g 2) (b0 : 1 ≤ b 0) (b1 : 1 ≤ b 1) (g1 : g 1 < 1) (b2 : b 2 < 1) (g2 : g 2 < 1) (l : Fin 3) :
    b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2) := by
  have B := fun l => (h0 l).1
  have G := fun l => (h0 l).2
  have a : 0 < g 2 - b 0 * (1 - b 2) := pos_of_mul_pos_right (a := b 1) (by linarith [mul_pos (mul_pos (G 0) (G 2)) (sub_pos.2 g1)]) (B 1).le
  have a' : 0 < b 2 + g 2 - 1 := by linarith [mul_nonneg (sub_nonneg.2 b0) (sub_pos.2 b2).le]
  fin_cases l
  · exact hcl
  · change b 1 * b 2 * (1 - b 0) + g 1 * g 0 * (1 - g 2) < b 2 * g 0
    have k : 0 < b 2 - g 1 * (1 - g 2) := by linarith [mul_pos (G 1) a', mul_pos (sub_pos.2 g1) (B 2)]
    linarith [mul_nonneg (mul_pos (B 1) (B 2)).le (sub_nonneg.2 b0), mul_pos (G 0) k]
  · change b 2 * b 0 * (1 - b 1) + g 2 * g 1 * (1 - g 0) < b 0 * g 1
    have k : 0 < b 0 - g 2 := by linarith
    linarith [mul_nonneg (mul_pos (B 2) (B 0)).le (sub_nonneg.2 b1), mul_pos (G 1) k, mul_pos (mul_pos (G 2) (G 1)) (G 0)]

theorem _root_.MinimalityExtra.sixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert : SixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert := by
  intro P b g c hP h0 hcl hc hs b0 b1 g1 b2 g2 hA hB
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := rows_six (b := b) (g := g)
  have e := fun l m => coef_tipRows (b := b) (g := g) (c := c) hs.ne l m
  refine of_tip hs.ne (chain (i := 0) (j := 1) (k := 2) (independent hP hs.ne) (shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) (closed_all h0 hcl b0 b1 g1 b2 g2) hc hs)) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals simp only [e, r01, r02, r12, r10, r20, r21]; assumption

theorem _root_.MinimalityExtra.sixVerticesWithAShortChainOfLargeCoefficientsAreLocallyRupert : SixVerticesWithAShortChainOfLargeCoefficientsAreLocallyRupert := by
  intro P b g V hP h0 hcl b0 b1 g1 b2 g2 g0 t hA A h1 h2 h3
  obtain ⟨c, c0, cs, h⟩ := one_tip (fun l => Set.mem_union_left _ (Set.mem_range_self l)) h3
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := rows_six (b := b) (g := g)
  have e := fun l m => coef_tipRows (b := b) (g := g) (c := c) cs.ne l m
  refine of_every cs.ne (short (i := 0) (j := 1) (k := 2) (independent hP cs.ne) (shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) (closed_all h0 hcl b0 b1 g1 b2 g2) c0 cs)) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) h1 h2 h
  all_goals simp only [e, r01, r02, r12, r10, r20, r21]; assumption

/-! ## Examples -/

/-- An example for `sixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert` with three large coefficients. The largest one is `9 / 4`, the coefficient of `A 0` at `P 2`. -/
theorem three_large (hP : LinearIndependent ℝ P) : IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 2, 3 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![9 / 4, 3 / 4, 3 / 4] : Fin 3 → ℝ) l • P (l + 2)) ∪ {∑ l, (1 / 4 : ℝ) • P l}) := by
  refine sixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert P _ _ (fun _ => 1 / 4) hP (fun l => by fin_cases l <;> norm_num) ?_ (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [Matrix.cons_val]

/-- An example where the three large coefficients are `1`. -/
theorem three_ones (hP : LinearIndependent ℝ P) : IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 1, 3 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![1, 1 / 2, 3 / 4] : Fin 3 → ℝ) l • P (l + 2)) ∪ {∑ l, (1 / 4 : ℝ) • P l}) := by
  refine sixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert P _ _ (fun _ => 1 / 4) hP (fun l => by fin_cases l <;> norm_num) ?_ (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [Matrix.cons_val]

/-- An example where `A 0` and `A 1` have the same distance from the plane of `P 0`, `P 2`, `A 2`. -/
theorem same_distance (hP : LinearIndependent ℝ P) : IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 2, 3 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![29 / 12, 3 / 4, 3 / 4] : Fin 3 → ℝ) l • P (l + 2)) ∪ {∑ l, (1 / 4 : ℝ) • P l}) := by
  refine sixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert P _ _ (fun _ => 1 / 4) hP (fun l => by fin_cases l <;> norm_num) ?_ (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [Matrix.cons_val]

/-- An example for `sixVerticesWithAShortChainOfLargeCoefficientsAreLocallyRupert` with two tips. -/
theorem short_all (hP : LinearIndependent ℝ P) :
    IsLocallyRupert ({P 0, P 1, P 2, P 1 + (3 / 4 : ℝ) • P 2, P 2 + (1 / 2 : ℝ) • P 0, (3 / 4 : ℝ) • P 0 + (3 / 4 : ℝ) • P 1} ∪ {∑ l, (1 / 4 : ℝ) • P l, ∑ l, (![1 / 2, 1 / 4, 1 / 5] : Fin 3 → ℝ) l • P l} : Finset ℝ³) := by
  refine sixVerticesWithAShortChainOfLargeCoefficientsAreLocallyRupert P ![1, 1, 3 / 4] ![3 / 4, 1 / 2, 3 / 4] _ hP (fun l => by fin_cases l <;> norm_num) (by norm_num [Matrix.cons_val]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Matrix.cons_val]) (by norm_num [Matrix.cons_val]) (by norm_num) (.inl (by norm_num))
    (by norm_num [Matrix.cons_val]) (fun l => ?_) (fun l => ?_) fun v hv => ?_
  · fin_cases l <;> simp
  · fin_cases l <;> simp
  · simp only [mem_union, mem_insert, mem_singleton] at hv
    rcases hv with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl
    · exact .inl (subset_convexHull ℝ _ (.inl ⟨0, rfl⟩))
    · exact .inl (subset_convexHull ℝ _ (.inl ⟨1, rfl⟩))
    · exact .inl (subset_convexHull ℝ _ (.inl ⟨2, rfl⟩))
    · exact .inl (subset_convexHull ℝ _ (.inr ⟨0, by simp⟩))
    · exact .inl (subset_convexHull ℝ _ (.inr ⟨1, by simp⟩))
    · exact .inl (subset_convexHull ℝ _ (.inr ⟨2, by simp⟩))
    · exact .inr ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num [Fin.sum_univ_three], rfl⟩
    · exact .inr ⟨_, fun l => by fin_cases l <;> norm_num, by norm_num [Fin.sum_univ_three], rfl⟩

end MinimalityExtra.LargeChain
