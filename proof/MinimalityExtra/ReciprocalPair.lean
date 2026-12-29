module

public import MinimalityExtra.ThreeLargeEntries

/-!
# Six vertices, and a reciprocal pair of large coefficients

Proof of `SixVerticesWithAReciprocalLargePairAreLocallyRupert`. The common point of three planes is the origin, as in `SixVertices.lean`. `e i j` is `coef q c i j`, the coefficient of `A i` at `P j`. Both `e i j` and `e j i` are larger than `1`.

- `one_gate`: along one of the edges from `P i` to `A j` and from `P j` to `A i` the shadow is a quadrilateral.
- `model_last`, `last`: the view along the edge from `P k` to `A i`. The outline is `P i`, `P j`, `A i`, `A j`, and the tip can be one more corner. The view is unimodal.
- `numbers_last`, `numbers_edge`: inequalities for the heights, without geometry.
- `first`, `pair`: the theorem for all orders of the indices.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ReciprocalPair

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices MinimalityExtra.EdgeShadowRules MinimalityExtra.ThreeLargeEntries

variable {x : Fin 7 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {t f g' : Fin 3 → ℝ³} {p P : Fin 3 → ℝ³} {u v m C : ℝ³} {b g c h r : Fin 3 → ℝ} {i j k : Fin 3} {y z : ℝ}

/-! ## The numbers -/

/-- `(a, u)`, `(b, v)`, `(p, q)` are the rows of `A i`, `A j`, `A k`. One of the two inequalities that `EdgeShadowRules.gate` needs is true. -/
theorem one_gate {a b u v p q : ℝ} (ha : 1 < a) (hb : 1 < b) (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q) (hpq : 1 < p + q) :
    0 < (q - 1) * (b - 1) * u + (a - 1) * v * p ∨ 0 < (p - 1) * (a - 1) * v + (b - 1) * u * q := by
  by_contra! H
  have X := mul_pos (sub_pos.2 hb) hu
  have Y := mul_pos (sub_pos.2 ha) hv
  have p1 : 0 ≤ 1 - p := by
    by_contra! a
    linarith [mul_pos X hq, mul_pos (neg_pos.2 a) Y]
  linarith [mul_nonneg p1 (neg_nonneg.2 H.1), mul_nonneg hp.le (neg_nonneg.2 H.2), mul_pos (sub_pos.2 hpq) X]

/-- `P j` is higher than `P k` in the direction from `P k` to `A i`. -/
theorem numbers_last {a u D1 D2 E0 : ℝ} (ha : 1 < a) (h1 : E0 ≤ D1) (hd : 0 < D1 + D2 - 2 * E0) (hu : 0 < u) (hu' : u < 1) : a * E0 + (u - 1) * D2 < a * D1 + (u - 1) * E0 := by
  rcases le_or_gt E0 D2 with k | k
  · rcases h1.lt_or_eq with k1 | k1
    · linarith [mul_pos (show 0 < a by linarith) (sub_pos.2 k1), mul_nonneg (sub_pos.2 hu').le (sub_nonneg.2 k)]
    · rw [← k1]; linarith [mul_pos (sub_pos.2 hu') (show 0 < D2 - E0 by linarith)]
  · linarith [mul_nonneg (sub_pos.2 ha).le (sub_nonneg.2 h1), mul_pos hu (sub_pos.2 k)]

/-- The contradiction at a view between `P j` and `P i`. -/
theorem numbers_edge {b v D0 D1 E0 E1 E2 y z : ℝ} (hb : 1 < b) (hv : 0 < v) (D0p : 0 < D0) (D1p : 0 < D1) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (yz : 0 < y + z) (h1 : D1 ≤ E2) (hE : 0 ≤ y * E0 + z * E1) (k : b * (y * E2 + z * D0) + v * (y * E0 + z * E1) ≤ y * E2 + z * D0) : False := by
  have w : 0 < y * E2 + z * D0 := by
    rcases y0.lt_or_eq with a | a
    · linarith [mul_pos a (D1p.trans_le h1), mul_nonneg z0 D0p.le]
    · rw [← a] at yz ⊢; linarith [mul_pos (show 0 < z by linarith) D0p]
  linarith [mul_pos (sub_pos.2 hb) w, mul_nonneg hv.le hE]

/-! ## The view along the edge from `P k` to `A i` -/

/-- The outline is `x 0`, `x 1`, `x 3`, `x 4`, and `x 6` can be a corner between `x 0` and `x 1`. -/
theorem model_last (M : Model x q n c h t f g' m) (hu : u = r 0 • (x 0 - x 6) + r 1 • (x 1 - x 6) + r 2 • (x 2 - x 6)) (r0 : 0 < r 0) (r1 : 0 < r 1) (e0 : r 0 = c 0 * (r 0 + r 1 + r 2)) (e1 : c 1 * (r 0 + r 1 + r 2) < r 1) (e2 : r 2 < c 2 * (r 0 + r 1 + r 2))
    (h0 : 0 < ⟪g' 0, u⟫) (h1 : 0 < ⟪g' 1, u⟫) (h2 : ⟪g' 2, u⟫ = 0) (hm : 0 < ⟪m, u⟫) (k1 : ⟪x 1 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (k0 : ⟪x 4 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫ → ⟪x 0 - x 6, u⟫ < ⟪x 1 - x 6, u⟫ ∧ ⟪x 0 - x 6, u⟫ < 0)
    (kT : ⟪x 0 - x 6, u⟫ ≤ 0 → 0 < ⟪x 1 - x 6, u⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨H, S, hD, hmn, nm, gn, ⟨f0, f1, f2⟩, -⟩ := M
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5, t6⟩ := H.tip
  have hu0 : u ≠ 0 := fun h => by rw [h, inner_zero_right] at hm; exact lt_irrefl _ hm
  have F0 : ⟪f 0, u⟫ = 0 := by
    rw [hu, comb, H.nf0, a1, f0]
    have := (div_eq_iff (S.c_pos 0).ne').2 (e0.trans (mul_comm _ _))
    linarith [show r 0 * (1 / c 0) = r 0 / c 0 by ring]
  have F1 : ⟪f 1, u⟫ < 0 := by
    rw [hu, comb, H.nf1, a2, f1]
    have := (lt_div_iff₀' (S.c_pos 1)).2 e1
    linarith [show r 1 * (1 / c 1) = r 1 / c 1 by ring]
  have F2 : 0 < ⟪f 2, u⟫ := by
    rw [hu, comb, H.nf2, a3, f2]
    have := (div_lt_iff₀' (S.c_pos 2)).2 e2
    linarith [show r 2 * (1 / c 2) = r 2 / c 2 by ring]
  have T0 : ⟪t 0, u⟫ < 0 := by rw [hu, comb, H.nt0, t1, t2]; linarith
  have T1 : ⟪t 1, u⟫ < 0 := by rw [hu, comb, H.nt1, t3, t4]; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = -(x 3 - x 6) := ⟨_, rfl⟩
  have W0 : ⟪f 0, w⟫ < 0 := by rw [hw, inner_neg_right, same H.f0 (i := 1) (j := 3) (by decide) (by decide), H.nf0]; norm_num
  have W2 : ⟪g' 2, w⟫ < 0 := by rw [hw, inner_neg_right, same H.g2 (i := 2) (j := 3) (by decide) (by decide), H.ng2]; norm_num
  have WT : 0 < ⟪t 2, w⟫ := by
    rw [hw, inner_neg_right, H.a0, comb, H.nt2, t5, t6]
    linarith [H.pos.1.2.2]
  obtain ⟨s01, s13, -, -, -, s40, s61, -⟩ := H.sides hD u w
  obtain ⟨-, -, -, s60⟩ := H.sides' hD (-u) (-w)
  have c13 := s13 (.inl h1) (.inr ⟨F0, W0⟩)
  have c34 := side34 H hD hmn nm u w (.inl hm) (.inr ⟨h2, W2⟩)
  have c40 := s40 (.inl h0) (.inl F1)
  have K1 := not_le.2 k1
  rcases lt_or_ge ⟪t 2, u⟫ 0 with T | T
  · refine rim4_of (v := w) H.injective hu0 0 1 3 4 (by decide) (.image x _) (s01 (.inl F2) (.inl T)) c13 c34 c40 (fun a b _ _ => ?_) fun _ b _ _ => K1 b
    exact not_lt.2 a (k0 b).1
  · have T' : 0 < ⟪t 2, u⟫ ∨ ⟪t 2, u⟫ = 0 ∧ 0 < ⟪t 2, w⟫ := T.lt_or_eq.imp id fun a => ⟨a.symm, WT⟩
    have c06 : Side x u w 0 6 := side_rev (s60 (.inl (by rw [inner_neg_right]; linarith)) (by simpa only [inner_neg_right, neg_neg_iff_pos, neg_eq_zero] using T'))
    have z6 : ⟪x 6 - x 6, u⟫ = 0 := by rw [sub_self, inner_zero_left]
    have K0 : ⟪x 6, u⟫ ≤ ⟪x 0, u⟫ → ⟪x 4, u⟫ ≤ ⟪x 0, u⟫ → False := fun a b => by
      rw [heights, z6] at a; rw [heights] at b
      exact not_lt.2 a (k0 b).2
    have KT : ⟪x 0, u⟫ ≤ ⟪x 6, u⟫ → ⟪x 1, u⟫ ≤ ⟪x 6, u⟫ → False := fun a b => by
      rw [heights, z6] at a b
      exact not_lt.2 b (kT a)
    rw [← heights] at K1
    have inj : Function.Injective (![0, 6, 1, 3, 4] : Fin 5 → Fin 7) := by decide
    refine rim (v := w) H.injective hu0 5 (by norm_num) (![0, 6, 1, 3, 4] : Fin 5 → Fin 7) inj ?_ ?_
    · intro i; fin_cases i
      exacts [c06, s61 T' (.inl T0), c13, c34, c40]
    · intro i j e1 e2 e3
      fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl e1
      | exact absurd rfl e2
      | exact absurd rfl e3
      | exact fun k1 k2 k3 k4 => K1 k2
      | exact fun k1 k2 k3 k4 => K1 k4
      | exact fun k1 k2 k3 k4 => K0 k2 k1
      | exact fun k1 k2 k3 k4 => K0 k4 k3
      | exact fun k1 k2 k3 k4 => KT k1 k2
      | exact fun k1 k2 k3 k4 => KT k3 k4

/-- **Unimodal along the edge from `P k` to `A i`.** The number `z` is negative. -/
theorem last (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : 1 < coef q c i j) (e2 : 1 < coef q c j i) (e3 : coef q c i k < 1) (e4 : coef q c k i < 1) (hv : v = coef q c i j • P j + (coef q c i k - 1) • P k)
    (h0 : 0 ≤ ⟪P i, v⟫) (h2 : 0 ≤ ⟪P k, v⟫) (h1 : ⟪P k, v⟫ < ⟪P j, v⟫) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  have s0 := sub_pos.2 hs
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik 0 (coef q c i j) (coef q c i k - 1)
  have sr : ∑ l, r l = coef q c i j + coef q c i k - 1 := by rw [sum_three hij hjk hik r, ri, rj, rk]; ring
  have sr0 : 0 < ∑ l, r l := by rw [sr]; linarith [coef_pos S hik]
  have E : ∀ F : Fin 3 → ℝ, ∑ l, F l * dir c r l = coef q c i j * level c F j + (coef q c i k - 1) * level c F k := fun F => by
    rw [sum_dir, sum_three hij hjk hik fun l => level c F l * r l, ri, rj, rk]; ring
  have hv' : (1 - ∑ m, c m) • v = ∑ l, dir c r l • p l := by
    rw [← dir_vec hs hC hP, sum_vec hij hjk hik fun l => r l • P l, ri, rj, rk, hv, zero_smul, zero_add]
  have pij := coef_pos S hij
  have pik := coef_pos S hik
  have pjk := coef_pos S hjk
  have pkj := coef_pos S hjk.symm
  obtain ⟨zi, -, i2, i3⟩ := side_levels S hs hij hjk hik
  obtain ⟨zj, j1, -, j3⟩ := side_levels S hs hij.symm hik hjk
  obtain ⟨zk, k1, -, k3⟩ := side_levels S hs hik.symm hij hjk.symm
  have G0 : 0 < ∑ l, n i l * dir c r l := by
    rw [E]
    have a1 : 0 < level c (n i) j := pos_of_mul_pos_right (by rw [i2]; exact mul_pos (sub_pos.2 e4) zi) pkj.le
    have a2 : level c (n i) k < 0 := neg_of_mul_neg_right (a := coef q c j k) (by rw [i3]; exact mul_neg_of_neg_of_pos (by linarith) zi) pjk.le
    linarith [mul_pos pij a1, mul_pos (sub_pos.2 e3) (neg_pos.2 a2)]
  have G1 : 0 < ∑ l, n j l * dir c r l := by
    rw [E, j1]
    refine pos_of_mul_pos_right (a := coef q c i k) ?_ pik.le
    have : coef q c i k * (coef q c i j * total c (n j) + (coef q c i k - 1) * level c (n j) k) = (coef q c i j + coef q c i k - 1) * total c (n j) := by linear_combination (coef q c i k - 1) * j3
    rw [this]; exact mul_pos (by linarith) zj
  have G2 : ∑ l, n k l * dir c r l = 0 := by rw [E, k1]; linear_combination k3
  have Gm : 0 < ∑ l, h l * dir c r l := by
    rw [E]; linarith [level_row S hij hjk hik (hh i).2, level_lt (c := c) hs (hh k).1]
  have di : dir c r i = c i * ∑ l, dir c r l := by rw [sum_dir_one, dir, ri]; ring
  have dj : c j * ∑ l, dir c r l < dir c r j := by rw [sum_dir_one, dir, rj]; linarith [mul_pos s0 pij]
  have dk : dir c r k < c k * ∑ l, dir c r l := by rw [sum_dir_one, dir, rk]; linarith [mul_pos s0 (sub_pos.2 e3)]
  have sd := sum_dir_one (c := c) r
  have di0 : 0 < dir c r i := by rw [di, sd]; exact mul_pos (S.c_pos i) sr0
  have dj0 : 0 < dir c r j := (mul_pos (S.c_pos j) (sr0.trans_eq sd.symm)).trans dj
  have K1 : ⟪P j, v⟫ < ⟪coef q c i j • P j + coef q c i k • P k, v⟫ := by
    rw [inner_two]; linarith [mul_pos (sub_pos.2 e1) (h2.trans_lt h1), mul_nonneg pik.le h2]
  have K0 : ⟪coef q c j i • P i + coef q c j k • P k, v⟫ ≤ ⟪P i, v⟫ → ⟪P i, v⟫ = 0 := fun a => by
    rw [inner_two] at a
    refine le_antisymm (nonpos_of_mul_nonpos_right (a := coef q c j i - 1) ?_ (sub_pos.2 e2)) h0
    linarith [mul_nonneg pjk.le h2]
  have C1 : ⟪C, v⟫ = c i * ⟪P i, v⟫ + c j * ⟪P j, v⟫ + c k * ⟪P k, v⟫ := by
    have e : (1 - ∑ m, c m) • C = ∑ m, c m • p m := by rw [hC, smul_inv_smul₀ s0.ne']
    have e' : C = c i • P i + c j • P j + c k • P k := by
      rw [sum_vec hij hjk hik fun m => c m • p m, sum_three hij hjk hik c] at e
      rw [hP, hP, hP]
      have : C = (1 - (c i + c j + c k)) • C + (c i + c j + c k) • C := by module
      rw [e] at this
      refine this.trans ?_; module
    nth_rewrite 1 [e']
    rw [inner_add_left, inner_two, real_inner_smul_left]
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have KC : ⟪P i, v⟫ = 0 → 0 < ⟪C, v⟫ := fun a => by rw [C1, a]; linarith [mul_pos cj (h2.trans_lt h1), mul_nonneg ck.le h2]
  have KT : ⟪P i, v⟫ ≤ ⟪C, v⟫ → ⟪C, v⟫ < ⟪P j, v⟫ := fun a => by
    by_contra! a'
    rw [sum_three hij hjk hik c] at s0
    have C0 := (h2.trans_lt h1).trans_le a'
    linarith [mul_nonneg ci.le (sub_nonneg.2 a), mul_nonneg cj.le (sub_nonneg.2 a'), mul_pos ck (sub_pos.2 (h1.trans_le a')), mul_pos s0 C0]
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, N, ⟨x0, x1, x2⟩, ⟨x3, x4, x5⟩, -, back, hM⟩ := frame hp S hij hjk hik
  obtain ⟨m, M⟩ := hM h hh
  have eu : σ • ((1 - ∑ m, c m) • v) = (dir c r ∘ π) 0 • (x 0 - x 6) + (dir c r ∘ π) 1 • (x 1 - x 6) + (dir c r ∘ π) 2 • (x 2 - x 6) := by
    rw [hv', sum_vec hij hjk hik fun l => dir c r l • p l, x0, x1, x2]; simp only [Function.comp]; module
  have val : ∀ (N : ℝ³) (F : Fin 3 → ℝ), ⟪N, x 0 - x 6⟫ = F (π 0) → ⟪N, x 1 - x 6⟫ = F (π 1) → ⟪N, x 2 - x 6⟫ = F (π 2) → ⟪N, σ • ((1 - ∑ m, c m) • v)⟫ = ∑ l, F l * dir c r l := fun N F e0 e1 e2 => by
    rw [eu, comb, e0, e1, e2, sum_three hij hjk hik fun l => F l * dir c r l]; simp only [Function.comp]; ring
  have sd' : (dir c r ∘ π) 0 + (dir c r ∘ π) 1 + (dir c r ∘ π) 2 = ∑ l, dir c r l := (sum_three hij hjk hik (dir c r)).symm
  -- the heights from the tip
  have ht : ∀ a a' : ℝ³, a + C = a' → ⟪σ • a, σ • ((1 - ∑ m, c m) • v)⟫ = (1 - ∑ m, c m) * (⟪a', v⟫ - ⟪C, v⟫) := fun a a' e => by
    rw [scale_inner hσ, real_inner_smul_right, ← e, inner_add_left]; ring
  have y0 := ht _ _ (hP (π 0)).symm
  have y1 := ht _ _ (hP (π 1)).symm
  have y3 := ht _ _ (chart S hs hC hP hij hjk hik)
  have y4 := ht _ _ (chart S hs hC hP hij.symm hik hjk)
  refine back (model_last M eu di0 dj0 (by rw [sd']; exact di) (by rw [sd']; exact dj) (by rw [sd']; exact dk) (by rw [val _ (n (π 0)) (M.gn 0).1 (M.gn 0).2.1 (M.gn 0).2.2]; exact G0) (by rw [val _ (n (π 1)) (M.gn 1).1 (M.gn 1).2.1 (M.gn 1).2.2]; exact G1)
    (by rw [val _ (n (π 2)) (M.gn 2).1 (M.gn 2).2.1 (M.gn 2).2.2]; exact G2) (by rw [val m h M.mn.1 M.mn.2.1 M.mn.2.2]; exact Gm) ?_ ?_ ?_)
  · rw [x1, x3, y1, y3]; exact mul_lt_mul_of_pos_left (by linarith) s0
  · rw [x0, x1, x4, y0, y1, y4]; intro a
    have a := K0 (by linarith [le_of_mul_le_mul_left a s0])
    have a' := KC a
    exact ⟨mul_lt_mul_of_pos_left (by linarith) s0, mul_neg_of_pos_of_neg s0 (by linarith)⟩
  · rw [x0, x1, y0, y1]; intro a
    exact mul_pos s0 (sub_pos.2 (KT (by linarith [nonpos_of_mul_nonpos_right a s0])))

/-! ## The theorem -/

/-- **A reciprocal pair**, if the edge from `P i` to `A j` can be used. -/
theorem first (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : 1 < coef q c i j) (e2 : 1 < coef q c j i)
    (G : 0 < (coef q c k j - 1) * (coef q c j i - 1) * coef q c i k + (coef q c i j - 1) * coef q c j k * coef q c k i) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hN
  have hE : ¬ Every p q := fun h => hN h.self
  have A := six_rule hp S hN hij hjk hik e2 G
  have pu := coef_pos S hik
  have pv := coef_pos S hjk
  have pp := coef_pos S hik.symm
  have pq := coef_pos S hjk.symm
  have a0 : 0 < coef q c i j := zero_lt_one.trans e1
  have b0 : 0 < coef q c j i := zero_lt_one.trans e2
  have p1 : coef q c k i < 1 := by
    by_contra! a
    have := pos_of_mul_pos_right ((mul_nonneg a0.le (sub_nonneg.2 a)).trans_lt A) pq.le
    exact hN (row_column hp S hij.symm hik hjk e1 (sub_pos.1 this) e2.le a (.inl e2))
  have hs := sum_lt S hij hjk hik e1.le
  obtain ⟨h, hh⟩ := top_exists S
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → ℝ³, ∀ l, P l = p l + C := ⟨_, fun _ => rfl⟩
  have Dp : ∀ l, 0 < ⟪P l, P l⟫ := fun l => real_inner_self_pos.2 (ne_zero hp S.c_pos hs hC hP l)
  have sw : ∀ a b : Fin 3, ⟪P a, P b⟫ = ⟪P b, P a⟫ := fun a b => real_inner_comm _ _
  have Z := total_pos S hs hij hjk hik (hh i).2 (hh j).1 (hh k).1.le
  have lt := fun l => level_lt (c := c) hs (hh l).1
  obtain ⟨r1, r2⟩ := pair_corner hp S hh hE hs hC hP hij hjk hik e1 e2 (by
    linarith [mul_pos b0 (sub_pos.2 A), mul_pos (mul_pos a0 pp) (show 0 < coef q c j i + coef q c j k - 1 by linarith)])
  have Ti : coef q c j k ≤ 1 → 0 < level c h i := fun a => by
    refine pos_of_mul_pos_right (a := coef q c j i) ?_ b0.le
    linarith [level_row S hij.symm hik hjk (hh j).2, mul_pos pv (sub_pos.2 (lt k)), mul_nonneg (sub_nonneg.2 a) Z.le]
  rcases lt_or_ge (coef q c i k) 1 with hu | hu
  · -- the view along the edge from `P k` to `A i`
    have hv : coef q c j k ≤ 1 ∧ (coef q c j k < 1 ∨ 1 < coef q c k j) := by
      rcases le_or_gt (coef q c k j) 1 with a | a
      · have : coef q c j k < 1 := by
          by_contra! a'
          exact hE (every hp S hij.symm hik hjk e2.le e1.le a' (.inr (.inr e1)) a (.inl p1.le))
        exact ⟨this.le, .inl this⟩
      · refine ⟨?_, .inr a⟩
        by_contra! a'
        exact hN (row_column hp S hij hjk hik e2 a' e1.le a.le (.inl e1))
    have k1 := (small_row hp S hE hs hC hP hik hjk.symm hij hu p1).1.2
    have k0 : ⟪P k, P i⟫ ≤ coef q c i j * ⟪P j, P i⟫ + coef q c i k * ⟪P k, P i⟫ := by
      rcases lt_or_ge (coef q c k j) 1 with a | a
      · exact (small_row hp S hE hs hC hP hjk hik.symm hij.symm (hv.2.resolve_right a.le.not_gt) a).2.2
      · have K := (edge_rows hp S hh hE hs hC hP hjk hik.symm hij.symm (y := 0) (z := 1) le_rfl zero_le_one (by norm_num) (by linarith [mul_nonneg (sub_nonneg.2 a) pu.le]) (by linarith [hv.1]) (by linarith) (by linarith [Ti hv.1]) A.le rfl).2.1
        simpa only [zero_smul, one_smul, zero_add] using K
    have hd : 0 < ⟪P j, P j⟫ + ⟪P k, P k⟫ - 2 * ⟪P j, P k⟫ := by
      have ne : P j - P k ≠ 0 := by
        rw [hP, hP, add_sub_add_right_eq_sub, sub_ne_zero]; exact hp.injective.ne hjk
      have := real_inner_self_pos.2 ne
      rw [inner_sub_left, inner_sub_right, inner_sub_right, sw k j] at this
      linarith
    have N := numbers_last e1 (by rw [sw j k]; exact k1) hd pu hu
    refine hN (last hp S hh hs hC hP hij hjk hik e1 e2 hu p1 rfl ?_ ?_ ?_) <;> simp only [inner_view _ rfl]
    · rw [sw i j, sw i k]; linarith
    · rw [sw k j]; linarith
    · rw [sw k j]; exact N
  · have q1 : 1 < coef q c k j := by
      by_contra! a
      exact hE (every hp S hij hjk hik e1.le e2.le hu (.inr (.inr e2)) p1.le (.inl a))
    have v1 : coef q c j k ≤ 1 := by
      by_contra! a
      exact hN (row_column hp S hij hjk hik e2 a e1.le q1.le (.inl e1))
    have st : coef q c i k * (coef q c j i - 1) < coef q c j k * (coef q c i j - 1) := by
      have a : ¬ 0 < (coef q c k i - 1) * (coef q c i j - 1) * coef q c j k + (coef q c j i - 1) * coef q c i k * coef q c k j := fun G' => by
        have B := six_rule hp S hN hij.symm hik hjk e1 G'
        linarith [mul_pos b0 (sub_pos.2 q1), mul_nonneg pp.le (sub_nonneg.2 v1)]
      linarith [mul_pos (sub_pos.2 q1) (mul_pos (sub_pos.2 e2) pu), mul_pos pp (mul_pos (sub_pos.2 e1) pv)]
    have Tj : 0 < level c h j := by
      refine pos_of_mul_pos_right (a := coef q c k j) ?_ pq.le
      linarith [level_row S hik.symm hij hjk.symm (hh k).2, mul_pos pp (sub_pos.2 (lt i)), mul_pos (sub_pos.2 p1) Z]
    have k1 := (edge_rows hp S hh hE hs hC hP hjk.symm hij.symm hik.symm (y := 1) (z := 0) zero_le_one le_rfl (by norm_num) (by linarith [mul_nonneg (sub_nonneg.2 hu) b0.le]) (by linarith) (by linarith) (by linarith) st.le rfl).1.1
    simp only [zero_smul, one_smul, add_zero] at k1
    -- the views between `P j` and `P i` where both conditions are true
    have fin : ∀ y z : ℝ, 0 ≤ y → 0 ≤ z → 0 < y + z → y * (1 - coef q c i k) * coef q c j i + z * (1 - coef q c j k) * coef q c i j ≤ 0 → 0 ≤ y * coef q c k i + z * (1 - coef q c k j) →
        0 ≤ y * ⟪P j, P k⟫ + z * ⟪P i, P k⟫ → False := fun y z y0 z0 yz c1 c2 c3 => by
      have K := (edge_rows hp S hh hE hs hC hP hjk.symm hij.symm hik.symm y0 z0 yz c1 c2 (by linarith [mul_nonneg z0 pq.le, mul_nonneg y0 (sub_pos.2 p1).le]) (by
        rcases y0.lt_or_eq with a | a
        · linarith [mul_pos a Tj, mul_nonneg z0 (Ti v1).le]
        · rw [← a] at yz ⊢; linarith [mul_pos (show 0 < z by linarith) (Ti v1)]) st.le rfl).1.2
      rw [inner_view _ rfl, inner_view _ rfl, sw k j, sw k i] at K
      exact numbers_edge e2 pv (Dp i) (Dp j) y0 z0 yz k1 c3 (by linarith)
    rcases lt_or_ge (coef q c i j * (1 - coef q c j k) * coef q c k i) ((coef q c i k - 1) * coef q c j i * (coef q c k j - 1)) with a | a
    · have B := six_rule hp S hN hjk hik.symm hij.symm q1 (by linarith)
      linarith
    · by_cases w : coef q c i k = 1 ∧ coef q c j k = 1
      · rw [w.1] at r1
        rw [w.2] at r2
        refine fin (coef q c k j - 1) (coef q c k i) (by linarith) pp.le (by linarith) (by rw [w.1, w.2]; linarith) (by linarith) ?_
        have E0 := nonneg_of_mul_nonneg_right (a := coef q c i j) (b := ⟪P j, P k⟫) (by linarith) a0
        have E1 := nonneg_of_mul_nonneg_right (a := coef q c j i) (b := ⟪P i, P k⟫) (by linarith) b0
        exact add_nonneg (mul_nonneg (by linarith) E0) (mul_nonneg pp.le E1)
      · have y0 := mul_nonneg a0.le (sub_nonneg.2 v1)
        have z0 := mul_nonneg (sub_nonneg.2 hu) b0.le
        refine fin (coef q c i j * (1 - coef q c j k)) ((coef q c i k - 1) * coef q c j i) y0 z0 ?_ (by linarith) (by linarith) ?_
        · rcases hu.lt_or_eq with a' | a'
          · linarith [mul_pos (sub_pos.2 a') b0]
          · linarith [mul_pos a0 (sub_pos.2 (v1.lt_of_ne fun h => w ⟨a'.symm, h⟩))]
        · linarith [mul_nonneg (sub_nonneg.2 v1) (sub_nonneg.2 r1), mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 r2)]

/-- **A reciprocal pair of large coefficients**, for all orders of the indices. -/
theorem pair (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (e1 : 1 < coef q c i j) (e2 : 1 < coef q c j i) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  obtain ⟨k, hjk, hik⟩ : ∃ k : Fin 3, j ≠ k ∧ i ≠ k := by clear e1 e2; revert i j; decide
  have hs := sum_lt S hij hjk hik e1.le
  have s := mul_pos (sub_pos.2 hs) (Shape.R_pos S k)
  rw [coef_sum S hik.symm hij hjk.symm] at s
  rcases one_gate e1 e2 (coef_pos S hik) (coef_pos S hjk) (coef_pos S hik.symm) (coef_pos S hjk.symm) (sub_pos.1 s) with G | G
  · exact first hp S hij hjk hik e1 e2 G
  · exact first hp S hij.symm hik hjk e2 e1 G

theorem _root_.MinimalityExtra.sixVerticesWithAReciprocalLargePairAreLocallyRupert : SixVerticesWithAReciprocalLargePairAreLocallyRupert := by
  intro P b g c j hP h0 hcl hc hs h1 h2
  have n1 : j ≠ j + 1 := by clear * -; revert j; decide
  refine of_tip hs.ne (pair (independent hP hs.ne) (shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) hcl hc hs)) n1 ?_ ?_) <;> rw [coef_tipRows hs.ne]
  · exact h1.trans_eq (rows_next j).symm
  · exact h2.trans_eq (rows_before j).symm

/-! ## Examples -/

/-- An example for `sixVerticesWithAReciprocalLargePairAreLocallyRupert`: only two coefficients are large. -/
theorem two_large (hP : LinearIndependent ℝ P) : IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![2, 1 / 2, 3 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![1 / 2, 2, 3 / 4] : Fin 3 → ℝ) l • P (l + 2)) ∪ {∑ l, (1 / 4 : ℝ) • P l}) := by
  refine sixVerticesWithAReciprocalLargePairAreLocallyRupert P _ _ (fun _ => 1 / 4) 0 hP (fun l => ?_) (fun l => ?_) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three]) ?_ ?_
  · fin_cases l <;> norm_num
  · fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  all_goals norm_num

/-- An example where the other row has the coefficients `1` and `1`. -/
theorem pair_and_ones (hP : LinearIndependent ℝ P) : IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 2, 1 / 2] : Fin 3 → ℝ) l • P (l + 1) + (![1, 1 / 2, 2] : Fin 3 → ℝ) l • P (l + 2)) ∪ {∑ l, (1 / 4 : ℝ) • P l}) := by
  refine sixVerticesWithAReciprocalLargePairAreLocallyRupert P _ _ (fun _ => 1 / 4) 1 hP (fun l => ?_) (fun l => ?_) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three]) ?_ ?_
  · fin_cases l <;> norm_num
  · fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num
  · change (1 : ℝ) < 2
    norm_num

end MinimalityExtra.ReciprocalPair
