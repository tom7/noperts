module

public import MinimalityExtra.EdgeShadowRules
public import MinimalityExtra.TriangularShadow

/-!
# Six vertices, and a row with two large coefficients that is answered

The common point of three planes is the origin, as in `SixVertices.lean`. `e i j` is `coef q c i j`, the coefficient of `A i` at `P j`. The row of `A i` has two coefficients that are at least `1`, and `e j i` is at least `1` too.

- `level`, `level_row`: the values of a plane in the directions `P l`. `dir`: a direction in the coordinates of the tip.
- `edge_rows`: the heights at a view between `P j` and `P k` where the face `P i`, `A j`, `A k` is hidden. The outline is `P j`, `P k`, `A j`, `A k`.
- `opens_of_triangle`: an outline with three corners. `corner`, `pair_corner`, `corner_rows`: the views next to `P k` inside of the cone of the `P l`. The outline is `P k`, `A i`, `A k`, `A j`, or the triangle `P k`, `A i`, `A j`.
- `end_row`, `end_row_large`: the view `P i`, only for the ties `e i j = 1` and `e j i = 1`.
- `numbers_first`, `numbers_second`: the contradictions, without geometry.
- `first`, `every`: the theorem for all orders of the indices.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ThreeLargeEntries

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices

variable {x : Fin 7 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {t f g' : Fin 3 → ℝ³} {p P : Fin 3 → ℝ³} {u v w m C : ℝ³} {b g c h F r : Fin 3 → ℝ} {i j k : Fin 3} {y z α β : ℝ}

/-! ## The values of a plane in the directions `P l` -/

/-- The value of the plane `F` in the direction `P l`, times a positive number. -/
noncomputable def level (c F : Fin 3 → ℝ) (l : Fin 3) : ℝ := (1 - ∑ m, c m) * F l + ∑ m, F m * c m

/-- The value of `level` at the points of the plane. -/
noncomputable def total (c F : Fin 3 → ℝ) : ℝ := 1 - ∑ m, c m + ∑ m, F m * c m

/-- The direction `∑ l, r l • P l` in the coordinates of the tip, times a positive number. -/
noncomputable def dir (c r : Fin 3 → ℝ) (l : Fin 3) : ℝ := (1 - ∑ m, c m) * r l + (∑ m, r m) * c l

theorem level_row (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hF : ∑ m, F m * q i m = 1) : coef q c i j * level c F j + coef q c i k * level c F k = total c F := by
  have d := S.diag i
  have e : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  rw [sum_three hij hjk hik fun m => F m * q i m] at hF
  rw [e] at d
  rw [SixVertices.coef, SixVertices.coef, level, level, total, sum_three hij hjk hik c, sum_three hij hjk hik fun m => F m * c m, e]
  linear_combination (1 - (c i + c j + c k)) * hF + ((1 - (c i + c j + c k)) * F i + (F i * c i + F j * c j + F k * c k)) * d

theorem level_one (h : F i = 1) : level c F i = total c F := by rw [level, total, h, mul_one]

theorem level_lt (hs : ∑ m, c m < 1) (h : F i < 1) : level c F i < total c F := by
  rw [level, total]
  linarith [mul_pos (sub_pos.2 hs) (sub_pos.2 h)]

theorem total_pos (S : Shape q n c) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hF : ∑ m, F m * q i m = 1) (hj : F j < 1) (hk : F k ≤ 1) : 0 < total c F := by
  have a := level_row S hij hjk hik hF
  have s := coef_sum S hij hjk hik
  have w := mul_pos (sub_pos.2 hs) (Shape.R_pos S i)
  rw [s] at w
  have a1 := mul_pos (coef_pos S hij) (sub_pos.2 (level_lt hs hj))
  have a2 := mul_nonneg (coef_pos S hik).le (show 0 ≤ total c F - level c F k by rw [level, total]; linarith [mul_nonneg (sub_pos.2 hs).le (sub_nonneg.2 hk)])
  refine pos_of_mul_pos_left (b := coef q c i j + coef q c i k - 1) ?_ w.le
  linarith

theorem sum_dir (F r : Fin 3 → ℝ) : ∑ l, F l * dir c r l = ∑ l, level c F l * r l := by
  simp only [dir, level, Fin.sum_univ_three]; ring

theorem sum_dir_one (r : Fin 3 → ℝ) : ∑ l, dir c r l = ∑ l, r l := by
  simp only [dir, Fin.sum_univ_three]; ring

theorem dir_vec (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C) (r : Fin 3 → ℝ) : (1 - ∑ m, c m) • ∑ l, r l • P l = ∑ l, dir c r l • p l := by
  have e : ∑ l, r l • P l = ∑ l, r l • p l + (∑ l, r l) • C := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hP, smul_add]
  rw [e, smul_add, smul_comm (1 - ∑ m, c m) (∑ l, r l) C, hC, smul_inv_smul₀ (sub_pos.2 hs).ne']
  simp only [dir, Fin.sum_univ_three]; module

/-- The values of the plane of `P i`, `A j`, `A k`. -/
theorem side_levels (S : Shape q n c) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    0 < total c (n i) ∧ level c (n i) i = total c (n i) ∧ coef q c k j * level c (n i) j = (1 - coef q c k i) * total c (n i) ∧ coef q c j k * level c (n i) k = (1 - coef q c j i) * total c (n i) := by
  have a := level_row S hij.symm hik hjk (S.face i j hij).2
  have a' := level_row S hik.symm hij hjk.symm (S.face i k hik).2
  have o : level c (n i) i = total c (n i) := level_one (S.one i)
  rw [o] at a a'
  exact ⟨total_pos S hs hjk hik.symm hij.symm (S.face i j hij).2 (S.face i k hik).1 (S.one i).le, o, by linarith, by linarith⟩

/-! ## Views between `P j` and `P k` -/

theorem inner_two (e e' : ℝ) (a b v : ℝ³) : ⟪e • a + e' • b, v⟫ = e * ⟪a, v⟫ + e' * ⟪b, v⟫ := by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem inner_view (a : ℝ³) (hv : v = y • P j + z • P k) : ⟪a, v⟫ = y * ⟪a, P j⟫ + z * ⟪a, P k⟫ := by rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- **The heights at the view `y • P j + z • P k`**, if the face `P i`, `A j`, `A k` is hidden there and the other two faces of this kind are visible. The diagonal from `P k` to `A k` is the higher one. -/
theorem edge_rows (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (yz : 0 < y + z) (hi : y * (1 - coef q c k i) * coef q c j k + z * (1 - coef q c j i) * coef q c k j ≤ 0) (hj : 0 ≤ y * coef q c i k + z * (1 - coef q c i j))
    (hk : 0 ≤ z * coef q c i j + y * (1 - coef q c i k)) (hH : 0 < y * level c h j + z * level c h k) (D : coef q c k i * (coef q c j k - 1) ≤ coef q c j i * (coef q c k j - 1)) (hv : v = y • P j + z • P k) :
    (⟪P j, v⟫ ≤ ⟪P k, v⟫ ∧ coef q c j i * ⟪P i, v⟫ + coef q c j k * ⟪P k, v⟫ ≤ ⟪P k, v⟫) ∧
    ⟪P j, v⟫ ≤ coef q c k i * ⟪P i, v⟫ + coef q c k j * ⟪P j, v⟫ ∧ coef q c j i * ⟪P i, v⟫ + coef q c j k * ⟪P k, v⟫ ≤ coef q c k i * ⟪P i, v⟫ + coef q c k j * ⟪P j, v⟫ := by
  have s0 := sub_pos.2 hs
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik 0 y z
  have sr : ∑ l, r l = y + z := by rw [sum_three hij hjk hik r, ri, rj, rk, zero_add]
  have E : ∀ F : Fin 3 → ℝ, ∑ l, F l * dir c r l = y * level c F j + z * level c F k := fun F => by
    rw [sum_dir, sum_three hij hjk hik fun l => level c F l * r l, ri, rj, rk]; ring
  obtain ⟨zi, -, i2, i3⟩ := side_levels S hs hij hjk hik
  obtain ⟨zj, j1, -, j3⟩ := side_levels S hs hij.symm hik hjk
  obtain ⟨zk, k1, -, k3⟩ := side_levels S hs hik.symm hij hjk.symm
  have eij := coef_pos S hij
  have eik := coef_pos S hik
  have ejk := coef_pos S hjk
  have ekj := coef_pos S hjk.symm
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have V : View n c h i j k (dir c r) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dir, ri, sr]; linarith [mul_pos yz ci]
    · rw [sum_dir_one, dir, ri, sr]; linarith
    · rw [sum_dir_one, dir, rj, sr]; linarith [mul_nonneg s0.le y0]
    · rw [sum_dir_one, dir, rk, sr]; linarith [mul_nonneg s0.le z0]
    · rw [E]
      refine nonpos_of_mul_nonpos_right (a := coef q c j k * coef q c k j) ?_ (mul_pos ejk ekj)
      have : coef q c j k * coef q c k j * (y * level c (n i) j + z * level c (n i) k) = (y * (1 - coef q c k i) * coef q c j k + z * (1 - coef q c j i) * coef q c k j) * total c (n i) := by
        linear_combination y * coef q c j k * i2 + z * coef q c k j * i3
      rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hi zi.le
    · rw [E, j1]
      refine nonneg_of_mul_nonneg_right (a := coef q c i k) ?_ eik
      have : coef q c i k * (y * total c (n j) + z * level c (n j) k) = (y * coef q c i k + z * (1 - coef q c i j)) * total c (n j) := by linear_combination z * j3
      rw [this]; exact mul_nonneg hj zj.le
    · rw [E, k1]
      refine nonneg_of_mul_nonneg_right (a := coef q c i j) ?_ eij
      have : coef q c i j * (y * level c (n k) j + z * total c (n k)) = (z * coef q c i j + y * (1 - coef q c i k)) * total c (n k) := by linear_combination y * k3
      rw [this]; exact mul_nonneg hk zk.le
    · rw [E]; exact hH
  have hv' : (1 - ∑ m, c m) • v = ∑ l, dir c r l • p l := by
    rw [← dir_vec hs hC hP, sum_vec hij hjk hik fun l => r l • P l, ri, rj, rk, hv, zero_smul, zero_add]
  have D' : q k i * (q j k + q j j - 1) ≤ q j i * (q k k + q k j - 1) := by
    have sj := coef_sum S hij.symm hik hjk
    have sk := coef_sum S hik.symm hij hjk.symm
    have e1 : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
    have e2 : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
    have a : 0 ≤ (1 - ∑ m, c m) * (q j i * (∑ m, q k m - 1) - q k i * (∑ m, q j m - 1)) := by
      have : (1 - ∑ m, c m) * (q j i * (∑ m, q k m - 1) - q k i * (∑ m, q j m - 1)) = coef q c j i * (coef q c k j - 1) - coef q c k i * (coef q c j k - 1) := by
        have x1 : q j i = coef q c j i + c i * (∑ m, q j m - 1) := by rw [SixVertices.coef]; ring
        have x2 : q k i = coef q c k i + c i * (∑ m, q k m - 1) := by rw [SixVertices.coef]; ring
        rw [x1, x2]
        linear_combination coef q c j i * sk - coef q c k i * sj
      rw [this]; linarith
    have a' := nonneg_of_mul_nonneg_right a s0
    rw [e1, e2] at a'
    linarith
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (view_row hp S hh hij hjk hik hN V (by rw [dir, ri, sr]; linarith [mul_pos yz ci]) hv').1 D'
  have k1 := shift (C := C) s0 a1
  have k2 := shift (C := C) s0 a2
  have k3 := shift (C := C) s0 a3
  have k4 := shift (C := C) s0 a4
  rw [chart S hs hC hP hij.symm hik hjk] at k2 k4
  rw [chart S hs hC hP hik.symm hij hjk.symm] at k3 k4
  simp only [← hP, inner_two] at k1 k2 k3 k4
  exact ⟨⟨k1, k2⟩, k3, k4⟩

/-! ## Views next to `P k`, inside of the cone of the `P l` -/

/-- **An outline with three corners.** The tip is hidden and can be replaced. -/
theorem opens_of_triangle (hx : Function.Injective x) {a b c : Fin 7} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (h6 : a ≠ 6 ∧ b ≠ 6 ∧ c ≠ 6) (h1 : Side x u 0 a b) (h2 : Side x u 0 b c) (h3 : Side x u 0 c a) : Opens x := fun V hV => by
  obtain ⟨u0, hO⟩ := outline_of_sides (k := 0) (l := ![a, b, c]) (w := u) fun i => by
    fin_cases i
    exacts [h1, h2, h3]
  obtain ⟨m1, p0, p1, p2⟩ := hO 0
  obtain ⟨m2, q0, q1, q2⟩ := hO 1
  obtain ⟨m3, r0, r1, r2⟩ := hO 2
  change ⟪m1, x b - x a⟫ = 0 at p1
  change ⟪m2, x c - x b⟫ = 0 at q1
  change ⟪m3, x a - x c⟫ = 0 at r1
  have key : ∀ (m : ℝ³) (a b : Fin 7), a ≠ 6 → b ≠ 6 → (∀ j, j ≠ a → j ≠ b → ⟪m, x j - x a⟫ < 0) → ⟪m, x b - x a⟫ = 0 → ∀ v ∈ V, v ≠ x a → v ≠ x b → 0 < ⟪-m, v - x a⟫ := by
    intro m a b a6 b6 H e v hv va vb
    rw [inner_neg_left, neg_pos]
    rcases hV.sub v hv with ⟨l, rfl⟩ | hw
    · exact H l (fun e => va (e ▸ rfl)) fun e => vb (e ▸ rfl)
    · have I : ∀ l, ⟪m, x l - x a⟫ ≤ 0 := fun l => by
        by_cases l1 : l = a
        · rw [l1, sub_self, inner_zero_right]
        by_cases l2 : l = b
        · rw [l2, e]
        exact (H l l1 l2).le
      have k := hw.inner_le I
      exact k.1.lt_of_ne fun h => (H 6 a6.symm b6.symm).ne (k.2 h)
  have mem : ∀ l : Fin 7, l ≠ 6 → x l ∈ V := hV.mem
  have D : det3 (-m1) (-m2) (-m3) = 0 := by
    have u1 : 0 < ⟪u, u⟫ := real_inner_self_pos.2 u0
    have e := congrArg (⟪·, u⟫) (LargeCoordinates.cramer m1 m2 m3 u)
    have e' : det3 (-m1) (-m2) (-m3) = -det3 m1 m2 m3 := by simp only [det3, PiLp.neg_apply]; ring
    simp only [inner_add_left, real_inner_smul_left, p0, q0, r0, mul_zero, add_zero] at e
    rw [e', (mul_eq_zero.1 e).resolve_right u1.ne', neg_zero]
  exact triangularShadowIsLocallyRupert _ (Minimality.TriangularShadow.hasTriangularShadow_of_planes (p := -m1) (q := -m2) (r := -m3) (mem a h6.1) (mem b h6.2.1) (mem c h6.2.2) (hx.ne hab) (hx.ne hbc) (hx.ne hca)
    (by rw [inner_neg_left, p1, neg_zero]) (by rw [inner_neg_left, q1, neg_zero]) (by rw [inner_neg_left, r1, neg_zero])
    (key m1 a b h6.1 h6.2.1 p2 p1) (key m2 b c h6.2.1 h6.2.2 q2 q1) (key m3 c a h6.2.2 h6.1 r2 r1) (by rw [Minimality.det3_expand]; simp only [det3] at D; linarith))

/-- The outline `x 2`, `x 4`, `x 5`, `x 3`, or the triangle `x 2`, `x 4`, `x 3`. -/
theorem model_corner (M : Model x q n c h t f g' m) (hu : u = r 0 • (x 0 - x 6) + r 1 • (x 1 - x 6) + r 2 • (x 2 - x 6)) (r0 : c 0 * (r 0 + r 1 + r 2) < r 0) (r1 : c 1 * (r 0 + r 1 + r 2) < r 1)
    (h0 : ⟪g' 0, u⟫ < 0) (h1 : ⟪g' 1, u⟫ < 0) (h2 : 0 < ⟪g' 2, u⟫) :
    (⟪m, u⟫ < 0 → Opens x) ∧ (0 < ⟪m, u⟫ → 0 ≤ det3 (x 4 - x 2) (x 5 - x 2) (x 3 - x 2) → ⟪x 4 - x 6, u⟫ < ⟪x 2 - x 6, u⟫ ∨ ⟪x 3 - x 6, u⟫ < ⟪x 2 - x 6, u⟫ → Opens x) := by
  obtain ⟨H, S, hD, hm, -, gn, ⟨f0, f1, f2⟩, m0, m1, m2⟩ := M
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  have F0 : ⟪f 0, u⟫ < 0 := by
    rw [hu, comb, H.nf0, a1, f0]
    have := (lt_div_iff₀' (S.c_pos 0)).2 r0
    linarith [show r 0 * (1 / c 0) = r 0 / c 0 by ring]
  have F1 : ⟪f 1, u⟫ < 0 := by
    rw [hu, comb, H.nf1, a2, f1]
    have := (lt_div_iff₀' (S.c_pos 1)).2 r1
    linarith [show r 1 * (1 / c 1) = r 1 / c 1 by ring]
  obtain ⟨-, -, s32, -, s24, -⟩ := H.sides hD u 0
  obtain ⟨-, s53, -, s43⟩ := H.top_sides hD hm u 0
  obtain ⟨-, -, s54, -⟩ := H.top_sides hD hm (-u) (-0)
  have k32 := s32 (.inl h2) (.inl F0)
  have k24 := s24 (.inl h2) (.inl F1)
  refine ⟨fun hm => ?_, fun hm d l => ?_⟩
  · exact opens_of_triangle H.injective (a := 2) (b := 4) (c := 3) (by decide) (by decide) (by decide) (by decide) k24 (s43 (.inl h2) (.inl hm)) k32
  · have k45 : Side x u 0 4 5 := side_rev (s54 (.inl (by rw [inner_neg_right]; linarith)) (.inl (by rw [inner_neg_right]; linarith)))
    exact four H.injective (a := 2) (b := 4) (c := 5) (d := 3) (by decide) (by decide) k24 k45 (s53 (.inl hm) (.inl h1)) k32 d (l.imp id fun l => .inr (.inl l))

/-- **A view inside of the cone of the `P l`** where the faces `P i`, `A j`, `A k` and `P j`, `A i`, `A k` are hidden. If the face `A i`, `A j`, `A k` is hidden too, the outline is a triangle. Otherwise the diagonal from `A i` to `A j` is the higher one. -/
theorem corner (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (y0 : 0 < y) (z0 : 0 < z) (h0 : y * level c (n i) i + z * level c (n i) j + level c (n i) k < 0) (h1 : y * level c (n j) i + z * level c (n j) j + level c (n j) k < 0)
    (h2 : 0 < y * level c (n k) i + z * level c (n k) j + level c (n k) k) (D : 0 ≤ coef q c i j * coef q c j i + coef q c j i * coef q c k j * (coef q c i k - 1) + coef q c i j * coef q c k i * (coef q c j k - 1)) (hv : v = y • P i + z • P j + P k) :
    (y * level c h i + z * level c h j + level c h k < 0 → Every p q) ∧
    (0 < y * level c h i + z * level c h j + level c h k → ¬ Every p q → ⟪P k, v⟫ ≤ coef q c i j * ⟪P j, v⟫ + coef q c i k * ⟪P k, v⟫ ∧ ⟪P k, v⟫ ≤ coef q c j i * ⟪P i, v⟫ + coef q c j k * ⟪P k, v⟫) := by
  have s0 := sub_pos.2 hs
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik y z 1
  have sr : ∑ l, r l = y + z + 1 := by rw [sum_three hij hjk hik r, ri, rj, rk]
  have E : ∀ F : Fin 3 → ℝ, ∑ l, F l * dir c r l = y * level c F i + z * level c F j + level c F k := fun F => by
    rw [sum_dir, sum_three hij hjk hik fun l => level c F l * r l, ri, rj, rk]; ring
  have hv' : (1 - ∑ m, c m) • v = ∑ l, dir c r l • p l := by
    rw [← dir_vec hs hC hP, sum_vec hij hjk hik fun l => r l • P l, ri, rj, rk, hv, one_smul]
  have dl : ∀ l, 0 < r l → c l * ∑ m, dir c r m < dir c r l := fun l h => by rw [sum_dir_one, dir]; linarith [mul_pos s0 h]
  have di := dl i (by rw [ri]; exact y0)
  have dj := dl j (by rw [rj]; exact z0)
  have ei := coef_sum S hij hjk hik
  have ej := coef_sum S hij.symm hik hjk
  have ek := coef_sum S hik.symm hij hjk.symm
  have zi := S.diag i
  have zj := S.diag j
  have zk := S.diag k
  have sc := sum_three hij hjk hik c
  have xq : ∀ a b, q a b = coef q c a b + c b * (∑ m, q a m - 1) := fun a b => by rw [SixVertices.coef]; ring
  have det : (1 - ∑ m, c m) * (q j i * (q k j * (q i k - 1) - (q k k - 1) * q i j) - q j j * (q k i * (q i k - 1) - (q k k - 1) * q i i) + (q j k - 1) * (q k i * q i j - q k j * q i i)) =
      coef q c i j * coef q c j i + coef q c j i * coef q c k j * (coef q c i k - 1) + coef q c i j * coef q c k i * (coef q c j k - 1) := by
    rw [← zi, ← zj, ← zk, xq j i, xq k j, xq i k, xq i j, xq k i, xq j k]
    have a1 : coef q c i k = (1 - ∑ m, c m) * (∑ m, q i m - 1) - coef q c i j + 1 := by linarith
    have a2 : coef q c j k = (1 - ∑ m, c m) * (∑ m, q j m - 1) - coef q c j i + 1 := by linarith
    have a3 : coef q c k j = (1 - ∑ m, c m) * (∑ m, q k m - 1) - coef q c k i + 1 := by linarith
    rw [a1, a2, a3, sc]
    ring
  have d0 := nonneg_of_mul_nonneg_right (D.trans_eq det.symm) s0
  rw [← E] at h0 h1 h2
  rw [← E]
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, N, ⟨x0, x1, x2⟩, ⟨x3, x4, x5⟩, ho, -, hM⟩ := frame hp S hij hjk hik
  obtain ⟨m, M⟩ := hM h hh
  have eu : σ • ((1 - ∑ m, c m) • v) = (dir c r ∘ π) 0 • (x 0 - x 6) + (dir c r ∘ π) 1 • (x 1 - x 6) + (dir c r ∘ π) 2 • (x 2 - x 6) := by
    rw [hv', sum_vec hij hjk hik fun l => dir c r l • p l, x0, x1, x2]; simp only [Function.comp]; module
  have val : ∀ (N : ℝ³) (F : Fin 3 → ℝ), ⟪N, x 0 - x 6⟫ = F (π 0) → ⟪N, x 1 - x 6⟫ = F (π 1) → ⟪N, x 2 - x 6⟫ = F (π 2) → ⟪N, σ • ((1 - ∑ m, c m) • v)⟫ = ∑ l, F l * dir c r l := fun N F e0 e1 e2 => by
    rw [eu, comb, e0, e1, e2, sum_three hij hjk hik fun l => F l * dir c r l]; simp only [Function.comp]; ring
  have sd : (dir c r ∘ π) 0 + (dir c r ∘ π) 1 + (dir c r ∘ π) 2 = ∑ l, dir c r l := (sum_three hij hjk hik (dir c r)).symm
  have key := model_corner M eu (by rw [sd]; exact di) (by rw [sd]; exact dj) (by rw [val _ (n (π 0)) (M.gn 0).1 (M.gn 0).2.1 (M.gn 0).2.2]; exact h0) (by rw [val _ (n (π 1)) (M.gn 1).1 (M.gn 1).2.1 (M.gn 1).2.2]; exact h1)
    (by rw [val _ (n (π 2)) (M.gn 2).1 (M.gn 2).2.1 (M.gn 2).2.2]; exact h2)
  rw [val m h M.mn.1 M.mn.2.1 M.mn.2.2] at key
  refine ⟨fun a => ho (key.1 a), fun a hN => ?_⟩
  have det' : 0 ≤ det3 (x 4 - x 2) (x 5 - x 2) (x 3 - x 2) := by
    have H := M.solid
    have e1 : x 4 - x 2 = q (π 1) (π 0) • (x 0 - x 6) + q (π 1) (π 1) • (x 1 - x 6) + (q (π 1) (π 2) - 1) • (x 2 - x 6) := by rw [show x 4 - x 2 = (x 4 - x 6) - (x 2 - x 6) by abel, H.a1]; module
    have e2 : x 5 - x 2 = q (π 2) (π 0) • (x 0 - x 6) + q (π 2) (π 1) • (x 1 - x 6) + (q (π 2) (π 2) - 1) • (x 2 - x 6) := by rw [show x 5 - x 2 = (x 5 - x 6) - (x 2 - x 6) by abel, H.a2]; module
    have e3 : x 3 - x 2 = q (π 0) (π 0) • (x 0 - x 6) + q (π 0) (π 1) • (x 1 - x 6) + (q (π 0) (π 2) - 1) • (x 2 - x 6) := by rw [show x 3 - x 2 = (x 3 - x 6) - (x 2 - x 6) by abel, H.a0]; module
    rw [e1, e2, e3, det_lin]
    exact mul_nonneg d0 M.det.le
  have k := not_or.1 fun l => hN (ho (key.2 a det' l))
  simp only [not_lt] at k
  rw [x2, x3, x4, scale_inner hσ, scale_inner hσ, scale_inner hσ] at k
  have k1 := shift (C := C) s0 k.1
  have k2 := shift (C := C) s0 k.2
  rw [chart S hs hC hP hij.symm hik hjk, ← hP, inner_two] at k1
  rw [chart S hs hC hP hij hjk hik, ← hP, inner_two] at k2
  exact ⟨k2, k1⟩

theorem near_neg {A B : ℝ} (h : A < 0 ∨ A = 0 ∧ B < 0) : ∀ᶠ s : ℝ in 𝓝[>] 0, A + s * B < 0 := by
  rcases h with h | ⟨rfl, h⟩
  · filter_upwards [near_pos (-B) (neg_pos.2 h)] with s hs
    linarith
  · filter_upwards [self_mem_nhdsWithin] with s hs
    linarith [mul_neg_of_pos_of_neg (Set.mem_Ioi.1 hs) h]

/-- Close to `P k`, for a given ratio of the two other coordinates. -/
theorem corner_limit (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (α0 : 0 < α) (β0 : 0 < β) (h0 : level c (n i) k < 0) (h1 : level c (n j) k < 0 ∨ level c (n j) k = 0 ∧ α * level c (n j) i + β * level c (n j) j < 0)
    (D : 0 ≤ coef q c i j * coef q c j i + coef q c j i * coef q c k j * (coef q c i k - 1) + coef q c i j * coef q c k i * (coef q c j k - 1)) :
    ¬ level c h k < 0 ∧ (0 < level c h k ∨ level c h k = 0 ∧ 0 < α * level c h i + β * level c h j →
      ⟪P k, P k⟫ ≤ coef q c i j * ⟪P j, P k⟫ + coef q c i k * ⟪P k, P k⟫ ∧ ⟪P k, P k⟫ ≤ coef q c j i * ⟪P i, P k⟫ + coef q c j k * ⟪P k, P k⟫) := by
  have h2 : 0 < level c (n k) k := by
    obtain ⟨a, b, -⟩ := side_levels S hs hik.symm hij hjk.symm
    rw [b]; exact a
  have views : ∀ᶠ s : ℝ in 𝓝[>] 0, ((s * α) * level c h i + (s * β) * level c h j + level c h k < 0 → Every p q) ∧
      (0 < (s * α) * level c h i + (s * β) * level c h j + level c h k → ¬ Every p q →
        ⟪P k, (s * α) • P i + (s * β) • P j + P k⟫ ≤ coef q c i j * ⟪P j, (s * α) • P i + (s * β) • P j + P k⟫ + coef q c i k * ⟪P k, (s * α) • P i + (s * β) • P j + P k⟫ ∧
        ⟪P k, (s * α) • P i + (s * β) • P j + P k⟫ ≤ coef q c j i * ⟪P i, (s * α) • P i + (s * β) • P j + P k⟫ + coef q c j k * ⟪P k, (s * α) • P i + (s * β) • P j + P k⟫) := by
    filter_upwards [self_mem_nhdsWithin, near_neg (A := level c (n i) k) (B := α * level c (n i) i + β * level c (n i) j) (.inl h0), near_neg h1, near_pos (α * level c (n k) i + β * level c (n k) j) h2] with s s0 a0 a1 a2
    exact corner hp S hh hs hC hP hij hjk hik (y := s * α) (z := s * β) (mul_pos s0 α0) (mul_pos s0 β0) (by linarith) (by linarith) (by linarith) D rfl
  refine ⟨fun T => ?_, fun T => ?_⟩
  · obtain ⟨s, k, a⟩ := (views.and (near_neg (B := α * level c h i + β * level c h j) (.inl T))).exists
    exact hN (k.1 (by linarith))
  · have T' : ∀ᶠ s : ℝ in 𝓝[>] 0, -level c h k + s * -(α * level c h i + β * level c h j) < 0 := near_neg (T.imp (fun a => by linarith) fun a => ⟨by linarith [a.1], by linarith [a.2]⟩)
    have e : ∀ s : ℝ, (s * α) • P i + (s * β) • P j + P k = P k + s • (α • P i + β • P j) := fun s => by module
    constructor
    · rw [← inner_two]
      refine limit (w := α • P i + β • P j) ?_
      filter_upwards [views, T'] with s k a
      have := (k.2 (by linarith) hN).1
      rwa [← inner_two, e] at this
    · rw [← inner_two]
      refine limit (w := α • P i + β • P j) ?_
      filter_upwards [views, T'] with s k a
      have := (k.2 (by linarith) hN).2
      rwa [← inner_two, e] at this

/-- **The heights in the direction `P k`**, if `e i j` and `e j i` are larger than `1`. The last condition says which diagonal is higher. -/
theorem pair_corner (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : 1 < coef q c i j) (e2 : 1 < coef q c j i)
    (D : 0 ≤ coef q c i j * coef q c j i + coef q c j i * coef q c k j * (coef q c i k - 1) + coef q c i j * coef q c k i * (coef q c j k - 1)) :
    ⟪P k, P k⟫ ≤ coef q c i j * ⟪P j, P k⟫ + coef q c i k * ⟪P k, P k⟫ ∧ ⟪P k, P k⟫ ≤ coef q c j i * ⟪P i, P k⟫ + coef q c j k * ⟪P k, P k⟫ := by
  obtain ⟨zi, -, -, i3⟩ := side_levels S hs hij hjk hik
  obtain ⟨zj, -, -, j3⟩ := side_levels S hs hij.symm hik hjk
  have h0 : level c (n i) k < 0 := neg_of_mul_neg_right (a := coef q c j k) (by rw [i3]; exact mul_neg_of_neg_of_pos (by linarith) zi) (coef_pos S hjk).le
  have h1 : level c (n j) k < 0 := neg_of_mul_neg_right (a := coef q c i k) (by rw [j3]; exact mul_neg_of_neg_of_pos (by linarith) zj) (coef_pos S hik).le
  rcases lt_trichotomy (level c h k) 0 with a | a | a
  · exact absurd a (corner_limit hp S hh hN hs hC hP hij hjk hik one_pos one_pos h0 (.inl h1) D).1
  · have T := level_row S hij hjk hik (hh i).2
    rw [a, mul_zero, add_zero] at T
    have Tj0 : 0 < level c h j := pos_of_mul_pos_right (T.symm ▸ total_pos S hs hij hjk hik (hh i).2 (hh j).1 (hh k).1.le) (zero_le_one.trans e1.le)
    have q0 : 0 ≤ |level c h i| / level c h j := by positivity
    refine (corner_limit hp S hh hN hs hC hP hij hjk hik (α := 1) (β := 1 + |level c h i| / level c h j) one_pos (by linarith) h0 (.inl h1) D).2 (.inr ⟨a, ?_⟩)
    have : (1 + |level c h i| / level c h j) * level c h j = level c h j + |level c h i| := by rw [add_mul, div_mul_cancel₀ _ Tj0.ne', one_mul]
    rw [this]; linarith [neg_abs_le (level c h i)]
  · exact (corner_limit hp S hh hN hs hC hP hij hjk hik one_pos one_pos h0 (.inl h1) D).2 (.inl a)

/-- **The heights in the direction `P k`**, if `e j i` is larger than `1`, and `e i j` or `e k j` is larger than `1` too. -/
theorem corner_rows (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : 1 ≤ coef q c i j) (e2 : 1 < coef q c j i) (e3 : 1 ≤ coef q c i k) (e4 : coef q c k i ≤ 1) (e5 : 1 < coef q c i j ∨ 1 < coef q c k j) :
    ⟪P k, P k⟫ ≤ coef q c i j * ⟪P j, P k⟫ + coef q c i k * ⟪P k, P k⟫ ∧ ⟪P k, P k⟫ ≤ coef q c j i * ⟪P i, P k⟫ + coef q c j k * ⟪P k, P k⟫ := by
  have p1 := coef_pos S hjk
  have p2 := coef_pos S hik
  have p3 := coef_pos S hik.symm
  have p4 := coef_pos S hjk.symm
  obtain ⟨zi, -, -, i3⟩ := side_levels S hs hij hjk hik
  obtain ⟨zj, j1, j2, j3⟩ := side_levels S hs hij.symm hik hjk
  have D : 0 ≤ coef q c i j * coef q c j i + coef q c j i * coef q c k j * (coef q c i k - 1) + coef q c i j * coef q c k i * (coef q c j k - 1) := by
    have a1 := mul_nonneg (mul_pos (zero_lt_one.trans e2) p4).le (sub_nonneg.2 e3)
    have a2 := mul_nonneg (zero_le_one.trans e1) (show 0 ≤ coef q c j i - coef q c k i by linarith)
    have a3 := mul_nonneg (zero_le_one.trans e1) (mul_pos p3 p1).le
    linarith
  have T := level_row S hij hjk hik (hh i).2
  have Tj : level c h j < total c h := level_lt hs (hh j).1
  have Z : 0 < total c h := total_pos S hs hij hjk hik (hh i).2 (hh j).1 (hh k).1.le
  have h0 : level c (n i) k < 0 := by
    refine neg_of_mul_neg_right (a := coef q c j k) ?_ p1.le
    rw [i3]; exact mul_neg_of_neg_of_pos (by linarith) zi
  rcases e1.lt_or_eq with e1' | e1'
  · exact pair_corner hp S hh hN hs hC hP hij hjk hik e1' e2 D
  · have e5 := e5.resolve_left e1'.symm.le.not_gt
    have a : 0 < level c h k := by
      rw [← e1', one_mul] at T
      exact pos_of_mul_pos_right (a := coef q c i k) (by linarith) p2.le
    have h1 : level c (n j) k = 0 := by
      rw [← e1', sub_self, zero_mul] at j3
      exact (mul_eq_zero.1 j3).resolve_left p2.ne'
    have h1' : level c (n j) i < 0 := by
      refine neg_of_mul_neg_right (a := coef q c k i) ?_ p3.le
      rw [j2]; exact mul_neg_of_neg_of_pos (by linarith) zj
    refine (corner_limit hp S hh hN hs hC hP hij hjk hik (α := 1 + total c (n j) / -level c (n j) i) (β := 1) (by have := div_pos zj (neg_pos.2 h1'); linarith) one_pos h0 (.inr ⟨h1, ?_⟩) D).2 (.inl a)
    have : (1 + total c (n j) / -level c (n j) i) * level c (n j) i = level c (n j) i - total c (n j) := by
      have := h1'.ne
      field_simp; ring
    rw [this, j1]; linarith

/-! ## The view `P i`, for a tie -/

/-- If `e i j = 1`, the product of `P i` and `P k` is not negative. -/
theorem end_row (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : coef q c i j = 1) (e3 : 1 ≤ coef q c i k) (e4 : coef q c k i ≤ 1) (e5 : coef q c k j ≤ 1) (e6 : coef q c k i * (coef q c j k - 1) ≤ coef q c j i * (coef q c k j - 1)) : 0 ≤ ⟪P i, P k⟫ := by
  have p1 := coef_pos S hij.symm
  have p2 := coef_pos S hik
  have p3 := coef_pos S hik.symm
  have p5 := coef_pos S hjk
  have e7 : coef q c j k ≤ 1 := by
    by_contra! a
    linarith [mul_pos p3 (sub_pos.2 a), mul_nonneg p1.le (sub_nonneg.2 e5)]
  rcases e5.lt_or_eq with e5 | e5
  · have e7 : coef q c j k < 1 := by
      by_contra! a
      linarith [mul_nonneg p3.le (sub_nonneg.2 a), mul_pos p1 (sub_pos.2 e5)]
    have K := (small_row hp S hN hs hC hP hjk hik.symm hij.symm e7 e5).2.1
    rw [e1, one_mul, real_inner_comm (P i) (P k)] at K
    exact nonneg_of_mul_nonneg_right (a := coef q c i k) (by linarith) p2
  · have T := level_row S hij.symm hik hjk (hh j).2
    have Z := total_pos S hs hij hjk hik (hh i).2 (hh j).1 (hh k).1.le
    have Ti : 0 < level c h i := by
      refine pos_of_mul_pos_right (a := coef q c j i) ?_ p1.le
      have a1 := mul_nonneg (sub_nonneg.2 e7) Z.le
      have a2 := mul_pos p5 (sub_pos.2 (level_lt (c := c) hs (hh k).1))
      linarith
    have K := (edge_rows hp S hh hN hs hC hP hjk hik.symm hij.symm (y := 0) (z := 1) le_rfl zero_le_one (by norm_num) (by rw [e5]; linarith) (by linarith) (by linarith) (by linarith)
      (by rw [e1, e5]; linarith [mul_nonneg zero_le_one (sub_nonneg.2 e3)]) rfl).2.2
    simp only [zero_smul, one_smul, zero_add] at K
    rw [e1, e5, real_inner_comm (P i) (P k)] at K
    exact nonneg_of_mul_nonneg_right (a := coef q c i k) (by linarith [mul_nonneg p3.le (real_inner_self_nonneg (x := P i))]) p2

/-- The same if `e i j` and `e j i` are both equal to `1`, and `e k j` is larger than `1`. -/
theorem end_row_large (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1) (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : coef q c i j = 1) (e2 : coef q c j i = 1) (e3 : 1 ≤ coef q c i k) (e4 : coef q c k i ≤ 1) (e5 : 1 < coef q c k j) : 0 ≤ ⟪P i, P k⟫ := by
  have p3 := coef_pos S hik.symm
  have p5 := coef_pos S hjk
  have Dp : 0 < ⟪P i, P i⟫ := real_inner_self_pos.2 (ne_zero hp S.c_pos hs hC hP i)
  rcases le_or_gt (coef q c j k) 1 with e7 | e7
  · have T := level_row S hij.symm hik hjk (hh j).2
    have Z := total_pos S hs hij hjk hik (hh i).2 (hh j).1 (hh k).1.le
    have Ti : 0 < level c h i := by
      rw [e2, one_mul] at T
      linarith [mul_nonneg (sub_nonneg.2 e7) Z.le, mul_pos p5 (sub_pos.2 (level_lt (c := c) hs (hh k).1))]
    have K := (edge_rows hp S hh hN hs hC hP hjk hik.symm hij.symm (y := 0) (z := 1) le_rfl zero_le_one (by norm_num) (by linarith [mul_nonneg (sub_pos.2 e5).le (zero_le_one.trans e3)]) (by linarith) (by linarith) (by linarith)
      (by rw [e1]; linarith [mul_nonneg (zero_le_one.trans e5.le) (sub_nonneg.2 e3)]) rfl).2
    simp only [zero_smul, one_smul, zero_add] at K
    rw [e1, real_inner_comm (P i) (P k)] at K
    by_contra! a
    have b : ⟪P j, P i⟫ < 0 := by
      refine neg_of_mul_neg_right (a := coef q c k j - 1) ?_ (sub_pos.2 e5).le
      linarith [K.2, mul_pos p3 Dp, mul_neg_of_pos_of_neg (zero_lt_one.trans_le e3) a]
    linarith [K.1, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 e3) a.le]
  · have K := (corner_rows hp S hh hN hs hC hP hjk hik.symm hij.symm e7.le e5 e2.ge e1.le (.inl e7)).1
    rw [e2, one_mul, real_inner_comm (P i) (P k)] at K
    exact nonneg_of_mul_nonneg_right (a := coef q c j k) (by linarith) p5

/-! ## The numbers -/

/-- **The first contradiction.** `D l` are the squared lengths, and `E l` the products of the other two vectors. -/
theorem numbers_first {e01 e02 e10 e12 e20 e21 D1 D2 E0 E1 E2 : ℝ} (h01 : 1 ≤ e01) (h02 : 1 ≤ e02) (h10 : 1 ≤ e10) (h12 : 0 < e12) (h20 : 0 < e20) (h20' : e20 ≤ 1) (h21 : 0 < e21) (D1p : 0 < D1) (D2p : 0 < D2)
    (a1 : e01 * D1 + e02 * E0 ≤ D1) (a2 : E2 ≤ e10 * E2 + e12 * E0) (t : e01 = 1 ∨ 1 < e10) (c1 : e01 = 1 ∨ D2 ≤ e01 * E0 + e02 * D2)
    (v : (e01 - 1) * E0 + e02 * D2 ≤ (e01 - 1) * D1 + e02 * E0 ∨ (0 ≤ E1 ∨ D2 ≤ e10 * E1 + e12 * D2) ∧ e10 * ((e01 - 1) * E2 + e02 * E1) + e12 * ((e01 - 1) * E0 + e02 * D2) ≤ e20 * ((e01 - 1) * E2 + e02 * E1) + e21 * ((e01 - 1) * D1 + e02 * E0)) : False := by
  have p02 : 0 < e02 := by linarith
  have p10 : 0 < e10 := by linarith
  have u := sub_nonneg.2 h01
  rcases v with v | ⟨c2, v⟩
  · have w : (e01 - 1) * E0 + e02 * D2 ≤ 0 := by linarith
    rcases c1 with c1 | c1
    · rw [c1] at w; linarith [mul_pos p02 D2p]
    · linarith [mul_nonneg u (sub_nonneg.2 c1), mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans h01) w, mul_pos (show 0 < e01 + e02 - 1 by linarith) D2p]
  · have E0n : E0 ≤ 0 := nonpos_of_mul_nonpos_right (a := e02) (by linarith [mul_nonneg u D1p.le]) p02
    have w : (e10 - e20) * ((e01 - 1) * E2 + e02 * E1) + e12 * ((e01 - 1) * E0 + e02 * D2) ≤ 0 := by
      linarith [mul_nonneg h21.le (show 0 ≤ -((e01 - 1) * D1 + e02 * E0) by linarith)]
    have s1 : 0 ≤ (e01 - 1) * ((e10 - e20) * E2 + e12 * E0) := by
      rcases t with t | t
      · rw [t, sub_self, zero_mul]
      · have E2n : 0 ≤ E2 := nonneg_of_mul_nonneg_right (a := e10 - 1) (by linarith [mul_nonneg h12.le (neg_nonneg.2 E0n)]) (by linarith)
        exact mul_nonneg u (by linarith [mul_nonneg (sub_nonneg.2 h20') E2n])
    have w' : e02 * ((e10 - e20) * E1 + e12 * D2) ≤ 0 := by linarith
    have w'' := nonpos_of_mul_nonpos_right w' p02
    rcases c2 with c2 | c2
    · linarith [mul_nonneg (show 0 ≤ e10 - e20 by linarith) c2, mul_pos h12 D2p]
    · linarith [mul_nonneg (show 0 ≤ e10 - e20 by linarith) (sub_nonneg.2 c2), mul_nonpos_of_nonneg_of_nonpos p10.le w'', mul_nonneg (show 0 ≤ e10 - e20 by linarith) D2p.le, mul_pos (mul_pos h20 h12) D2p]

/-- **The second contradiction.** -/
theorem numbers_second {e01 e02 e10 e12 D0 D1 D2 E0 E1 E2 : ℝ} (h01 : 1 ≤ e01) (h02 : 1 ≤ e02) (h10 : 1 ≤ e10) (h12 : 0 < e12) (h12' : e12 < 1) (D0p : 0 < D0) (D1p : 0 < D1) (D2p : 0 < D2)
    (a1 : D1 ≤ E2) (c1 : D2 ≤ e01 * E0 + e02 * D2) (c2 : D2 ≤ e10 * E1 + e12 * D2) (t : 1 < e10 ∨ 1 < e02 ∧ D2 ≤ E1)
    (v : e10 * (e01 * (1 - e12) * E2 + (e02 - 1) * e10 * D0) + e12 * (e01 * (1 - e12) * E0 + (e02 - 1) * e10 * E1) ≤ e01 * (1 - e12) * E2 + (e02 - 1) * e10 * D0) : False := by
  have s := add_nonneg (mul_nonneg (sub_pos.2 h12').le (sub_nonneg.2 c1)) (mul_nonneg (sub_nonneg.2 h02) (sub_nonneg.2 c2))
  have s' : 0 ≤ e01 * (1 - e12) * E0 + (e02 - 1) * e10 * E1 := by linarith
  have w := mul_pos (mul_pos (show 0 < e01 by linarith) (sub_pos.2 h12')) (show 0 < E2 by linarith)
  have w' := mul_nonneg (mul_nonneg (sub_nonneg.2 h02) (show 0 ≤ e10 by linarith)) D0p.le
  rcases t with t | ⟨t, c3⟩
  · linarith [mul_nonneg h12.le s', mul_pos (sub_pos.2 t) (add_pos_of_pos_of_nonneg w w')]
  · have r1 := mul_nonneg (sub_pos.2 h12').le (sub_nonneg.2 c1)
    have r2 := mul_nonneg (mul_nonneg (sub_nonneg.2 h02) (show 0 ≤ e10 by linarith)) (sub_nonneg.2 c3)
    have r3 := mul_pos (mul_pos (sub_pos.2 t) (show 0 < e10 - 1 + e12 by linarith)) D2p
    have s'' : 0 < e01 * (1 - e12) * E0 + (e02 - 1) * e10 * E1 := by linarith
    linarith [mul_pos h12 s'', mul_nonneg (sub_nonneg.2 h10) (add_pos_of_pos_of_nonneg w w').le]

/-! ## The theorem -/

/-- **The first case**, for all orders of the indices. There is no condition on `e k j`. -/
theorem first (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : 1 ≤ coef q c i j) (e2 : 1 ≤ coef q c j i) (e3 : 1 ≤ coef q c i k) (e4 : coef q c k i ≤ 1)
    (e5 : coef q c j k * (coef q c i j - 1) ≤ coef q c i k * (coef q c j i - 1)) : Every p q := by
  by_contra hN
  obtain ⟨h, hh⟩ := EdgeShadowRules.top_exists S
  have p1 := coef_pos S hjk
  have p2 := coef_pos S hik.symm
  have p3 := coef_pos S hjk.symm
  have s1 := coef_sum S hik.symm hij hjk.symm
  have hs := sum_lt S hij hjk hik e1
  have s1' := mul_pos (sub_pos.2 hs) (Shape.R_pos S k)
  rw [s1] at s1'
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → ℝ³, ∀ l, P l = p l + C := ⟨_, fun _ => rfl⟩
  have Dp : ∀ l, 0 < ⟪P l, P l⟫ := fun l => real_inner_self_pos.2 (ne_zero hp S.c_pos hs hC hP l)
  have Z := total_pos S hs hij hjk hik (hh i).2 (hh j).1 (hh k).1.le
  have lt := fun l => level_lt (c := c) hs (hh l).1
  have Tj : 0 < level c h j := by
    refine pos_of_mul_pos_right (a := coef q c k j) ?_ p3.le
    linarith [level_row S hik.symm hij hjk.symm (hh k).2, mul_pos p2 (sub_pos.2 (lt i)), mul_nonneg (sub_nonneg.2 e4) Z.le]
  obtain ⟨⟨-, a1⟩, a2, -⟩ := edge_rows hp S hh hN hs hC hP hik.symm hij hjk.symm (y := 0) (z := 1) le_rfl zero_le_one (by norm_num) (by linarith [mul_nonneg (sub_nonneg.2 e3) (zero_le_one.trans e2)]) (by linarith) (by linarith) (by linarith) e5 rfl
  simp only [zero_smul, one_smul, zero_add] at a1 a2
  have T := level_row S hij hjk hik (hh i).2
  have ov : coef q c i j - 1 + coef q c i k > 0 := by linarith
  have hi : (coef q c i j - 1) * (1 - coef q c k i) * coef q c j k + coef q c i k * (1 - coef q c j i) * coef q c k j ≤ 0 := by
    linarith [mul_nonneg (sub_nonneg.2 e4) (sub_nonneg.2 e5), mul_nonneg (mul_nonneg (zero_le_one.trans e3) (sub_nonneg.2 e2)) s1'.le]
  have cr : (coef q c i j = 1 ∧ (coef q c k j ≤ 1 ∨ coef q c j i = 1 ∧ 1 < coef q c k j)) ∨ 1 < coef q c j i ∧
      ⟪P k, P k⟫ ≤ coef q c i j * ⟪P j, P k⟫ + coef q c i k * ⟪P k, P k⟫ ∧ ⟪P k, P k⟫ ≤ coef q c j i * ⟪P i, P k⟫ + coef q c j k * ⟪P k, P k⟫ := by
    rcases e2.lt_or_eq with e2' | e2'
    · by_cases a : coef q c i j = 1 ∧ coef q c k j ≤ 1
      · exact .inl ⟨a.1, .inl a.2⟩
      · refine .inr ⟨e2', corner_rows hp S hh hN hs hC hP hij hjk hik e1 e2' e3 e4 ?_⟩
        by_contra! b
        exact a ⟨le_antisymm b.1 e1, b.2⟩
    · rw [← e2', sub_self, mul_zero] at e5
      exact .inl ⟨by linarith [nonpos_of_mul_nonpos_right e5 p1], (le_or_gt _ _).imp id fun a => ⟨e2'.symm, a⟩⟩
  have sw : ∀ a b : Fin 3, ⟪P a, P b⟫ = ⟪P b, P a⟫ := fun a b => real_inner_comm _ _
  refine numbers_first e1 e3 e2 p1 p2 e4 p3 (Dp j) (Dp k) (E0 := ⟪P j, P k⟫) (E1 := ⟪P i, P k⟫) (E2 := ⟪P i, P j⟫) (by rw [sw k j] at a1; linarith) (by rw [sw k j] at a2; linarith) (cr.imp And.left And.left) (cr.imp And.left fun a => a.2.1) ?_
  rcases le_total (coef q c j i * (coef q c k j - 1)) (coef q c k i * (coef q c j k - 1)) with D | D
  · left
    have K := (edge_rows hp S hh hN hs hC hP hik hjk.symm hij (y := coef q c i k) (z := coef q c i j - 1) (zero_le_one.trans e3) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [lt j]) D rfl).1.1
    rw [inner_view _ rfl, inner_view _ rfl, sw k j] at K
    linarith
  · right
    refine ⟨cr.imp (fun a => a.2.elim (fun a' => end_row hp S hh hN hs hC hP hij hjk hik a.1 e3 e4 a' D) fun a' => end_row_large hp S hh hN hs hC hP hij hjk hik a.1 a'.1 e3 e4 a'.2) fun a => a.2.2, ?_⟩
    have K := (edge_rows hp S hh hN hs hC hP hij hjk hik (y := coef q c i j - 1) (z := coef q c i k) (by linarith) (zero_le_one.trans e3) (by linarith) hi (by linarith) (by linarith) (by linarith [lt j]) D rfl).2.2
    rw [inner_view _ rfl, inner_view _ rfl, inner_view _ rfl, sw k j] at K
    exact K

/-- **Two large coefficients in the row of `A i`, and `e j i` is large**, for all orders of the indices and all lengths and angles, also for lower tips. -/
theorem every (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : 1 ≤ coef q c i j) (e2 : 1 ≤ coef q c j i) (e3 : 1 ≤ coef q c i k) (t : coef q c i j = 1 ∨ 1 < coef q c i k ∨ 1 < coef q c j i) (e4 : coef q c k i ≤ 1)
    (e5 : coef q c k j ≤ 1 ∨ coef q c j k * (coef q c i j - 1) ≤ coef q c i k * (coef q c j i - 1)) : Every p q := by
  rcases le_or_gt (coef q c j k * (coef q c i j - 1)) (coef q c i k * (coef q c j i - 1)) with D | D
  · exact first hp S hij hjk hik e1 e2 e3 e4 D
  have e5 := e5.resolve_right D.not_ge
  have p1 := coef_pos S hjk
  have e1' : 1 < coef q c i j := by
    by_contra! a
    linarith [mul_nonneg p1.le (sub_nonneg.2 a), mul_nonneg (zero_le_one.trans e3) (sub_nonneg.2 e2)]
  rcases le_or_gt 1 (coef q c j k) with e6 | e6
  · exact first hp S hij.symm hik hjk e2 e1'.le e6 e5 D.le
  by_contra hN
  obtain ⟨h, hh⟩ := EdgeShadowRules.top_exists S
  have p2 := coef_pos S hik.symm
  have p3 := coef_pos S hjk.symm
  have hs := sum_lt S hij hjk hik e1
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → ℝ³, ∀ l, P l = p l + C := ⟨_, fun _ => rfl⟩
  have Dp : ∀ l, 0 < ⟪P l, P l⟫ := fun l => real_inner_self_pos.2 (ne_zero hp S.c_pos hs hC hP l)
  have Z := total_pos S hs hij hjk hik (hh i).2 (hh j).1 (hh k).1.le
  have lt := fun l => level_lt (c := c) hs (hh l).1
  have Tj : 0 < level c h j := by
    refine pos_of_mul_pos_right (a := coef q c k j) ?_ p3.le
    linarith [level_row S hik.symm hij hjk.symm (hh k).2, mul_pos p2 (sub_pos.2 (lt i)), mul_nonneg (sub_nonneg.2 e4) Z.le]
  have Ti : 0 < level c h i := by
    refine pos_of_mul_pos_right (a := coef q c j i) ?_ (zero_le_one.trans e2)
    linarith [level_row S hij.symm hik hjk (hh j).2, mul_pos p1 (sub_pos.2 (lt k)), mul_nonneg (sub_pos.2 e6).le Z.le]
  have sw : ∀ a b : Fin 3, ⟪P a, P b⟫ = ⟪P b, P a⟫ := fun a b => real_inner_comm _ _
  have cr : (⟪P k, P k⟫ ≤ coef q c i j * ⟪P j, P k⟫ + coef q c i k * ⟪P k, P k⟫ ∧ ⟪P k, P k⟫ ≤ coef q c j i * ⟪P i, P k⟫ + coef q c j k * ⟪P k, P k⟫) ∧ (1 < coef q c j i ∨ 1 < coef q c i k ∧ ⟪P k, P k⟫ ≤ ⟪P i, P k⟫) := by
    rcases e2.lt_or_eq with e2' | e2'
    · exact ⟨corner_rows hp S hh hN hs hC hP hij hjk hik e1 e2' e3 e4 (.inl e1'), .inl e2'⟩
    · have t' := (t.resolve_left e1'.ne').resolve_right e2'.symm.le.not_gt
      have T := level_row S hij.symm hik hjk (hh j).2
      rw [← e2', one_mul] at T
      have Tk : 0 < level c h k := pos_of_mul_pos_right (a := coef q c j k) (by linarith [lt i]) p1.le
      have K := edge_rows hp S hh hN hs hC hP hjk hik.symm hij.symm (y := 1) (z := 0) zero_le_one le_rfl (by norm_num) (by linarith [mul_nonneg (sub_nonneg.2 e1) p2.le]) (by linarith) (by linarith) (by linarith)
        (by linarith [mul_nonneg (zero_le_one.trans e1) (sub_nonneg.2 e4), mul_nonneg p3.le (sub_nonneg.2 e3)]) rfl
      simp only [zero_smul, one_smul, add_zero] at K
      have a : 0 ≤ coef q c j k * ⟪P k, P k⟫ := mul_nonneg p1.le real_inner_self_nonneg
      exact ⟨⟨K.2.1, by rw [← e2', one_mul]; linarith [K.1.1]⟩, .inr ⟨t', K.1.1⟩⟩
  obtain ⟨⟨c1, c2⟩, c3⟩ := cr
  have a1 := (edge_rows hp S hh hN hs hC hP hjk.symm hij.symm hik.symm (y := 1) (z := 0) zero_le_one le_rfl (by norm_num) (by linarith [mul_nonneg (sub_nonneg.2 e3) (zero_le_one.trans e2)]) (by linarith) (by linarith) (by linarith) D.le rfl).1.1
  have y0 : 0 < coef q c i j * (1 - coef q c j k) := mul_pos (by linarith) (by linarith)
  have z0 : 0 ≤ (coef q c i k - 1) * coef q c j i := mul_nonneg (by linarith) (by linarith)
  have v := (edge_rows hp S hh hN hs hC hP hjk.symm hij.symm hik.symm (y := coef q c i j * (1 - coef q c j k)) (z := (coef q c i k - 1) * coef q c j i) y0.le z0 (by linarith) (by linarith)
    (add_nonneg (mul_pos y0 p2).le (mul_nonneg z0 (sub_nonneg.2 e5))) (add_nonneg (mul_nonneg z0 p3.le) (mul_nonneg y0.le (sub_nonneg.2 e4))) (add_pos_of_pos_of_nonneg (mul_pos y0 Tj) (mul_nonneg z0 Ti.le)) D.le rfl).1.2
  simp only [zero_smul, one_smul, add_zero] at a1
  rw [inner_view _ rfl, inner_view _ rfl, sw k j, sw k i] at v
  exact numbers_second e1 e3 e2 p1 e6 (Dp i) (Dp j) (Dp k) (E0 := ⟪P j, P k⟫) (E1 := ⟪P i, P k⟫) (E2 := ⟪P i, P j⟫) a1 c1 c2 c3 (by linarith)

/-- The coefficients of `rows` with numbers as indices. -/
theorem rows_six : (rows b g 0 1 = b 0 ∧ rows b g 0 2 = g 0) ∧ (rows b g 1 2 = b 1 ∧ rows b g 1 0 = g 1) ∧ rows b g 2 0 = b 2 ∧ rows b g 2 1 = g 2 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [rows]

theorem _root_.MinimalityExtra.sixVerticesWithAnAnsweredLargeRowAreLocallyRupert : SixVerticesWithAnAnsweredLargeRowAreLocallyRupert := by
  intro P b g V hP h0 hcl0 hcl1 b0 g0 g1 t b2 hd A h1 h2' h3
  obtain ⟨c, c0, cs, h⟩ := one_tip (fun l => Set.mem_union_left _ (Set.mem_range_self l)) h3
  have B := fun l => (h0 l).1
  have G := fun l => (h0 l).2
  have hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2) := fun l => by
    fin_cases l
    · exact hcl0
    · exact hcl1
    · change b 2 * b 0 * (1 - b 1) + g 2 * g 1 * (1 - g 0) < b 0 * g 1
      linarith [mul_nonneg (B 0).le (sub_nonneg.2 b2), mul_pos (mul_pos (B 2) (B 0)) (B 1), mul_nonneg (mul_pos (G 2) (G 1)).le (sub_nonneg.2 g0), mul_nonneg (B 0).le (sub_nonneg.2 g1)]
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := rows_six (b := b) (g := g)
  have e := fun l m => coef_tipRows (b := b) (g := g) (c := c) cs.ne l m
  refine of_every cs.ne (every (i := 0) (j := 1) (k := 2) (independent hP cs.ne) (shape_of (faces B G hcl c0 cs)) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_) h1 h2' h
  · rw [e, r01]; exact b0
  · rw [e, r10]; exact g1
  · rw [e, r02]; exact g0
  · rw [e, e, e, r01, r02, r10]; exact t
  · rw [e, r20]; exact b2
  · rw [e, e, e, e, e, r21, r12, r01, r02, r10]; exact hd

/-! ## Examples -/

/-- An example for `sixVerticesWithAnAnsweredLargeRowAreLocallyRupert`: `g 2 ≤ 1`, and two tips. -/
theorem answered_all (hP : LinearIndependent ℝ P) :
    IsLocallyRupert ({P 0, P 1, P 2, (2 : ℝ) • P 1 + (2 : ℝ) • P 2, (1 / 2 : ℝ) • P 2 + (2 : ℝ) • P 0, (3 / 4 : ℝ) • P 0 + (3 / 4 : ℝ) • P 1} ∪ {∑ l, (1 / 4 : ℝ) • P l, ∑ l, (![1 / 2, 1 / 4, 1 / 5] : Fin 3 → ℝ) l • P l} : Finset ℝ³) := by
  refine sixVerticesWithAnAnsweredLargeRowAreLocallyRupert P ![2, 1 / 2, 3 / 4] ![2, 2, 3 / 4] _ hP (fun l => by fin_cases l <;> norm_num) (by norm_num [Matrix.cons_val]) (by norm_num [Matrix.cons_val]) (by norm_num) (by norm_num) (by norm_num) (.inr (.inl (by norm_num)))
    (by norm_num [Matrix.cons_val]) (.inl (by norm_num [Matrix.cons_val])) (fun l => ?_) (fun l => ?_) fun v hv => ?_
  · fin_cases l <;> simp
  · fin_cases l <;> simp
  · simp only [mem_union, mem_insert, mem_singleton] at hv
    rcases hv with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl
    · exact .inl (subset_convexHull ℝ _ (.inl ⟨0, rfl⟩))
    · exact .inl (subset_convexHull ℝ _ (.inl ⟨1, rfl⟩))
    · exact .inl (subset_convexHull ℝ _ (.inl ⟨2, rfl⟩))
    · exact .inl (subset_convexHull ℝ _ (.inr ⟨0, rfl⟩))
    · exact .inl (subset_convexHull ℝ _ (.inr ⟨1, rfl⟩))
    · exact .inl (subset_convexHull ℝ _ (.inr ⟨2, rfl⟩))
    · exact .inr ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num [Fin.sum_univ_three], rfl⟩
    · exact .inr ⟨_, fun l => by fin_cases l <;> norm_num, by norm_num [Fin.sum_univ_three], rfl⟩

/-- The six points alone. -/
theorem six_points (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l) (hcl0 : b 0 * b 1 * (1 - b 2) + g 0 * g 2 * (1 - g 1) < b 1 * g 2) (hcl1 : b 1 * b 2 * (1 - b 0) + g 1 * g 0 * (1 - g 2) < b 2 * g 0)
    (b0 : 1 ≤ b 0) (g0 : 1 ≤ g 0) (g1 : 1 ≤ g 1) (t : b 0 = 1 ∨ 1 < g 0 ∨ 1 < g 1) (b2 : b 2 ≤ 1) (hd : g 2 ≤ 1 ∨ b 1 * (b 0 - 1) ≤ g 0 * (g 1 - 1)) :
    IsLocallyRupert (univ.image P ∪ univ.image fun l => b l • P (l + 1) + g l • P (l + 2)) := by
  refine sixVerticesWithAnAnsweredLargeRowAreLocallyRupert P b g _ hP h0 hcl0 hcl1 b0 g0 g1 t b2 hd (fun l => mem_union_left _ (mem_image_of_mem _ (mem_univ l))) (fun l => mem_union_right _ (mem_image_of_mem (fun l => b l • P (l + 1) + g l • P (l + 2)) (mem_univ l))) fun v hv => .inl ?_
  simp only [mem_union, mem_image, mem_univ, true_and] at hv
  rcases hv with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact subset_convexHull ℝ _ (.inl ⟨l, rfl⟩)
  · exact subset_convexHull ℝ _ (.inr ⟨l, rfl⟩)

/-- An example with `g 2 = 3 / 2`, larger than `1`. -/
theorem four_large (hP : LinearIndependent ℝ P) : IsLocallyRupert (univ.image P ∪ univ.image fun l => (![2, 1 / 2, 1 / 2] : Fin 3 → ℝ) l • P (l + 1) + (![2, 2, 3 / 2] : Fin 3 → ℝ) l • P (l + 2)) := by
  refine six_points hP (fun l => by fin_cases l <;> norm_num) ?_ ?_ ?_ ?_ ?_ (.inr (.inl ?_)) ?_ (.inr ?_) <;> norm_num [Matrix.cons_val]

/-- An example where no coefficient is larger than `1`. -/
theorem three_ones (hP : LinearIndependent ℝ P) : IsLocallyRupert (univ.image P ∪ univ.image fun l => (![1, 3 / 4, 3 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![1, 1, 3 / 4] : Fin 3 → ℝ) l • P (l + 2)) := by
  refine six_points hP (fun l => by fin_cases l <;> norm_num) ?_ ?_ ?_ ?_ ?_ (.inl ?_) ?_ (.inl ?_) <;> norm_num [Matrix.cons_val]

end MinimalityExtra.ThreeLargeEntries
