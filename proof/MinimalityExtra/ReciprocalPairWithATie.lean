module

public import MinimalityExtra.ReciprocalPair

/-!
# Six vertices, a reciprocal pair with a tie

The coordinates are those of `SixVertices.lean`: the common point of three planes is the origin, and
`e i j = coef q c i j` is the coefficient of `A i` at `P j`. Here `e i j = 1 ≤ e j i`, so this is
the limit of `ReciprocalPair` in which one of the two large coefficients is `1`.

With `I, J, K = P i, P j, P k` and `u = e i k < 1` the solid is locally Rupert if `e j k`, `e k i`
are at most `1` and `e k i * (1 - e j k) ≤ e j i * (1 - e k j)`.

- `cone_rows`: a view in the cone over `-P i`, `P j`, `P k` with the outline `P j`, `P k`, `A j`,
  `A k`.
- `first_row`, `second_row`: two comparisons of products, from two such views next to a vertex.
- `model_tie`: unimodality in the view along the edge from `P k` to `A i`, also if the face `P i`,
  `A j`, `A k` is seen edge-on.
- `tie`: the theorem. `tie_every`: more points can be added if the tip is high toward `P k`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ReciprocalPairWithATie

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry
  MinimalityExtra.SixVertices MinimalityExtra.EdgeShadowRules MinimalityExtra.ThreeLargeEntries

variable {x : Fin 7 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {t f g' : Fin 3 → ℝ³} {p P : Fin 3 → ℝ³}
  {u v m C : ℝ³} {b g c h r : Fin 3 → ℝ} {i j k : Fin 3}

/-- The inequality between coefficients of `view_row`, from the coefficients at the common point. -/
theorem order_q (S : Shape q n c) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (D : coef q c k i * (coef q c j k - 1) ≤ coef q c j i * (coef q c k j - 1)) :
    q k i * (q j k + q j j - 1) ≤ q j i * (q k k + q k j - 1) := by
  have s0 := sub_pos.2 hs
  have sj := coef_sum S hij.symm hik hjk
  have sk := coef_sum S hik.symm hij hjk.symm
  have e1 : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have e2 : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  have a : 0 ≤ (1 - ∑ m, c m) * (q j i * (∑ m, q k m - 1) - q k i * (∑ m, q j m - 1)) := by
    have : (1 - ∑ m, c m) * (q j i * (∑ m, q k m - 1) - q k i * (∑ m, q j m - 1)) =
        coef q c j i * (coef q c k j - 1) - coef q c k i * (coef q c j k - 1) := by
      have x1 : q j i = coef q c j i + c i * (∑ m, q j m - 1) := by rw [SixVertices.coef]; ring
      have x2 : q k i = coef q c k i + c i * (∑ m, q k m - 1) := by rw [SixVertices.coef]; ring
      rw [x1, x2]
      linear_combination coef q c j i * sk - coef q c k i * sj
    rw [this]; linarith
  have a' := nonneg_of_mul_nonneg_right a s0
  rw [e1, e2] at a'
  linarith

/-- **The heights at a view with the outline `P j`, `P k`, `A j`, `A k`.** The view is
`∑ l, r l • P l` with `r i ≤ 0`. -/
theorem cone_rows (hp : LinearIndependent ℝ p) (S : Shape q n c)
    (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1)
    (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (ri : r i ≤ 0) (rj : 0 ≤ r j) (rk : 0 ≤ r k)
    (pos : 0 < dir c r i) (g0 : ∑ l, level c (n i) l * r l ≤ 0)
    (g1 : 0 ≤ ∑ l, level c (n j) l * r l) (g2 : 0 ≤ ∑ l, level c (n k) l * r l)
    (top : 0 < ∑ l, level c h l * r l) (hv : v = ∑ l, r l • P l) :
    (coef q c k i * (coef q c j k - 1) ≤ coef q c j i * (coef q c k j - 1) →
      (⟪P j, v⟫ ≤ ⟪P k, v⟫ ∧ ⟪coef q c j i • P i + coef q c j k • P k, v⟫ ≤ ⟪P k, v⟫) ∧
      ⟪P j, v⟫ ≤ ⟪coef q c k i • P i + coef q c k j • P j, v⟫ ∧
      ⟪coef q c j i • P i + coef q c j k • P k, v⟫ ≤
        ⟪coef q c k i • P i + coef q c k j • P j, v⟫) ∧
    (coef q c j i * (coef q c k j - 1) ≤ coef q c k i * (coef q c j k - 1) →
      (⟪P k, v⟫ ≤ ⟪P j, v⟫ ∧ ⟪coef q c k i • P i + coef q c k j • P j, v⟫ ≤ ⟪P j, v⟫) ∧
      ⟪P k, v⟫ ≤ ⟪coef q c j i • P i + coef q c j k • P k, v⟫ ∧
      ⟪coef q c k i • P i + coef q c k j • P j, v⟫ ≤
        ⟪coef q c j i • P i + coef q c j k • P k, v⟫) := by
  have s0 := sub_pos.2 hs
  have sd := sum_dir_one (c := c) r
  have V : View n c h i j k (dir c r) := by
    refine ⟨pos.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sd, dir]; linarith [mul_nonpos_of_nonneg_of_nonpos s0.le ri]
    · rw [sd, dir]; linarith [mul_nonneg s0.le rj]
    · rw [sd, dir]; linarith [mul_nonneg s0.le rk]
    · rw [sum_dir]; exact g0
    · rw [sum_dir]; exact g1
    · rw [sum_dir]; exact g2
    · rw [sum_dir]; exact top
  have hv' : (1 - ∑ m, c m) • v = ∑ l, dir c r l • p l := by rw [hv, dir_vec hs hC hP]
  have R := view_row hp S hh hij hjk hik hN V pos hv'
  have cj := chart S hs hC hP hij.symm hik hjk
  have ck := chart S hs hC hP hik.symm hij hjk.symm
  refine ⟨fun D => ?_, fun D => ?_⟩
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := R.1 (order_q S hs hij hjk hik D)
    have k1 := shift (C := C) s0 a1
    have k2 := shift (C := C) s0 a2
    have k3 := shift (C := C) s0 a3
    have k4 := shift (C := C) s0 a4
    rw [cj] at k2 k4
    rw [ck] at k3 k4
    simp only [← hP] at k1 k2 k3
    exact ⟨⟨k1, k2⟩, k3, k4⟩
  · have D' := order_q S hs hik hjk.symm hij D
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := R.2 (by
      rw [add_comm (q k k), add_comm (q j k)]; exact D')
    have k1 := shift (C := C) s0 a1
    have k2 := shift (C := C) s0 a2
    have k3 := shift (C := C) s0 a3
    have k4 := shift (C := C) s0 a4
    rw [ck] at k2 k4
    rw [cj] at k3 k4
    simp only [← hP] at k1 k2 k3
    exact ⟨⟨k1, k2⟩, k3, k4⟩

/-- **The first comparison**, from views next to `P k`. -/
theorem first_row (hp : LinearIndependent ℝ p) (S : Shape q n c)
    (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1)
    (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : coef q c i j = 1) (e2 : 1 ≤ coef q c j i)
    (e6 : coef q c k j ≤ 1) (Hk : 0 < level c h k)
    (e7 : coef q c k i * (1 - coef q c j k) ≤ coef q c j i * (1 - coef q c k j)) :
    ⟪P k, P k⟫ ≤ ⟪P j, P k⟫ := by
  have s0 := sub_pos.2 hs
  obtain ⟨zi, -, i2, i3⟩ := side_levels S hs hij hjk hik
  obtain ⟨zj, j1, j2, j3⟩ := side_levels S hs hij.symm hik hjk
  obtain ⟨zk, k1, -, -⟩ := side_levels S hs hik.symm hij hjk.symm
  have pv := coef_pos S hjk
  have pp := coef_pos S hik.symm
  have pq := coef_pos S hjk.symm
  have pik := coef_pos S hik
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have pq1 : 1 < coef q c k i + coef q c k j := by
    have a := coef_sum S hik.symm hij hjk.symm
    linarith [mul_pos s0 (Shape.R_pos S k)]
  have J0 : level c (n j) k = 0 := by
    rw [e1, sub_self, zero_mul] at j3
    exact (mul_eq_zero.1 j3).resolve_left pik.ne'
  obtain ⟨a, ha⟩ : ∃ a, a = (1 - coef q c k j) / coef q c k i := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; exact div_nonneg (sub_nonneg.2 e6) pp.le
  have ap : a * coef q c k i = 1 - coef q c k j := by rw [ha]; exact div_mul_cancel₀ _ pp.ne'
  have I1 : a * level c (n i) j ≤ level c (n i) i := by
    have o : level c (n i) i = total c (n i) := level_one (S.one i)
    have E : coef q c k i * coef q c k j * (total c (n i) - a * level c (n i) j) =
        (coef q c k i + coef q c k j - 1) * total c (n i) := by
      linear_combination -(coef q c k j * level c (n i) j) * ap - (1 - coef q c k j) * i2
    have B : 0 ≤ total c (n i) - a * level c (n i) j := by
      refine nonneg_of_mul_nonneg_right (a := coef q c k i * coef q c k j) ?_ (mul_pos pp pq)
      rw [E]; exact mul_nonneg (by linarith) zi.le
    linarith
  have J1 : a * level c (n j) j - level c (n j) i = 0 := by
    have o : level c (n j) j = total c (n j) := level_one (S.one j)
    have E : coef q c k i * level c (n j) i = (1 - coef q c k j) * total c (n j) := by
      have T := level_row S hik.symm hij hjk.symm (S.face j k hjk).2
      rw [o] at T
      linarith
    have F : coef q c k i * (a * level c (n j) j - level c (n j) i) = 0 := by
      rw [o]; linear_combination total c (n j) * ap - E
    exact (mul_eq_zero.1 F).resolve_left pp.ne'
  have I2 : level c (n i) k ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := coef q c j k) ?_ pv
    rw [i3]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) zi.le
  have key : ∀ᶠ e : ℝ in 𝓝[>] 0,
      ⟪P k, P k + e • (a • P j - P i)⟫ ≤ ⟪P j, P k + e • (a • P j - P i)⟫ := by
    have N := near_pos (A := 1) (a - 1) one_pos
    have D := near_pos (A := c i) (c i * (a - 1) - (1 - ∑ m, c m)) ci
    have T := near_pos (A := level c h k) (a * level c h j - level c h i) Hk
    have K := near_pos (A := level c (n k) k) (a * level c (n k) j - level c (n k) i)
      (by rw [k1]; exact zk)
    filter_upwards [self_mem_nhdsWithin, N, D, T, K] with e e0 N D T K
    have e0' : 0 < e := e0
    obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik (-e) (e * a) 1
    have E : ∀ F : Fin 3 → ℝ, ∑ l, F l * r l = F k + e * (a * F j - F i) := fun F => by
      rw [sum_three hij hjk hik fun l => F l * r l, ri, rj, rk]; ring
    have sr : ∑ l, r l = 1 + e * (a - 1) := by
      rw [sum_three hij hjk hik r, ri, rj, rk]; ring
    have hv : P k + e • (a • P j - P i) = ∑ l, r l • P l := by
      rw [sum_vec hij hjk hik fun l => r l • P l, ri, rj, rk]; module
    refine (((cone_rows hp S hh hN hs hC hP hij hjk hik (by rw [ri]; linarith)
      (by rw [rj]; exact mul_nonneg e0'.le a0) (by rw [rk]; exact zero_le_one)
      (by rw [dir, ri, sr]; linarith) ?_ ?_ ?_ ?_ hv).2
      (by linarith)).1).1
    · rw [E]; linarith [mul_nonpos_of_nonneg_of_nonpos e0'.le (sub_nonpos.2 I1)]
    · rw [E, J0, J1, mul_zero, add_zero]
    · rw [E]; exact K.le
    · rw [E]; exact T
  exact limit key

/-- The outline is `x 0`, `x 1`, `x 3`, `x 4`, and `x 6` can be a corner between `x 0` and `x 1`.
    This
is `ReciprocalPair.model_last`, where the face `x 0`, `x 4`, `x 5` may also be seen edge-on if the
tilt toward `-(x 3 - x 6)` shows it. If the face of the tip, `x 0` and `x 1` is hidden,
    the tip can be
replaced by any points of the solid. -/
theorem model_tie (M : Model x q n c h t f g' m) (hu : u = r 0 • (x 0 - x 6) + r 1 • (x 1 - x 6)
    + r 2 • (x 2 - x 6)) (r0 : 0 < r 0) (r1 : 0 < r 1) (e0 : r 0 = c 0 * (r 0 + r 1 + r 2))
    (e1 : c 1 * (r 0 + r 1 + r 2) < r 1) (e2 : r 2 < c 2 * (r 0 + r 1 + r 2))
    (h0 : 0 < ⟪g' 0, u⟫ ∨ ⟪g' 0, u⟫ = 0 ∧ ⟪g' 0, x 3 - x 6⟫ < 0) (h1 : 0 < ⟪g' 1, u⟫)
        (h2 : ⟪g' 2, u⟫ = 0) (hm : 0 < ⟪m, u⟫) (k1 : ⟪x 1 - x 6, u⟫ < ⟪x 3 - x 6, u⟫)
        (k0 : ⟪x 4 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫ → ⟪x 0 - x 6, u⟫ < ⟪x 1 - x 6, u⟫ ∧
        ⟪x 0 - x 6, u⟫ < 0)
    (kT : ⟪x 0 - x 6, u⟫ ≤ 0 → 0 < ⟪x 1 - x 6, u⟫) :
    IsLocallyRupert (univ.image x) ∧ (⟪t 2, u⟫ < 0 → Opens x) := by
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
  have W0 : ⟪f 0, w⟫ < 0 := by rw [hw, inner_neg_right, same H.f0 (i := 1) (j :=
      3) (by decide) (by decide), H.nf0]; norm_num
  have W2 : ⟪g' 2, w⟫ < 0 := by rw [hw, inner_neg_right, same H.g2 (i := 2) (j :=
      3) (by decide) (by decide), H.ng2]; norm_num
  have WT : 0 < ⟪t 2, w⟫ := by
    rw [hw, inner_neg_right, H.a0, comb, H.nt2, t5, t6]
    linarith [H.pos.1.2.2]
  obtain ⟨s01, s13, -, -, -, s40, s61, -⟩ := H.sides hD u w
  obtain ⟨-, -, -, s60⟩ := H.sides' hD (-u) (-w)
  have c13 := s13 (.inl h1) (.inr ⟨F0, W0⟩)
  have c34 := side34 H hD hmn nm u w (.inl hm) (.inr ⟨h2, W2⟩)
  have c40 := s40 (h0.imp id fun a => ⟨a.1, by rw [hw, inner_neg_right]; exact neg_pos.2 a.2⟩)
      (.inl F1)
  have K1 := not_le.2 k1
  have low : ⟪t 2, u⟫ < 0 → Opens x := fun T V hV =>
    rim4_of (v := w) H.injective hu0 0 1 3 4 (by decide) (hV.path (by decide))
      (s01 (.inl F2) (.inl T)) c13 c34 c40 (fun a b _ _ => not_lt.2 a (k0 b).1) fun _ b _ _ => K1 b
  refine ⟨?_, low⟩
  rcases lt_or_ge ⟪t 2, u⟫ 0 with T | T
  · refine rim4_of (v := w) H.injective hu0 0 1 3 4 (by decide) (.image x _) (s01 (.inl F2)
        (.inl T)) c13 c34 c40 (fun a b _ _ => ?_) fun _ b _ _ => K1 b
    exact not_lt.2 a (k0 b).1
  · have T' : 0 < ⟪t 2, u⟫ ∨ ⟪t 2, u⟫ = 0 ∧ 0 < ⟪t 2, w⟫ := T.lt_or_eq.imp id fun a => ⟨a.symm, WT⟩
    have c06 : Side x u w 0 6 := side_rev (s60 (.inl (by rw [inner_neg_right]; linarith))
        (by simpa only [inner_neg_right, neg_neg_iff_pos, neg_eq_zero] using T'))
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


/-- The face `P i`, `A j`, `A k` in the tie where it contains the directions `P j` and `P k`. -/
theorem tie_face (S : Shape q n c) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hj : level c (n i) j = 0) (hk : level c (n i) k = 0) : ∑ m, n i m * q i m < 0 := by
  have s0 := sub_pos.2 hs
  have d := S.diag i
  have e : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have eF : ∑ m, n i m * c m = c i + n i j * c j + n i k * c k := by
    rw [sum_three hij hjk hik fun m => n i m * c m, S.one i, one_mul]
  have eq : ∑ m, n i m * q i m = q i i + n i j * q i j + n i k * q i k := by
    rw [sum_three hij hjk hik fun m => n i m * q i m, S.one i, one_mul]
  rw [ThreeLargeEntries.level] at hj hk
  have pos : 0 < ∑ m, n i m * c m := by
    by_contra! a
    have a1 : 0 ≤ n i j := nonneg_of_mul_nonneg_right (a := 1 - ∑ m, c m) (by linarith) s0
    have a2 : 0 ≤ n i k := nonneg_of_mul_nonneg_right (a := 1 - ∑ m, c m) (by linarith) s0
    linarith [mul_nonneg a1 (S.c_pos j).le, mul_nonneg a2 (S.c_pos k).le, S.c_pos i]
  have key : (1 - ∑ m, c m) * ∑ m, n i m * q i m = -∑ m, n i m * c m := by
    rw [e] at d
    rw [eF] at hj hk
    rw [eq, eF, sum_three hij hjk hik c]
    rw [sum_three hij hjk hik c] at hj hk
    linear_combination (q i j - (q i i + q i j + q i k - 1) * c j) * hj +
      (q i k - (q i i + q i j + q i k - 1) * c k) * hk -
      (1 - (c i + c j + c k) + (c i + n i j * c j + n i k * c k)) * d
  exact neg_of_mul_neg_right (a := 1 - ∑ m, c m) (by rw [key]; exact neg_neg_of_pos pos) s0.le

/-- **The second comparison.** For `e j k < 1` it is `small_row`. For `e j k = 1` it follows from a
view next to `P i`. -/
theorem second_row (hp : LinearIndependent ℝ p) (S : Shape q n c)
    (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hN : ¬ Every p q) (hs : ∑ m, c m < 1)
    (hC : C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m) (hP : ∀ l, P l = p l + C)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : coef q c i j = 1) (e2 : 1 ≤ coef q c j i)
    (e3 : coef q c i k < 1) (e4 : coef q c j k ≤ 1)
    (e7 : coef q c k i * (1 - coef q c j k) ≤ coef q c j i * (1 - coef q c k j))
    (e6 : coef q c k j ≤ 1) :
    (1 - coef q c i k) * ⟪P i, P k⟫ ≤ ⟪P i, P j⟫ := by
  have s0 := sub_pos.2 hs
  have pik := coef_pos S hik
  have pki := coef_pos S hik.symm
  have pji := coef_pos S hij.symm
  rcases e4.lt_or_eq with e4 | e4
  · have q1 : coef q c k j < 1 := by
      refine e6.lt_of_ne fun a => ?_
      rw [a, sub_self, mul_zero] at e7
      exact not_le.2 (mul_pos pki (sub_pos.2 e4)) e7
    have K := (small_row hp S hN hs hC hP hjk hik.symm hij.symm e4 q1).2.2
    rw [e1, one_mul, real_inner_comm (P i) (P k), real_inner_comm (P i) (P j)] at K
    linarith
  obtain ⟨zi, -, -, -⟩ := side_levels S hs hij hjk hik
  obtain ⟨zj, j1, j2, j3⟩ := side_levels S hs hij.symm hik hjk
  obtain ⟨zk, k1, k2, k3⟩ := side_levels S hs hik.symm hij hjk.symm
  rw [e4, sub_self, zero_mul] at k2
  rw [e1, one_mul] at k3
  have Ki : level c (n k) i = 0 := (mul_eq_zero.1 k2).resolve_left pji.ne'
  have Ji : 0 ≤ level c (n j) i := by
    refine nonneg_of_mul_nonneg_right (a := coef q c k i) ?_ pki
    have T := level_row S hik.symm hij hjk.symm (S.face j k hjk).2
    rw [level_one (S.one j)] at T
    have E : coef q c k i * level c (n j) i = (1 - coef q c k j) * total c (n j) := by linarith
    rw [E]; exact mul_nonneg (sub_nonneg.2 e6) zj.le
  have Jk : level c (n j) k = 0 := by
    rw [e1, sub_self, zero_mul] at j3
    exact (mul_eq_zero.1 j3).resolve_left pik.ne'
  have Z := total_pos S hs hij hjk hik (hh i).2 (hh j).1 (hh k).1.le
  have Hi : 0 < level c h i := by
    have T := level_row S hij.symm hik hjk (hh j).2
    rw [e4, one_mul] at T
    refine pos_of_mul_pos_right (a := coef q c j i) ?_ pji.le
    linarith [level_lt (c := c) hs (hh k).1]
  have key : ∀ᶠ e : ℝ in 𝓝[>] 0,
      ⟪P i, P i + e • (P j - (2 : ℝ) • P k)⟫ ≤ ⟪P j, P i + e • (P j - (2 : ℝ) • P k)⟫ ∧
      ⟪coef q c i k • P k + coef q c i j • P j, P i + e • (P j - (2 : ℝ) • P k)⟫ ≤
        ⟪P j, P i + e • (P j - (2 : ℝ) • P k)⟫ := by
    have N := near_pos (A := 1) (-1) one_pos
    have D := near_pos (A := c k) (-c k - 2 * (1 - ∑ m, c m)) (S.c_pos k)
    have T := near_pos (A := level c h i) (level c h j - 2 * level c h k) Hi
    have I := near_pos (A := level c (n i) i) (level c (n i) j - 2 * level c (n i) k)
      (by rw [level_one (S.one i)]; exact zi)
    filter_upwards [self_mem_nhdsWithin, N, D, T, I] with e e0 N D T I
    have e0' : 0 < e := e0
    obtain ⟨r, rk, ri, rj⟩ := exists_three hik.symm hij hjk.symm (-(2 * e)) 1 e
    have E : ∀ F : Fin 3 → ℝ, ∑ l, F l * r l = F i + e * (F j - 2 * F k) := fun F => by
      rw [sum_three hik.symm hij hjk.symm fun l => F l * r l, ri, rj, rk]; ring
    have sr : ∑ l, r l = 1 - e := by
      rw [sum_three hik.symm hij hjk.symm r, ri, rj, rk]; ring
    have hv : P i + e • (P j - (2 : ℝ) • P k) = ∑ l, r l • P l := by
      rw [sum_vec hik.symm hij hjk.symm fun l => r l • P l, ri, rj, rk]; module
    refine ((cone_rows hp S hh hN hs hC hP hik.symm hij hjk.symm (by rw [rk]; linarith)
      (by rw [ri]; exact zero_le_one) (by rw [rj]; exact e0'.le)
      (by rw [dir, rk, sr]; linarith) ?_ ?_ ?_ ?_ hv).1
      (by rw [e4, e1, sub_self, mul_zero]; exact mul_nonneg pik.le (sub_nonneg.2 e2))).1
    · rw [E, Ki, k1]
      have : level c (n k) j - 2 * total c (n k) ≤ 0 := by
        rw [k3]; linarith [mul_nonneg pik.le zk.le]
      linarith [mul_nonpos_of_nonneg_of_nonpos e0'.le this]
    · rw [E]; exact I.le
    · rw [E, Jk, j1]; linarith [mul_nonneg e0'.le zj.le]
    · rw [E]; exact T
  have A := limit (a := P i) (b := P j) (v := P i) (w := P j - (2 : ℝ) • P k)
    (key.mono fun _ h => h.1)
  have B := limit (a := coef q c i k • P k + coef q c i j • P j) (b := P j) (v := P i)
    (w := P j - (2 : ℝ) • P k) (key.mono fun _ h => h.2)
  rw [e1, one_smul, inner_add_left, real_inner_smul_left, real_inner_comm (P i) (P k)] at B
  rw [real_inner_comm (P i) (P j)] at A
  have K : ⟪P i, P k⟫ ≤ 0 := nonpos_of_mul_nonpos_right (a := coef q c i k) (by linarith) pik
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 e3.le) K,
    real_inner_self_nonneg (x := P i)]

/-! ## The theorem -/

/-- The solid with one tip is locally Rupert. If the tip is hidden in the view along the edge from
`P k` to `A i`, more points can be added. -/
theorem tie_main (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (e1 : coef q c i j = 1) (e2 : 1 ≤ coef q c j i) (e3 : coef q c i k < 1)
    (e4 : coef q c j k ≤ 1) (e5 : coef q c k i ≤ 1)
    (e7 : coef q c k i * (1 - coef q c j k) ≤ coef q c j i * (1 - coef q c k j))
    (hN : ¬ Every p q) : IsLocallyRupert (tipAndTwoTriangles p q) ∧
      ¬ (1 - ∑ m, c m) * (1 - coef q c i k) < c k * coef q c i k := by
  have pik := coef_pos S hik
  have pki := coef_pos S hik.symm
  have pji := coef_pos S hij.symm
  have pjk := coef_pos S hjk
  have pkj := coef_pos S hjk.symm
  have pij : 0 < coef q c i j := coef_pos S hij
  have e6 : coef q c k j ≤ 1 := by
    have a := nonneg_of_mul_nonneg_right
      ((mul_nonneg pki.le (sub_nonneg.2 e4)).trans e7) pji
    linarith
  have hs := sum_lt S hij hjk hik e1.ge
  have s0 := sub_pos.2 hs
  obtain ⟨h, hh⟩ := top_exists S
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → ℝ³, ∀ l, P l = p l + C := ⟨_, fun _ => rfl⟩
  have Z := total_pos S hs hij hjk hik (hh i).2 (hh j).1 (hh k).1.le
  have lt := fun l => level_lt (c := c) hs (hh l).1
  have Hk : 0 < level c h k := by
    have T := level_row S hij hjk hik (hh i).2
    rw [e1, one_mul] at T
    exact pos_of_mul_pos_right (a := coef q c i k) (by linarith [lt j]) pik.le
  have R1 := first_row hp S hh hN hs hC hP hij hjk hik e1 e2 e6 Hk e7
  have R2 := second_row hp S hh hN hs hC hP hij hjk hik e1 e2 e3 e4 e7 e6
  obtain ⟨v, hv⟩ : ∃ v, v = coef q c i j • P j + (coef q c i k - 1) • P k := ⟨_, rfl⟩
  -- the heights in the view
  have ev : ∀ a : ℝ³, ⟪a, v⟫ = ⟪a, P j⟫ - (1 - coef q c i k) * ⟪a, P k⟫ := fun a => by
    rw [hv, e1, one_smul, inner_add_right, real_inner_smul_right]; ring
  have Dk : 0 < ⟪P k, P k⟫ := real_inner_self_pos.2 (ne_zero hp S.c_pos hs hC hP k)
  have h0 : 0 ≤ ⟪P i, v⟫ := by rw [ev]; linarith
  have h2 : 0 < ⟪P k, v⟫ := by
    rw [ev, real_inner_comm (P j)]; linarith [mul_pos pik Dk]
  have h1 : ⟪P k, v⟫ ≤ ⟪P j, v⟫ := by
    have a := real_inner_self_nonneg (x := P j - P k)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (P j) (P k)] at a
    rw [ev, ev, real_inner_comm (P j) (P k)]
    linarith [mul_nonneg pik.le (sub_nonneg.2 R1)]
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik 0 (coef q c i j) (coef q c i k - 1)
  have sr : ∑ l, r l = coef q c i k := by rw [sum_three hij hjk hik r, ri, rj, rk, e1]; ring
  have sr0 : 0 < ∑ l, r l := by rw [sr]; exact pik
  have E : ∀ F : Fin 3 → ℝ, ∑ l, F l * dir c r l =
      level c F j + (coef q c i k - 1) * level c F k := fun F => by
    rw [sum_dir, sum_three hij hjk hik fun l => level c F l * r l, ri, rj, rk, e1]; ring
  have hv' : (1 - ∑ m, c m) • v = ∑ l, dir c r l • p l := by
    rw [← dir_vec hs hC hP, sum_vec hij hjk hik fun l => r l • P l, ri, rj, rk, hv, zero_smul,
      zero_add]
  obtain ⟨zi, -, i2, i3⟩ := side_levels S hs hij hjk hik
  obtain ⟨zj, j1, -, j3⟩ := side_levels S hs hij.symm hik hjk
  obtain ⟨zk, k1, -, k3⟩ := side_levels S hs hik.symm hij hjk.symm
  have Ij : 0 ≤ level c (n i) j :=
    nonneg_of_mul_nonneg_right (by rw [i2]; exact mul_nonneg (sub_nonneg.2 e5) zi.le) pkj
  have Ik : level c (n i) k ≤ 0 :=
    nonpos_of_mul_nonpos_right (a := coef q c j k)
      (by rw [i3]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) zi.le) pjk
  have G0 : 0 < ∑ l, n i l * dir c r l ∨
      ∑ l, n i l * dir c r l = 0 ∧ ∑ m, n i m * q i m < 0 := by
    have a := mul_nonneg (sub_pos.2 e3).le (neg_nonneg.2 Ik)
    rcases Ij.lt_or_eq with b | b
    · left; rw [E]; linarith
    rcases Ik.lt_or_eq with d | d
    · left; rw [E]; linarith [mul_pos (sub_pos.2 e3) (neg_pos.2 d)]
    · exact .inr ⟨by rw [E, d, ← b]; ring, tie_face S hs hij hjk hik b.symm d⟩
  have G1 : 0 < ∑ l, n j l * dir c r l := by
    have Jk : level c (n j) k = 0 := by
      rw [e1, sub_self, zero_mul] at j3
      exact (mul_eq_zero.1 j3).resolve_left pik.ne'
    rw [E, j1, Jk, mul_zero, add_zero]; exact zj
  have G2 : ∑ l, n k l * dir c r l = 0 := by
    rw [e1, one_mul] at k3
    rw [E, k1, k3]; ring
  have Gm : 0 < ∑ l, h l * dir c r l := by
    have T := level_row S hij hjk hik (hh i).2
    rw [e1, one_mul] at T
    rw [E]; linarith [lt k]
  have di : dir c r i = c i * ∑ l, dir c r l := by rw [sum_dir_one, dir, ri]; ring
  have dj : c j * ∑ l, dir c r l < dir c r j := by
    rw [sum_dir_one, dir, rj]; linarith [mul_pos s0 pij]
  have dk : dir c r k < c k * ∑ l, dir c r l := by
    rw [sum_dir_one, dir, rk]; linarith [mul_pos s0 (sub_pos.2 e3)]
  have sd := sum_dir_one (c := c) r
  have di0 : 0 < dir c r i := by rw [di, sd]; exact mul_pos (S.c_pos i) sr0
  have dj0 : 0 < dir c r j := (mul_pos (S.c_pos j) (sr0.trans_eq sd.symm)).trans dj
  have K1 : ⟪P j, v⟫ < ⟪coef q c i j • P j + coef q c i k • P k, v⟫ := by
    rw [inner_two, e1, one_mul]; linarith [mul_pos pik h2]
  have K0 : ¬ ⟪coef q c j i • P i + coef q c j k • P k, v⟫ ≤ ⟪P i, v⟫ := fun a => by
    rw [inner_two] at a
    linarith [mul_nonneg (sub_nonneg.2 e2) h0, mul_pos pjk h2]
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
  have KT : ⟪P i, v⟫ ≤ ⟪C, v⟫ → ⟪C, v⟫ < ⟪P j, v⟫ := fun a => by
    by_contra! a'
    rw [sum_three hij hjk hik c] at s0
    have C0 := (h2.trans_le h1).trans_le a'
    linarith [mul_nonneg ci.le (sub_nonneg.2 a), mul_nonneg cj.le (sub_nonneg.2 a'),
      mul_nonneg ck.le (sub_nonneg.2 (h1.trans a')), mul_pos s0 C0]
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, N, ⟨x0, x1, x2⟩, ⟨x3, x4, x5⟩, ho, back, hM⟩ :=
    frame hp S hij hjk hik
  obtain ⟨m, M⟩ := hM h hh
  have eu : σ • ((1 - ∑ m, c m) • v) = (dir c r ∘ π) 0 • (x 0 - x 6) +
      (dir c r ∘ π) 1 • (x 1 - x 6) + (dir c r ∘ π) 2 • (x 2 - x 6) := by
    rw [hv', sum_vec hij hjk hik fun l => dir c r l • p l, x0, x1, x2]
    simp only [Function.comp]; module
  have val : ∀ (N : ℝ³) (F : Fin 3 → ℝ), ⟪N, x 0 - x 6⟫ = F (π 0) → ⟪N, x 1 - x 6⟫ = F (π 1) →
      ⟪N, x 2 - x 6⟫ = F (π 2) → ⟪N, σ • ((1 - ∑ m, c m) • v)⟫ = ∑ l, F l * dir c r l :=
    fun N F e0 e1 e2 => by
      rw [eu, comb, e0, e1, e2, sum_three hij hjk hik fun l => F l * dir c r l]
      simp only [Function.comp]; ring
  have sd' : (dir c r ∘ π) 0 + (dir c r ∘ π) 1 + (dir c r ∘ π) 2 = ∑ l, dir c r l :=
    (sum_three hij hjk hik (dir c r)).symm
  -- the heights from the tip
  have ht : ∀ a a' : ℝ³, a + C = a' →
      ⟪σ • a, σ • ((1 - ∑ m, c m) • v)⟫ = (1 - ∑ m, c m) * (⟪a', v⟫ - ⟪C, v⟫) := fun a a' e => by
    rw [scale_inner hσ, real_inner_smul_right, ← e, inner_add_left]; ring
  have y0 := ht _ _ (hP (π 0)).symm
  have y1 := ht _ _ (hP (π 1)).symm
  have y3 := ht _ _ (chart S hs hC hP hij hjk hik)
  have y4 := ht _ _ (chart S hs hC hP hij.symm hik hjk)
  have face : ⟪g 0, x 3 - x 6⟫ = ∑ m, n (π 0) m * q (π 0) m := by
    rw [M.solid.a0, comb, (M.gn 0).1, (M.gn 0).2.1, (M.gn 0).2.2,
      sum_three hij hjk hik fun m => n (π 0) m * q (π 0) m]
    ring
  have o0 : 0 < ⟪g 0, σ • ((1 - ∑ m, c m) • v)⟫ ∨
      ⟪g 0, σ • ((1 - ∑ m, c m) • v)⟫ = 0 ∧ ⟪g 0, x 3 - x 6⟫ < 0 := by
    rw [val _ (n (π 0)) (M.gn 0).1 (M.gn 0).2.1 (M.gn 0).2.2, face]; exact G0
  have o1 : ⟪x 1 - x 6, σ • ((1 - ∑ m, c m) • v)⟫ < ⟪x 3 - x 6, σ • ((1 - ∑ m, c m) • v)⟫ := by
    rw [x1, x3, y1, y3]; exact mul_lt_mul_of_pos_left (by linarith) s0
  have o3 : ⟪x 4 - x 6, σ • ((1 - ∑ m, c m) • v)⟫ ≤ ⟪x 0 - x 6, σ • ((1 - ∑ m, c m) • v)⟫ →
      ⟪x 0 - x 6, σ • ((1 - ∑ m, c m) • v)⟫ < ⟪x 1 - x 6, σ • ((1 - ∑ m, c m) • v)⟫ ∧
      ⟪x 0 - x 6, σ • ((1 - ∑ m, c m) • v)⟫ < 0 := by
    rw [x0, x1, x4, y0, y1, y4]; intro a
    exact absurd (show _ ≤ ⟪P (π 0), v⟫ by linarith [le_of_mul_le_mul_left a s0]) K0
  have oT : ⟪x 0 - x 6, σ • ((1 - ∑ m, c m) • v)⟫ ≤ 0 → 0 < ⟪x 1 - x 6, σ • ((1 - ∑ m, c m) • v)⟫ :=
      by
    rw [x0, x1, y0, y1]; intro a
    exact mul_pos s0 (sub_pos.2 (KT (by linarith [nonpos_of_mul_nonpos_right a s0])))
  have model := model_tie M eu di0 dj0 (by rw [sd']; exact di) (by rw [sd']; exact dj)
    (by rw [sd']; exact dk) o0
    (by rw [val _ (n (π 1)) (M.gn 1).1 (M.gn 1).2.1 (M.gn 1).2.2]; exact G1)
    (by rw [val _ (n (π 2)) (M.gn 2).1 (M.gn 2).2.1 (M.gn 2).2.2]; exact G2)
    (by rw [val m h M.mn.1 M.mn.2.1 M.mn.2.2]; exact Gm) o1 o3 oT
  refine ⟨back model.1, fun low => hN (ho (model.2 ?_))⟩
  obtain ⟨⟨-, -⟩, ⟨-, -⟩, t5, t6⟩ := M.solid.tip
  have dk' : 0 < dir c r (π 2) := by
    rw [dir, rk, sr]; linarith
  rw [eu, comb, t5, t6, M.solid.nt2]
  simp only [Function.comp]; linarith

/-- **A reciprocal pair with a tie**, for all orders of the indices and all lengths and angles, also
for lower tips. -/
theorem tie (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (e1 : coef q c i j = 1) (e2 : 1 ≤ coef q c j i) (e3 : coef q c i k < 1)
    (e4 : coef q c j k ≤ 1) (e5 : coef q c k i ≤ 1)
    (e7 : coef q c k i * (1 - coef q c j k) ≤ coef q c j i * (1 - coef q c k j)) :
    IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra H
  exact H (tie_main hp S hij hjk hik e1 e2 e3 e4 e5 e7 fun h => H h.self).1

/-- More points can be added if the tip is high enough toward `P k`. -/
theorem tie_every (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (e1 : coef q c i j = 1) (e2 : 1 ≤ coef q c j i) (e3 : coef q c i k < 1)
    (e4 : coef q c j k ≤ 1) (e5 : coef q c k i ≤ 1)
    (e7 : coef q c k i * (1 - coef q c j k) ≤ coef q c j i * (1 - coef q c k j))
    (low : (1 - ∑ m, c m) * (1 - coef q c i k) < c k * coef q c i k) : Every p q := by
  by_contra hN
  exact (tie_main hp S hij hjk hik e1 e2 e3 e4 e5 e7 hN).2 low

theorem _root_.MinimalityExtra.sixVerticesWithAReciprocalPairWithATieAreLocallyRupert :
    SixVerticesWithAReciprocalPairWithATieAreLocallyRupert := by
  intro P b g c hP h0 hcl hc hs e1 e2 e3 e4 e5 e7
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := rows_six (b := b) (g := g)
  have e := fun l m => coef_tipRows (b := b) (g := g) (c := c) hs.ne l m
  refine of_tip hs.ne (tie (i := 0) (j := 1) (k := 2) (independent hP hs.ne)
    (shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) hcl hc hs))
    (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [e, r01]; exact e1
  · rw [e, r10]; exact e2
  · rw [e, r02]; exact e3
  · rw [e, r12]; exact e4
  · rw [e, r20]; exact e5
  · rw [e, e, e, e, r20, r12, r10, r21]; exact e7

/-! ## An example -/

/-- The hypotheses can be satisfied: `e j i = 2` and `e j k = 1`. -/
theorem tie_example {P : Fin 3 → ℝ³} (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l =>
      (![1, 1, 3 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![1 / 2, 2, 3 / 4] : Fin 3 → ℝ) l • P (l + 2))
      ∪ {∑ l, (1 / 4 : ℝ) • P l}) := by
  refine sixVerticesWithAReciprocalPairWithATieAreLocallyRupert P _ _ (fun _ => 1 / 4) hP
    (fun l => ?_) (fun l => ?_) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three])
    rfl ?_ ?_ ?_ ?_ ?_
  · fin_cases l <;> norm_num
  · fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  all_goals norm_num [Matrix.cons_val]

end MinimalityExtra.ReciprocalPairWithATie
