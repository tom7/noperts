module

public import MinimalityExtra.LargeEntry
public import MinimalityExtra.CappedOctahedron.Statements2

/-!
# Three coefficients larger than one, in a cycle

The solid is `tipAndTwoTriangles p q`. In the middle part `i`, `j`, `k` are three different indices, and the large coefficients are `q i j`, `q j k`, `q k i`. `A l` is `∑ m, q l m • p m`, and `R l` is `∑ m, q l m - 1`.

- `cycle_view`: a view with the outline `p i`, `p k`, `A i`, `A k`. It depends only on the coefficients, not on lengths or angles.
- `cycle_heights`: the heights of these four corners, if no angle at the tip is obtuse and the solid is not locally Rupert.
- `edge_between`: a view between the edge from `p j` to `p k` and the edge from the tip to `p k`, with the tip as a corner. `cycle_edge`: the same for right angles and large coefficients in a cycle.

The three views for the edges of the triangle `A i`, `A j`, `A k` are combined in `MinimalityExtra.LargeCycleWeights`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LargeCycle

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry

variable {x : Fin 7 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} {p : Fin 3 → ℝ³} {u v m : ℝ³} {c h r : Fin 3 → ℝ} {i j k : Fin 3} {y s : ℝ}

/-! ## The view -/

/-- The value of a plane at the view, from the coefficients of `A i`. -/
theorem row_value (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (F : Fin 3 → ℝ) (y : ℝ) :
    (∑ m, q i m - 1) * (F i * c i + F j * y + F k * (1 - c i - y)) = ∑ m, F m * q i m - F j * (q i j - y * (∑ m, q i m - 1)) + F k * (q i j - 1 - y * (∑ m, q i m - 1)) := by
  have d := S.diag i
  have e : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  rw [sum_three hij hjk hik fun m => F m * q i m]
  rw [e] at d ⊢
  linear_combination (F i - F k) * d

/-- The signs of the numbers of the face `p i`, `A j`, `A k`. -/
theorem face_signs (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (small : q j i ≤ 1) (large : 1 < q k i) : n i j < 0 ∧ 0 < n i k := by
  have M := sub_pos.2 (minor S hjk)
  have e1 := (S.face i j hij).2
  have e2 := (S.face i k hik).2
  rw [sum_three hij hjk hik fun m => n i m * q j m, S.one] at e1
  rw [sum_three hij hjk hik fun m => n i m * q k m, S.one] at e2
  have a1 := mul_nonneg (sub_nonneg.2 small) (S.pos k k).le
  have a2 := mul_nonneg (sub_nonneg.2 small) (S.pos k j).le
  have b1 := mul_pos (sub_pos.2 large) (S.pos j k)
  have b2 := mul_pos (sub_pos.2 large) (S.pos j j)
  constructor
  · refine neg_of_mul_neg_right (a := q j k * q k j - q j j * q k k) ?_ M.le
    have : (q j k * q k j - q j j * q k k) * n i j = -((1 - q j i) * q k k + (q k i - 1) * q j k) := by linear_combination q j k * e2 - q k k * e1
    rw [this]; linarith
  · refine pos_of_mul_pos_right (a := q j k * q k j - q j j * q k k) ?_ M.le
    have : (q j k * q k j - q j j * q k k) * n i k = (1 - q j i) * q k j + (q k i - 1) * q j j := by linear_combination q k j * e1 - q j j * e2
    rw [this]; linarith

/-- **A view with the outline `p i`, `p k`, `A i`, `A k`.** The direction is `c i • p i + y • p j + (1 - c i - y) • p k`, where `y` is the smaller one of `c j` and `(q i j - 1) / R i`. The conditions are about the coefficients only. -/
theorem cycle_view (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hs : c i + c j + c k ≤ 1) (small : q j i - 1 ≤ c i * (∑ m, q j m - 1)) (y0 : 0 ≤ y) (y1 : y ≤ c j)
    (y2 : y * (∑ m, q i m - 1) ≤ q i j - 1) (tie : y = c j ∨ y * (∑ m, q i m - 1) = q i j - 1 ∧ n i j ≤ n i k) (ri : r i = c i) (rj : r j = y) (rk : r k = 1 - c i - y) : View n c h j i k r := by
  have Ri := Shape.R_pos S i
  have Rj := Shape.R_pos S j
  have E : ∀ F : Fin 3 → ℝ, ∑ l, F l * r l = F i * c i + F j * y + F k * (1 - c i - y) := fun F => by rw [sum_three hij hjk hik fun l => F l * r l, ri, rj, rk]
  have s1 : ∑ l, r l = 1 := by rw [sum_three hij hjk hik r, ri, rj, rk]; ring
  have vj := row_value S hij hjk hik (n j) y
  have vk := row_value S hij hjk hik (n k) y
  have vh := row_value S hij hjk hik h y
  rw [(S.face j i hij.symm).2, S.one] at vj
  rw [(S.face k i hik.symm).2, S.one] at vk
  rw [(hh i).2] at vh
  have ej : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have dj := S.diag j
  have off := S.off i j hij
  refine ⟨by rw [rj]; exact y0, by rw [s1, rj]; linarith, by rw [s1, ri]; linarith, by rw [s1, rk]; linarith, ?_, ?_, ?_, ?_⟩
  · rw [E, S.one]
    refine nonpos_of_mul_nonpos_right (a := ∑ m, q i m - 1) ?_ Ri
    rw [vj]
    linarith [mul_nonneg (sub_nonneg.2 y2) (sub_pos.2 (S.face j k hjk).1).le]
  · have k1 : 0 ≤ n i i * c i + n i j * c j + n i k * (1 - c i - c j) := by
      have := plane_value S hij hjk hik (S.face i j hij).2
      refine nonneg_of_mul_nonneg_left (b := ∑ m, q j m - 1) ?_ Rj
      have e : (n i i * c i + n i j * c j + n i k * (1 - c i - c j)) * (∑ m, q j m - 1) = (1 - n i k) * (1 - (q j i - 1 - c i * (∑ m, q j m - 1)) - 1) := by
        rw [S.one] at this ⊢; rw [ej] at dj this ⊢; linear_combination this + (1 - n i k) * dj
      rw [e]; exact mul_nonneg (sub_pos.2 (S.face i k hik).1).le (by linarith)
    have k2 : 0 ≤ (c j - y) * (n i k - n i j) := by
      rcases tie with e | ⟨-, e⟩
      · rw [e, sub_self, zero_mul]
      · exact mul_nonneg (sub_nonneg.2 y1) (sub_nonneg.2 e)
    rw [E]; linarith
  · rw [E, S.one]
    refine (pos_of_mul_pos_right (a := ∑ m, q i m - 1) ?_ Ri.le).le
    rw [vk]
    linarith [mul_nonneg (sub_nonneg.2 y2) (sub_pos.2 (S.face k j hjk.symm).1).le, (S.face k j hjk.symm).1]
  · rw [E]
    rcases tie with e | ⟨e, -⟩
    · have := plane_value S hij hjk hik (hh j).2
      refine pos_of_mul_pos_right (a := ∑ m, q j m - 1) ?_ Rj.le
      have e' : q j k - (1 - c i - c j) * (∑ m, q j m - 1) = 1 - (q j i - c i * (∑ m, q j m - 1)) := by rw [ej] at dj ⊢; linear_combination dj
      rw [e, show h i * c i + h j * c j + h k * (1 - c i - c j) = c i * h i + c j * h j + (1 - c i - c j) * h k by ring, this, e']
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 (hh i).1) (sub_pos.2 off)) (mul_nonneg (sub_pos.2 (hh k).1).le (by linarith))
    · refine pos_of_mul_pos_right (a := ∑ m, q i m - 1) ?_ Ri.le
      rw [vh, e]; linarith [(hh j).1]

/-- **The outline exists.** For any view as in `LargeCoordinates.View`, there are views as close to it as we like with the outline `x 1`, `x 2`, `x 4`, `x 5`. With `cycle_view` this is a view of `p i`, `p k`, `A i`, `A k`. -/
theorem view_outline (V : View n c h 0 1 2 r) (M : Model x q n c h t f g m) (r0 : 0 < r 0) (hu : u = r 0 • (x 0 - x 6) + r 1 • (x 1 - x 6) + r 2 • (x 2 - x 6)) :
    ∃ w, ∀ᶠ s : ℝ in 𝓝[>] 0, HasOutline (k := 3) x (u + s • w) ![1, 2, 4, 5] := by
  obtain ⟨w, s1, s2, s3, s4, -⟩ := V.outlines M hu
  refine ⟨w, ?_⟩
  filter_upwards [side_near s1, side_near s2, side_near s3, side_near (s4 r0)] with s a1 a2 a3 a4
  refine outline_of_sides (k := 1) fun l => ?_
  fin_cases l
  exacts [a4, a1, a2, a3]

/-! ## The heights -/

/-- A sum of products that are not negative. -/
theorem inner_pos (ha : ∀ l m, 0 ≤ ⟪p l, p m⟫) (pk : 0 < ⟪p k, p k⟫) {a b e a' b' e' : ℝ} (h1 : 0 ≤ a) (h2 : 0 ≤ b) (h3 : 0 < e) (h1' : 0 ≤ a') (h2' : 0 ≤ b') (h3' : 0 < e') :
    0 < ⟪a • p i + b • p j + e • p k, a' • p i + b' • p j + e' • p k⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have P : ∀ {s t : ℝ} (l m : Fin 3), 0 ≤ s → 0 ≤ t → 0 ≤ s * (t * ⟪p l, p m⟫) := fun l m hs ht => mul_nonneg hs (mul_nonneg ht (ha l m))
  linarith [P i i h1 h1', P i j h1 h2', P i k h1 h3'.le, P j i h2 h1', P j j h2 h2', P j k h2 h3'.le, P k i h3.le h1', P k j h3.le h2', mul_pos h3 (mul_pos h3' pk),
    P i i h1' h1, P i j h2' h1, P i k h3'.le h1, P j i h1' h2, P j j h2' h2, P j k h3'.le h2, P k i h1' h3.le, P k j h2' h3.le, mul_pos h3' (mul_pos h3 pk)]

/-- **The heights at a view with the outline `p i`, `p k`, `A i`, `A k`**, if no angle at the tip is obtuse. `A k` is always higher than `p i`. So the diagonal from `p k` to `A k` is the higher one. -/
theorem cycle_heights (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (ha : ∀ l m, 0 ≤ ⟪p l, p m⟫) (hN : ¬ Every p q) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (large : 1 ≤ q k i)
    (small : q j i - 1 ≤ c i * (∑ m, q j m - 1)) (y0 : 0 < y) (y1 : y ≤ c j) (y2 : y * (∑ m, q i m - 1) ≤ q i j - 1) (tie : y = c j ∨ y * (∑ m, q i m - 1) = q i j - 1 ∧ n i j ≤ n i k)
    (hv : v = c i • p i + y • p j + (1 - c i - y) • p k) :
    ⟪p i, v⟫ < ⟪∑ m, q k m • p m, v⟫ ∧ ⟪p i, v⟫ ≤ ⟪p k, v⟫ ∧ ⟪∑ m, q i m • p m, v⟫ ≤ ⟪p k, v⟫ ∧ ⟪∑ m, q i m • p m, v⟫ ≤ ⟪∑ m, q k m • p m, v⟫ := by
  have hs := sum_le hp S hij hjk hik hN
  have ck := S.c_pos k
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik (c i) y (1 - c i - y)
  have V := cycle_view S hh hij hjk hik hs small y0.le y1 y2 tie ri rj rk
  have hv' : v = ∑ l, r l • p l := by rw [hv, sum_vec hij hjk hik fun l => r l • p l, ri, rj, rk]
  have up : ⟪p i, v⟫ < ⟪∑ m, q k m • p m, v⟫ := by
    have e : ∑ m, q k m • p m - p i = (q k i - 1) • p i + q k j • p j + q k k • p k := by rw [sum_vec hij hjk hik fun m => q k m • p m]; module
    rw [← sub_pos, ← inner_sub_left, e, hv]
    exact inner_pos ha (real_inner_self_pos.2 (hp.ne_zero k)) (sub_nonneg.2 large) (S.pos k j).le (S.pos k k) (S.c_pos i).le y0.le (by linarith)
  obtain ⟨k1, k2⟩ := view_row hp S hh hij.symm hik hjk hN V (by rw [rj]; exact y0) hv'
  rcases le_total (q k j * (q i k + q i i - 1)) (q i j * (q k k + q k i - 1)) with D | D
  · obtain ⟨⟨a, b⟩, -, d⟩ := k1 D
    exact ⟨up, a, b, d⟩
  · exact absurd up (k2 D).1.2.not_gt

/-! ## The order of the indices -/

section Order

variable {π : Equiv.Perm (Fin 3)}

theorem ne_succ (π : Equiv.Perm (Fin 3)) (l : Fin 3) : π (l + 1) ≠ π (l + 2) ∧ π (l + 2) ≠ π l ∧ π (l + 1) ≠ π l := by
  refine ⟨π.injective.ne ?_, π.injective.ne ?_, π.injective.ne ?_⟩ <;> revert l <;> decide

theorem succ_succ (l : Fin 3) : l + 1 + 1 = l + 2 := by revert l; decide

theorem succ_two (l : Fin 3) : l + 2 + 1 = l := by revert l; decide

theorem sum_perm (π : Equiv.Perm (Fin 3)) (F : Fin 3 → ℝ) : ∑ l, F l = F (π 0) + F (π 1) + F (π 2) := by
  rw [← Equiv.sum_comp π, Fin.sum_univ_three]

/-- The coordinate of the view, if a coefficient can be close to one. -/
noncomputable def coord (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (i j : Fin 3) : ℝ := min (c j) ((q i j - 1) / (∑ m, q i m - 1))

end Order

/-! ## A view with the tip as a corner -/

/-- The outline is `x 6`, `x 0`, `x 4`, `x 3`, `x 2`. For `s = 1` this is `LargeEntry.model_edge`. -/
theorem model_between (M : Model x q n c h t f g m) (s0 : 0 < s) (s1 : s ≤ 1) (c1 : c 0 < 1) (c2 : c 1 < 1) (hn : s * n 0 2 < n 0 1) (hg : n 2 1 < s) (hH : s * h 2 < h 1) (hu : u = s • (x 2 - x 6) - (x 1 - x 6)) (p1 : 0 < ⟪x 2 - x 6, u⟫)
    (p2 : ⟪x 0 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) (p3 : ⟪x 4 - x 6, u⟫ < ⟪x 3 - x 6, u⟫ ∨ ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨H, S, hD, hm, -, gn, ⟨f0, f1, -⟩, m0, m1, m2⟩ := M
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5, t6⟩ := H.tip
  have hu' : ∀ N : ℝ³, ⟪N, u⟫ = s * ⟪N, x 2 - x 6⟫ - ⟪N, x 1 - x 6⟫ := fun N => by rw [hu, inner_sub_right N (s • (x 2 - x 6)), real_inner_smul_right]
  have hu0 : u ≠ 0 := fun h => by rw [h, inner_zero_right] at p1; exact lt_irrefl _ p1
  have T0 : ⟪t 0, u⟫ < 0 ∨ ⟪t 0, u⟫ = 0 ∧ ⟪t 0, x 0 - x 6⟫ < 0 := .inr ⟨by rw [hu', t1, t2]; ring, by rw [H.nt0]; norm_num⟩
  have F0 : ⟪f 0, u⟫ < 0 ∨ ⟪f 0, u⟫ = 0 ∧ ⟪f 0, x 0 - x 6⟫ < 0 := by
    have e : ⟪f 0, u⟫ = s - 1 := by rw [hu', a1, H.nf0, mul_one]
    refine lex_neg (by rw [e]; linarith) ?_
    rw [f0]; have : 1 < 1 / c 0 := by rw [lt_div_iff₀ (S.c_pos 0)]; linarith
    linarith
  have T1 : 0 < ⟪t 1, u⟫ := by rw [hu', t4, H.nt1]; norm_num
  have T2 : ⟪t 2, u⟫ < 0 := by rw [hu', t6, H.nt2]; linarith
  have F1 : 0 < ⟪f 1, u⟫ := by
    have c1' : 1 < 1 / c 1 := by rw [lt_div_iff₀ (S.c_pos 1)]; linarith
    rw [hu', H.nf1, f1]; linarith
  have G0 : ⟪g 0, u⟫ < 0 := by rw [hu', (gn 0).2.1, (gn 0).2.2]; linarith
  have G2 : 0 < ⟪g 2, u⟫ := by rw [hu', (gn 2).2.1, (gn 2).2.2, S.one]; linarith
  have M0 : ⟪m, u⟫ < 0 := by rw [hu', m1, m2]; linarith
  obtain ⟨-, -, m32, -, -, -, -, m26⟩ := H.sides hD u (x 0 - x 6)
  obtain ⟨-, -, -, -, -, m40, -⟩ := H.sides hD (-u) (-(x 0 - x 6))
  obtain ⟨-, -, -, m60⟩ := H.sides' hD u (x 0 - x 6)
  obtain ⟨-, -, -, m43⟩ := H.top_sides hD hm u (x 0 - x 6)
  have s04 : Side x u (x 0 - x 6) 0 4 := side_rev (m40 (.inl (by rw [inner_neg_right]; linarith)) (.inl (by rw [inner_neg_right]; linarith)))
  refine unimodal5 H.injective hu0 6 0 4 3 2 (by decide) (m60 (.inl T1) (.inl T2)) s04 (m43 (.inl G2) (.inl M0)) (m32 (.inl G2) F0) (m26 (.inl T1) T0) (by rw [sub_self, inner_zero_left]; exact p1) (fun _ a => not_lt.2 a p2) fun a b => ?_
  exact p3.elim (not_lt.2 a) (not_lt.2 b)

/-- **Unimodal at a view between two edges at `p j`**, for all orders of the indices. No condition on angles or lengths is needed, only the heights. The outline is the tip, `p i`, `A j`, `A i`, `p k`. -/
theorem edge_between (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s0 : 0 < s) (s1 : s ≤ 1) (hn : s * n i k < n i j) (hg : n k j < s) (hH : s * h k < h j)
    (hu : u = s • p k - p j) (p1 : 0 < ⟪p k, u⟫) (p2 : ⟪p i, u⟫ < ⟪∑ m, q j m • p m, u⟫) (p3 : ⟪∑ m, q j m • p m, u⟫ < ⟪∑ m, q i m • p m, u⟫ ∨ ⟪p k, u⟫ < ⟪∑ m, q i m • p m, u⟫) :
    IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hN
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have cj := S.c_pos j
  have ck := S.c_pos k
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, N, ⟨x0, x1, x2⟩, ⟨x3, x4, x5⟩, -, ho, hM⟩ := frame hp S hij hjk hik
  obtain ⟨m, M⟩ := hM h hh
  refine hN (ho (model_between M (u := σ • u) s0 s1 (by change c (π 0) < 1; linarith) (by change c (π 1) < 1; linarith [S.c_pos (π 0)]) hn hg hH (by rw [hu, x1, x2, smul_sub, smul_comm]) ?_ ?_ ?_))
  · rw [x2, scale_inner hσ]; exact p1
  · rw [x0, x4, scale_inner hσ, scale_inner hσ]; exact p2
  · rw [x2, x3, x4, scale_inner hσ, scale_inner hσ, scale_inner hσ]; exact p3

/-- A number slightly smaller than one. -/
theorem below_one {a b a' b' e : ℝ} (h1 : b < a) (h2 : b' < a') (e1 : e < 1) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ e < s ∧ b < s * a ∧ b' < s * a' := by
  obtain ⟨t, t1, t2, t3, t4, t0⟩ := ((near_pos (-1) one_pos).and ((near_pos (-1) (sub_pos.2 e1)).and ((near_pos (-a) (sub_pos.2 h1)).and ((near_pos (-a') (sub_pos.2 h2)).and self_mem_nhdsWithin)))).exists
  have t0 : 0 < t := t0
  exact ⟨1 - t, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **The view with the tip as a corner**, for right angles at the tip. The heights go down from the tip over `p i` and `A k` to `A i`, seen from the other side. -/
theorem cycle_edge (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l1 : 1 < q k i) (l2 : 1 < q i j)
    (s1 : q j i ≤ 1) (s2 : q k j ≤ 1) (hH : h j ≤ h k) (a : q k k * ⟪p k, p k⟫ < q k j * ⟪p j, p j⟫) (b : (q i k - q k k) * ⟪p k, p k⟫ < (q i j - q k j) * ⟪p j, p j⟫) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  obtain ⟨n1, n2⟩ := face_signs S hij hjk hik s1 l1
  have n3 := (face_signs S hjk hik.symm hij.symm s2 l2).1
  obtain ⟨s, s0, s1, hs, ha, hb⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * h j < h k ∧ q k k * ⟪p k, p k⟫ < s * (q k j * ⟪p j, p j⟫) ∧ (q i k - q k k) * ⟪p k, p k⟫ < s * ((q i j - q k j) * ⟪p j, p j⟫) := by
    rcases hH.lt_or_eq with e | e
    · exact ⟨1, one_pos, le_rfl, by linarith, by linarith, by linarith⟩
    · obtain ⟨s, s0, s1, -, ha, hb⟩ := below_one a b zero_lt_one
      have pos : 0 < h j := by
        have := (hh j).2
        rw [sum_three hij hjk hik fun m => h m * q j m, ← e] at this
        have k0 := S.pos j i
        refine pos_of_mul_pos_left (b := q j j + q j k) ?_ (add_pos (S.pos j j) (S.pos j k)).le
        have k1 := mul_lt_mul_of_pos_right (hh i).1 k0
        linarith
      exact ⟨s, s0, s1.le, by rw [← e]; exact mul_lt_of_lt_one_left pos s1, ha, hb⟩
  obtain ⟨u, hu⟩ : ∃ u, u = s • p j - p k := ⟨_, rfl⟩
  have hu' : u = (0 : ℝ) • p i + s • p j + (-1 : ℝ) • p k := by rw [hu]; module
  obtain ⟨e1, e2, e3⟩ := right_three hr hij hjk hik 0 s (-1)
  rw [← hu'] at e1 e2 e3
  have A : ∀ l, ⟪∑ m, q l m • p m, u⟫ = q l j * (s * ⟪p j, p j⟫) + q l k * (-1 * ⟪p k, p k⟫) := fun l => by
    rw [sum_vec hij hjk hik fun m => q l m • p m, comb', e1, e2, e3]; ring
  refine edge_between hp S hh hik hjk.symm hij s0 s1 ((mul_neg_of_pos_of_neg s0 n1).trans n2) (n3.trans s0) hs hu (by rw [e2]; exact mul_pos s0 Wj) (by rw [e1, A]; linarith) (.inl ?_)
  rw [A, A]; linarith

/-! ## Right angles, and two examples -/

/-- The heights of the ends of the edge from `A k` to `A i`, for right angles. -/
theorem right_heights (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l l' : Fin 3) : ⟪∑ m, q l m • p m - ∑ m, q l' m • p m, p k⟫ = ⟪p k, p k⟫ * (q l k - q l' k) := by
  rw [inner_sub_left, sum_vec hij hjk hik fun m => q l m • p m, sum_vec hij hjk hik fun m => q l' m • p m, comb', comb', hr i k hik, hr j k hjk]; ring

theorem nonobtuse (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (l m : Fin 3) : 0 ≤ ⟪p l, p m⟫ := by
  by_cases e : l = m
  · rw [e]; exact real_inner_self_nonneg
  · exact (hr l m e).ge

/-- Three rows without a symmetry. -/
noncomputable def threeRows : Fin 3 → Fin 3 → ℝ := ![![1 / 4, 5 / 4, 1 / 2], ![3 / 4, 1 / 4, 7 / 4], ![2, 1 / 2, 3 / 4]]

theorem threeRows_faces : HasFacesAroundTheTip threeRows ![![1, -(31 / 11), 6 / 11], ![7 / 13, 1, -(10 / 13)], ![-(17 / 14), 9 / 14, 1]] ![1 / 4, 1 / 7, 1 / 3] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> first
  | (intro l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [threeRows, Fin.sum_univ_three])
  | (intro l; fin_cases i <;> fin_cases l <;> norm_num [threeRows])
  | (fin_cases i <;> norm_num [threeRows, Fin.sum_univ_three])

theorem threeRows_top (l : Fin 3) : (![1 / 5, 3 / 5, 2 / 5] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![1 / 5, 3 / 5, 2 / 5] : Fin 3 → ℝ) m * threeRows l m = 1 := by
  fin_cases l <;> norm_num [threeRows, Fin.sum_univ_three]

/-- Three rows, where the last one has a coefficient close to one. -/
noncomputable def closeRows : Fin 3 → Fin 3 → ℝ := ![![1 / 4, 5 / 4, 1 / 4], ![1 / 2, 1 / 4, 5 / 4], ![3 / 2, 1, 1 / 2]]

theorem closeRows_faces : HasFacesAroundTheTip closeRows ![![1, -(7 / 9), 5 / 9], ![1 / 2, 1, -(3 / 2)], ![-(8 / 9), 7 / 9, 1]] ![1 / 3, 1 / 4, 1 / 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> first
  | (intro l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [closeRows, Fin.sum_univ_three])
  | (intro l; fin_cases i <;> fin_cases l <;> norm_num [closeRows])
  | (fin_cases i <;> norm_num [closeRows, Fin.sum_univ_three])

end MinimalityExtra.LargeCycle
