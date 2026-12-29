module

public import MinimalityExtra.TipGoesDown

@[expose] public section

/-!
# A row with two large coefficients

The solid is `tipAndTwoTriangles p q` with right angles at the tip, or the same solid with a lower tip. The coefficients `q j i` and `q j k` are at least `1`. Write `a l m` for `q l m / (∑ n, q l n - 1)`.

- `Low`: the solid with the lower tip `∑ l, t l • p l`. All signs of faces and all heights are in the coordinates of the old tip, where the angles are right. So one proof is enough for all tips.
- `steep`, `top_lt`, `chord`, `one_order`: inequalities for the coefficients.
- `mixed`: `a j k ≤ a i k` and `a k i ≤ a j i`. By `diagonal`, the comparison of `A j` and `p k` is enough.
- `inward`: `a i k < a j k` and `a k i < a j i`. The view is along the edge from `p i` to `A j`, and `diagonal` applies again.
- `outward`: `a j k < a i k` and `a j i < a k i`. The heights of the two points `q j j • p j` and `q j k • p k` decide: `base_edge` is the view along the edge from `p k` to `p j`. The other views are `edge_climb` and `ratio_view`.
- `full_row`: all cases, and all orders of the indices.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.FullLargeRow

open TipPiercing LargeCoordinates TipGoesDown

variable {p T F G : Fin 3 → ℝ³} {m u v : ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c h t r w : Fin 3 → ℝ} {x : Fin 7 → ℝ³} {i j k : Fin 3}

/-! ## A lower tip, in the coordinates of the old one -/

/-- The planes, the piercing numbers and the coordinates of a direction, for the lower tip `∑ l, t l • p l`. -/
noncomputable def nl (n : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) (i l : Fin 3) : ℝ := (n i l - ∑ m, n i m * t m) / (1 - ∑ m, n i m * t m)
@[inherit_doc nl] noncomputable def cl (c t : Fin 3 → ℝ) (i : Fin 3) : ℝ := (1 - ∑ m, t m) * c i + t i
@[inherit_doc nl] noncomputable def hl (h t : Fin 3 → ℝ) (i : Fin 3) : ℝ := (h i - ∑ m, h m * t m) / (1 - ∑ m, h m * t m)
@[inherit_doc nl] noncomputable def rl (r t : Fin 3 → ℝ) (l : Fin 3) : ℝ := r l + (∑ m, r m) / (1 - ∑ m, t m) * t l

theorem sum_rl (ht : ∑ m, t m < 1) (r : Fin 3 → ℝ) : ∑ l, rl r t l = (∑ m, r m) / (1 - ∑ m, t m) := by
  have E := (sub_pos.2 ht).ne'
  simp only [rl, sum_add_distrib, ← mul_sum]
  field_simp; ring

theorem affine (ht : ∑ m, t m < 1) (b r : Fin 3 → ℝ) (D : ℝ) : ∑ l, (b l - ∑ m, b m * t m) / D * rl r t l = (∑ l, b l * r l) / D := by
  obtain ⟨z, hz⟩ : ∃ z, z = (∑ m, r m) / (1 - ∑ m, t m) := ⟨_, rfl⟩
  have ez : z * (1 - ∑ m, t m) = ∑ m, r m := by rw [hz, div_mul_cancel₀ _ (sub_pos.2 ht).ne']
  simp only [rl, ← hz]
  simp only [Fin.sum_univ_three] at ez ⊢
  linear_combination (b 0 * t 0 + b 1 * t 1 + b 2 * t 2) / D * ez

theorem rl_nonneg (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1) (s : 0 ≤ ∑ m, r m) (l : Fin 3) : r l ≤ rl r t l :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg s (sub_pos.2 ht).le) (h0 l))

theorem cl_rl (ht : ∑ m, t m < 1) (r : Fin 3 → ℝ) (l : Fin 3) : cl c t l * ∑ m, rl r t m - rl r t l = c l * ∑ m, r m - r l := by
  have E := (sub_pos.2 ht).ne'
  rw [sum_rl ht, cl, rl]
  field_simp; ring

/-- The conditions for a view remain true. -/
theorem view_low (V : View n c h i j k r) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    View (nl n t) (cl c t) (hl h t) i j k (rl r t) := by
  have s := V.sum_pos S.c_pos hij hjk hik
  have N : ∀ i, 0 < 1 - ∑ m, n i m * t m := fun i => sub_pos.2 (weight_lt h0 ht fun l => by
    by_cases e : i = l
    · rw [← e, S.one]
    · exact (S.face i l e).1.le)
  have N' := sub_pos.2 (weight_lt h0 ht fun l => (hh l).1.le)
  constructor
  · exact V.n0.trans (rl_nonneg h0 ht s.le i)
  · linarith [cl_rl (c := c) ht r i, V.m0]
  · linarith [cl_rl (c := c) ht r j, V.m1]
  · linarith [cl_rl (c := c) ht r k, V.m2]
  · exact (affine ht (n i) r _).trans_le (div_nonpos_of_nonpos_of_nonneg V.g0 (N i).le)
  · exact (div_nonneg V.g1 (N j).le).trans_eq (affine ht (n j) r _).symm
  · exact (div_nonneg V.g2 (N k).le).trans_eq (affine ht (n k) r _).symm
  · exact (div_pos V.top N').trans_eq (affine ht h r _).symm

/-- The solid `x` with the lower tip `x 6`. The vectors `p` go from the old tip, where the angles are right, and `q`, `n`, `c`, `h` belong to the old tip. -/
structure Low (p : Fin 3 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c h t : Fin 3 → ℝ) (x : Fin 7 → ℝ³) (T F G : Fin 3 → ℝ³) (m : ℝ³) : Prop where
  M : Model x (low q t) (nl n t) (cl c t) (hl h t) T F G m
  S : Shape q n c
  hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1
  hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0
  W : ∀ l, 0 < ⟪p l, p l⟫
  h0 : ∀ l, 0 ≤ t l
  ht : ∑ m, t m < 1
  e0 : x 0 - x 6 = p 0 - ∑ l, t l • p l
  e1 : x 1 - x 6 = p 1 - ∑ l, t l • p l
  e2 : x 2 - x 6 = p 2 - ∑ l, t l • p l

namespace Low

variable (L : Low p q n c h t x T F G m)
include L

theorem dir (r : Fin 3 → ℝ) : ∑ l, r l • p l = rl r t 0 • (x 0 - x 6) + rl r t 1 • (x 1 - x 6) + rl r t 2 • (x 2 - x 6) := by
  have e := from_tip (p := p) (t := t) (rl r t)
  rw [sum_rl L.ht, Fin.sum_univ_three] at e
  rw [L.e0, L.e1, L.e2, e]
  simp only [rl, add_smul, sum_add_distrib, mul_smul, ← smul_sum]
  abel

theorem tn (r : Fin 3 → ℝ) (l : Fin 3) : ⟪T l, ∑ l, r l • p l⟫ = -rl r t l := by
  have H := L.M.solid
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := H.tip
  rw [L.dir r, comb]
  fin_cases l
  · change _ * ⟪T 0, _⟫ + _ * ⟪T 0, _⟫ + _ * ⟪T 0, _⟫ = _
    rw [H.nt0, a1, a2]; simp
  · change _ * ⟪T 1, _⟫ + _ * ⟪T 1, _⟫ + _ * ⟪T 1, _⟫ = _
    rw [H.nt1, a3, a4]; simp
  · change _ * ⟪T 2, _⟫ + _ * ⟪T 2, _⟫ + _ * ⟪T 2, _⟫ = _
    rw [H.nt2, a5, a6]; simp

theorem fn (r : Fin 3 → ℝ) (l : Fin 3) : cl c t l * ⟪F l, ∑ l, r l • p l⟫ = c l * ∑ m, r m - r l := by
  have H := L.M.solid
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  obtain ⟨b1, b2, b3⟩ := L.M.fn
  have C := (L.M.shape.c_pos l).ne'
  rw [← cl_rl L.ht, L.dir r, comb, Fin.sum_univ_three (f := rl r t)]
  fin_cases l
  · change _ * (_ * ⟪F 0, _⟫ + _ * ⟪F 0, _⟫ + _ * ⟪F 0, _⟫) = _
    change cl c t 0 ≠ 0 at C
    rw [b1, H.nf0, a1]; simp only [Fin.zero_eta]; field_simp; ring
  · change _ * (_ * ⟪F 1, _⟫ + _ * ⟪F 1, _⟫ + _ * ⟪F 1, _⟫) = _
    change cl c t 1 ≠ 0 at C
    rw [b2, H.nf1, a2]; simp only [Fin.mk_one]; field_simp; ring
  · change _ * (_ * ⟪F 2, _⟫ + _ * ⟪F 2, _⟫ + _ * ⟪F 2, _⟫) = _
    change cl c t 2 ≠ 0 at C
    rw [b3, H.nf2, a3]; simp only [Fin.reduceFinMk]; field_simp; ring

theorem weight (i : Fin 3) : 0 < 1 - ∑ m, n i m * t m := sub_pos.2 (weight_lt L.h0 L.ht fun l => by
  by_cases e : i = l
  · rw [← e, L.S.one]
  · exact (L.S.face i l e).1.le)

theorem gn (r : Fin 3 → ℝ) (l : Fin 3) : (1 - ∑ m, n l m * t m) * ⟪G l, ∑ l, r l • p l⟫ = ∑ m, n l m * r m := by
  obtain ⟨b1, b2, b3⟩ := L.M.gn l
  have e := affine L.ht (n l) r (1 - ∑ m, n l m * t m)
  rw [Fin.sum_univ_three] at e
  rw [L.dir r, comb, b1, b2, b3]
  refine Eq.trans ?_ (mul_div_cancel₀ (∑ m, n l m * r m) (L.weight l).ne')
  rw [← e]; simp only [nl]; ring

theorem weight' : 0 < 1 - ∑ m, h m * t m := sub_pos.2 (weight_lt L.h0 L.ht fun l => (L.hh l).1.le)

theorem mn (r : Fin 3 → ℝ) : (1 - ∑ m, h m * t m) * ⟪m, ∑ l, r l • p l⟫ = ∑ m, h m * r m := by
  obtain ⟨b1, b2, b3⟩ := L.M.mn
  have e := affine L.ht h r (1 - ∑ m, h m * t m)
  rw [Fin.sum_univ_three] at e
  rw [L.dir r, comb, b1, b2, b3]
  refine Eq.trans ?_ (mul_div_cancel₀ (∑ m, h m * r m) L.weight'.ne')
  rw [← e]; simp only [hl]; ring

theorem height (r : Fin 3 → ℝ) (l : Fin 3) : ⟪p l, ∑ l, r l • p l⟫ = r l * ⟪p l, p l⟫ := by
  rw [inner_sum, Finset.sum_eq_single l (fun m _ hm => by rw [real_inner_smul_right, L.hr l m hm.symm, mul_zero]) (by simp), real_inner_smul_right]

/-- The heights of the vertices. -/
theorem hts (u : ℝ³) : ⟪x 0 - x 6, u⟫ = ⟪p 0, u⟫ - ⟪∑ l, t l • p l, u⟫ ∧ ⟪x 1 - x 6, u⟫ = ⟪p 1, u⟫ - ⟪∑ l, t l • p l, u⟫ ∧ ⟪x 2 - x 6, u⟫ = ⟪p 2, u⟫ - ⟪∑ l, t l • p l, u⟫ ∧
    ⟪x 3 - x 6, u⟫ = q 0 0 * ⟪p 0, u⟫ + q 0 1 * ⟪p 1, u⟫ + q 0 2 * ⟪p 2, u⟫ - ⟪∑ l, t l • p l, u⟫ ∧ ⟪x 4 - x 6, u⟫ = q 1 0 * ⟪p 0, u⟫ + q 1 1 * ⟪p 1, u⟫ + q 1 2 * ⟪p 2, u⟫ - ⟪∑ l, t l • p l, u⟫ ∧
    ⟪x 5 - x 6, u⟫ = q 2 0 * ⟪p 0, u⟫ + q 2 1 * ⟪p 1, u⟫ + q 2 2 * ⟪p 2, u⟫ - ⟪∑ l, t l • p l, u⟫ ∧ ⟪x 6 - x 6, u⟫ = 0 := by
  have H := L.M.solid
  have a : ∀ i, low q t i 0 • (x 0 - x 6) + low q t i 1 • (x 1 - x 6) + low q t i 2 • (x 2 - x 6) = q i 0 • p 0 + q i 1 • p 1 + q i 2 • p 2 - ∑ l, t l • p l := fun i => by
    have := from_tip_low (p := p) (q := q) L.ht i
    rwa [Fin.sum_univ_three, Fin.sum_univ_three (f := fun m => q i m • p m), ← L.e0, ← L.e1, ← L.e2] at this
  refine ⟨by rw [L.e0, inner_sub_left], by rw [L.e1, inner_sub_left], by rw [L.e2, inner_sub_left], ?_, ?_, ?_, by rw [sub_self, inner_zero_left]⟩
  · rw [H.a0, a, inner_sub_left, comb']
  · rw [H.a1, a, inner_sub_left, comb']
  · rw [H.a2, a, inner_sub_left, comb']

theorem ne_zero {l : Fin 3} (h : r l ≠ 0) : ∑ l, r l • p l ≠ 0 := fun e => by
  have := L.height r l
  rw [e, inner_zero_right] at this
  exact mul_ne_zero h (L.W l).ne' this.symm

end Low

/-! ## Signs -/

theorem pl {κ A A' B B' : ℝ} (hκ : 0 < κ) (e : κ * A = B) (e' : κ * A' = B') (h : 0 < B ∨ B = 0 ∧ 0 < B') : 0 < A ∨ A = 0 ∧ 0 < A' := by
  subst e e'
  exact h.imp (fun h => pos_of_mul_pos_right h hκ.le) fun h => ⟨(mul_eq_zero.1 h.1).resolve_left hκ.ne', pos_of_mul_pos_right h.2 hκ.le⟩

theorem mi {κ A A' B B' : ℝ} (hκ : 0 < κ) (e : κ * A = B) (e' : κ * A' = B') (h : B < 0 ∨ B = 0 ∧ B' < 0) : A < 0 ∨ A = 0 ∧ A' < 0 := by
  have := pl (A := -A) (A' := -A') (B := -B) (B' := -B') hκ (by linarith) (by linarith) (h.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
  exact this.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩

theorem near_lt {a b : ℝ³} (h : ⟪a, u⟫ < ⟪b, u⟫ ∨ ⟪a, u⟫ = ⟪b, u⟫ ∧ ⟪a, v⟫ < ⟪b, v⟫) : ∀ᶠ s : ℝ in 𝓝[>] 0, ⟪a, u + s • v⟫ < ⟪b, u + s • v⟫ := by
  have : 0 < ⟪b - a, u⟫ ∨ ⟪b - a, u⟫ = 0 ∧ 0 < ⟪b - a, v⟫ := by
    rw [inner_sub_left, inner_sub_left]
    exact h.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  filter_upwards [pos_near this] with s hs
  rw [inner_sub_left] at hs; linarith

theorem Low.f_pos (L : Low p q n c h t x T F G m) (r w : Fin 3 → ℝ) (l : Fin 3) (h : 0 < c l * ∑ m, r m - r l ∨ c l * ∑ m, r m - r l = 0 ∧ 0 < c l * ∑ m, w m - w l) :
    0 < ⟪F l, ∑ l, r l • p l⟫ ∨ ⟪F l, ∑ l, r l • p l⟫ = 0 ∧ 0 < ⟪F l, ∑ l, w l • p l⟫ := pl (L.M.shape.c_pos l) (L.fn r l) (L.fn w l) h

theorem Low.f_neg (L : Low p q n c h t x T F G m) (r w : Fin 3 → ℝ) (l : Fin 3) (h : c l * ∑ m, r m - r l < 0 ∨ c l * ∑ m, r m - r l = 0 ∧ c l * ∑ m, w m - w l < 0) :
    ⟪F l, ∑ l, r l • p l⟫ < 0 ∨ ⟪F l, ∑ l, r l • p l⟫ = 0 ∧ ⟪F l, ∑ l, w l • p l⟫ < 0 := mi (L.M.shape.c_pos l) (L.fn r l) (L.fn w l) h

theorem Low.g_pos (L : Low p q n c h t x T F G m) (r w : Fin 3 → ℝ) (l : Fin 3) (h : 0 < ∑ m, n l m * r m ∨ ∑ m, n l m * r m = 0 ∧ 0 < ∑ m, n l m * w m) :
    0 < ⟪G l, ∑ l, r l • p l⟫ ∨ ⟪G l, ∑ l, r l • p l⟫ = 0 ∧ 0 < ⟪G l, ∑ l, w l • p l⟫ := pl (L.weight l) (L.gn r l) (L.gn w l) h

theorem Low.g_neg (L : Low p q n c h t x T F G m) (r w : Fin 3 → ℝ) (l : Fin 3) (h : ∑ m, n l m * r m < 0) :
    ⟪G l, ∑ l, r l • p l⟫ < 0 ∨ ⟪G l, ∑ l, r l • p l⟫ = 0 ∧ ⟪G l, ∑ l, w l • p l⟫ < 0 := mi (L.weight l) (L.gn r l) (L.gn w l) (.inl h)

/-- The old tip and the new one are on the same side of the plane of a face at the tip. -/
theorem Low.t_neg (L : Low p q n c h t x T F G m) (r w : Fin 3 → ℝ) (l : Fin 3) (s : 0 ≤ ∑ m, r m) (h : 0 < r l ∨ r l = 0 ∧ 0 ≤ ∑ m, w m ∧ 0 < w l) :
    ⟪T l, ∑ l, r l • p l⟫ < 0 ∨ ⟪T l, ∑ l, r l • p l⟫ = 0 ∧ ⟪T l, ∑ l, w l • p l⟫ < 0 := by
  rw [L.tn, L.tn]
  have a := rl_nonneg (r := r) L.h0 L.ht s l
  rcases h with h | ⟨h, h', h''⟩
  · exact .inl (by linarith)
  · have b := rl_nonneg (r := w) L.h0 L.ht h' l
    exact lex_neg (by linarith) (by linarith)

/-! ## Inequalities for the coefficients -/

theorem minor (S : Shape q n c) (hij : i ≠ j) : q i i * q j j < q i j * q j i := by
  have := mul_lt_mul'' (S.off i j hij) (S.off j i hij.symm) (mul_pos (S.c_pos i) (Shape.R_pos S j)).le (mul_pos (S.c_pos j) (Shape.R_pos S i)).le
  rw [← S.diag i, ← S.diag j]; linarith

/-- If `q j i` is large and `q k i` is not, then the face `p i`, `A j`, `A k` is steeper toward `p j` than toward `p k`. -/
theorem steep (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : 1 ≤ q j i) (q2 : q k i ≤ 1) : n i k ≤ 0 ∧ 0 ≤ n i j := by
  have a1 := (S.face i j hij).2
  have a2 := (S.face i k hik).2
  rw [sum_three hij hjk hik fun m => n i m * q j m, S.one] at a1
  rw [sum_three hij hjk hik fun m => n i m * q k m, S.one] at a2
  have m := minor S hjk
  have p1 := S.pos j j
  have p2 := S.pos k j
  have p3 := S.pos k k
  have b : n i k ≤ 0 := by
    by_contra! b
    have e : (n i j * q j j + n i k * q j k) * q k j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) p2.le
    have e' : 0 ≤ (n i j * q k j + n i k * q k k) * q j j := mul_nonneg (by linarith) p1.le
    linarith [mul_pos b (sub_pos.2 m)]
  refine ⟨b, ?_⟩
  by_contra! b'
  linarith [mul_pos (neg_pos.2 b') p2, mul_nonneg (neg_nonneg.2 b) p3.le]

/-- If the entry of row `j` is large and the other one is not, then the sum of row `j` is larger. -/
theorem sum_lt (S : Shape q n c) {a b l : Fin 3} (q1 : 1 ≤ q b l) (q2 : q a l ≤ 1) (hP : P q b l < P q a l) : ∑ m, q a m - 1 < ∑ m, q b m - 1 := by
  have A := Shape.R_pos S a
  have B := Shape.R_pos S b
  rw [P, P, div_lt_div_iff₀ B A] at hP
  by_contra! h
  linarith [mul_nonneg (sub_nonneg.2 q1) A.le, mul_nonneg (sub_nonneg.2 q2) B.le]

/-- The face `A 0`, `A 1`, `A 2` is higher at `p j` than at `p k`. -/
theorem top_lt (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : P q j k < P q i k) (h2 : P q j i < P q k i)
    (R1 : ∑ m, q i m - 1 < ∑ m, q j m - 1) (R2 : ∑ m, q k m - 1 < ∑ m, q j m - 1) : h k < h j := by
  have on : ∀ l, (1 - h i) * P q l i + (1 - h j) * P q l j + (1 - h k) * P q l k = 1 := fun l => by
    rw [plane S hij hjk hik, (hh l).2, sub_self, zero_div, add_zero]
  have tot : ∀ l, P q l i + P q l j + P q l k = 1 + 1 / (∑ m, q l m - 1) := fun l => by simpa using plane S hij hjk hik (fun _ => 0) l
  have E1 := one_div_lt_one_div_of_lt (Shape.R_pos S i) R1
  have E2 := one_div_lt_one_div_of_lt (Shape.R_pos S k) R2
  have o1 := Shape.P_lt S (l := k) (m := j) hjk
  have o2 := Shape.P_lt S (l := i) (m := j) hij.symm
  have hi := sub_pos.2 (hh i).1
  have hk := sub_pos.2 (hh k).1
  by_contra! X
  -- compare the points on the lines to `A j` and `A k`, then to `A j` and `A i`
  have Y : 0 < h i - h k := by
    have e : (h k - h j) * (P q j j - P q k j) + (h k - h i) * (P q j i - P q k i) = (1 - h k) * (1 / (∑ m, q k m - 1) - 1 / (∑ m, q j m - 1)) := by
      linear_combination on j - on k - (1 - h k) * tot j + (1 - h k) * tot k
    have := mul_pos hk (sub_pos.2 E2)
    by_contra! Y
    linarith [mul_nonneg (sub_nonneg.2 X) (sub_pos.2 o1).le, mul_nonneg (neg_nonneg.2 Y) (sub_pos.2 h2).le]
  have e : (h i - h j) * (P q j j - P q i j) + (h i - h k) * (P q j k - P q i k) = (1 - h i) * (1 / (∑ m, q i m - 1) - 1 / (∑ m, q j m - 1)) := by
    linear_combination on j - on i - (1 - h i) * tot j + (1 - h i) * tot i
  linarith [mul_pos hi (sub_pos.2 E1), mul_pos (by linarith : 0 < h i - h j) (sub_pos.2 o2), mul_pos Y (sub_pos.2 h1)]

/-- The segment from `p j` to `A j` is not an edge: A plane through the two points has `A i` or `A k` on the outer side. -/
theorem chord (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : P q j k < P q i k) (h2 : P q j i < P q k i) {α β : ℝ} (e : q j j + α * q j k + β * q j i = 1) :
    1 < q k j + α * q k k + β * q k i ∨ 1 < q i j + α * q i k + β * q i i := by
  by_contra! C
  obtain ⟨C1, C2⟩ := C
  have a1 := (S.face j i hij.symm).2
  have a2 := (S.face j k hjk).2
  have a3 := S.below j
  rw [sum_three hij hjk hik fun m => n j m * q i m, S.one] at a1
  rw [sum_three hij hjk hik fun m => n j m * q k m, S.one] at a2
  rw [sum_three hij hjk hik fun m => n j m * q j m, S.one] at a3
  have Ri := Shape.R_pos S i
  have Rj := Shape.R_pos S j
  have Rk := Shape.R_pos S k
  -- the difference of the two planes, on the lines to `A j`, `A i`, `A k`
  have b1 : 0 < (α - n j k) * P q j k + (β - n j i) * P q j i := by
    rw [P, P, ← mul_div_assoc, ← mul_div_assoc, ← add_div]; exact div_pos (by linarith) Rj
  have b2 : (α - n j k) * P q i k + (β - n j i) * P q i i ≤ 0 := by
    rw [P, P, ← mul_div_assoc, ← mul_div_assoc, ← add_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) Ri.le
  have b3 : (α - n j k) * P q k k + (β - n j i) * P q k i ≤ 0 := by
    rw [P, P, ← mul_div_assoc, ← mul_div_assoc, ← add_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) Rk.le
  have o1 := Shape.P_lt S (l := j) (m := i) hij
  have o2 := Shape.P_lt S (l := j) (m := k) hjk.symm
  generalize α - n j k = a at *
  generalize β - n j i = b at *
  have pp := P_pos S
  rcases le_or_gt a 0 with ha | ha
  · rcases le_or_gt b 0 with hb | hb
    · linarith [mul_nonneg (neg_nonneg.2 ha) (pp j k).le, mul_nonneg (neg_nonneg.2 hb) (pp j i).le]
    · linarith [mul_nonneg (neg_nonneg.2 ha) (sub_pos.2 o2).le, mul_pos hb (sub_pos.2 h2)]
  · rcases le_or_gt b 0 with hb | hb
    · linarith [mul_nonneg (neg_nonneg.2 hb) (sub_pos.2 o1).le, mul_pos ha (sub_pos.2 h1)]
    · linarith [mul_pos ha (pp i k), mul_pos hb (pp i i)]

/-- One of the two orders of `i` and `k` has this inequality. -/
theorem one_order (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : P q j k < P q i k) (h2 : P q j i < P q k i) (q3 : q i j < 1) (q4 : q k j < 1) :
    q j k * (1 - q i j) < q i k * (1 - q j j) ∨ q j i * (1 - q k j) < q k i * (1 - q j j) := by
  by_contra! C
  obtain ⟨C1, C2⟩ := C
  have p1 := S.pos j k
  have p2 := S.pos j i
  obtain ⟨α, hα⟩ : ∃ α, α = (1 - q j j) / q j k := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (1 - q j j) / q j i := ⟨_, rfl⟩
  have eα : α * q j k = 1 - q j j := by rw [hα, div_mul_cancel₀ _ p1.ne']
  have eβ : β * q j i = 1 - q j j := by rw [hβ, div_mul_cancel₀ _ p2.ne']
  have D1 : α * q i k ≤ 1 - q i j := le_of_mul_le_mul_left (by linear_combination C1 + q i k * eα) p1
  have D2 : β * q k i ≤ 1 - q k j := le_of_mul_le_mul_left (by linear_combination C2 + q k i * eβ) p2
  have k1 := (chord S hij hjk hik h1 h2 (α := α) (β := 0) (by linarith)).resolve_right (by linarith)
  have k2 := (chord S hij hjk hik h1 h2 (α := 0) (β := β) (by linarith)).resolve_left (by linarith)
  have α0 : 0 < α := pos_of_mul_pos_left (by linarith : 0 < α * q k k) (S.pos k k).le
  have β0 : 0 < β := pos_of_mul_pos_left (by linarith : 0 < β * q i i) (S.pos i i).le
  have := mul_lt_mul'' (by linarith : β * q k i < α * q k k) (by linarith : α * q i k < β * q i i) (mul_pos β0 (S.pos k i)).le (mul_pos α0 (S.pos i k)).le
  linarith [mul_pos (mul_pos α0 β0) (sub_pos.2 (minor S hik))]

/-! ## The views, for the indices `0`, `1`, `2` -/

/-- The direction from `p 0` to `A 1`. -/
theorem edge_sum (F' : Fin 3 → ℝ) : ∑ m, F' m * (q 1 m - if m = 0 then 1 else 0) = ∑ m, F' m * q 1 m - F' 0 := by simp [mul_sub]

section Views

variable (L : Low p q n c h t x T F G m)
include L

/-- Unimodal at a view with four corners. -/
theorem unimodal_view (V : View n c h 0 1 2 r) (h1 : r 1 * ⟪p 1, p 1⟫ < q 2 0 * (r 0 * ⟪p 0, p 0⟫) + q 2 1 * (r 1 * ⟪p 1, p 1⟫) + q 2 2 * (r 2 * ⟪p 2, p 2⟫))
    (h2 : r 2 * ⟪p 2, p 2⟫ < q 1 0 * (r 0 * ⟪p 0, p 0⟫) + q 1 1 * (r 1 * ⟪p 1, p 1⟫) + q 1 2 * (r 2 * ⟪p 2, p 2⟫)) : IsLocallyRupert (univ.image x) := by
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := L.hts (∑ l, r l • p l)
  simp only [L.height] at k0 k1 k2 k3 k4 k5
  exact (view_low V L.S L.hh L.h0 L.ht (by decide) (by decide) (by decide)).unimodal L.M (L.dir r) (by rw [k1, k5]; linarith) (.inl (by rw [k2, k4]; linarith))

/-- The heights go up from `p 1` to `p 2` and to `A 1`. -/
theorem climb (V : View n c h 0 1 2 r) (r0 : 0 < r 0) (h1 : r 1 * ⟪p 1, p 1⟫ < r 2 * ⟪p 2, p 2⟫)
    (h2 : r 2 * ⟪p 2, p 2⟫ < q 1 0 * (r 0 * ⟪p 0, p 0⟫) + q 1 1 * (r 1 * ⟪p 1, p 1⟫) + q 1 2 * (r 2 * ⟪p 2, p 2⟫)) : IsLocallyRupert (univ.image x) := by
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := L.hts (∑ l, r l • p l)
  simp only [L.height] at k0 k1 k2 k3 k4 k5
  have s := V.sum_pos L.S.c_pos (by decide) (by decide) (by decide)
  obtain ⟨w, s1, s2, s3, s4, -⟩ := (view_low V L.S L.hh L.h0 L.ht (by decide) (by decide) (by decide)).outlines L.M (L.dir r)
  refine rim4 L.M.solid.injective (L.ne_zero r0.ne') 1 2 4 5 (by decide) (s4 (r0.trans_le (rl_nonneg L.h0 L.ht s.le 0))) s1 s2 s3 (fun a _ _ _ => ?_) fun _ a _ _ => ?_
  · rw [k1, k2] at a; linarith
  · rw [k2, k4] at a; linarith

/-- **The diagonal from `p 2` to `A 2` is not below the other one.** `A 1` is higher than `p 2`. If the tip is not on the outline, the outline `p 1`, `p 2`, `A 1`, `A 2` is unimodal. If `q 1 0 = 1`, look along the edge from `p 0` to `A 1`. -/
theorem diagonal (q1 : 1 ≤ q 1 0) (q2 : 1 ≤ q 1 2) (h2 : P q 2 0 ≤ P q 1 0) (hV : 1 < q 1 0 → ∃ r, View n c h 0 1 2 r ∧ 0 < r 0) (key : q 1 0 = 1 → n 1 0 < ∑ m, n 1 m * q 1 m) :
    IsLocallyRupert (univ.image x) := by
  have H := L.M.solid
  have S := L.S
  have hD := L.M.det
  have R1 := Shape.R_pos S 1
  have R2 := Shape.R_pos S 2
  have W0 := L.W 0
  have W1 := L.W 1
  have W2 := L.W 2
  have p10 := S.pos 1 0
  have p11 := S.pos 1 1
  have p12 := S.pos 1 2
  rcases q1.lt_or_eq with q1' | q1'
  · obtain ⟨r, V, r0⟩ := hV q1'
    obtain ⟨r1, r2⟩ := V.pos S.c_pos (by decide) (by decide) (by decide)
    have s := V.sum_pos S.c_pos (by decide) (by decide) (by decide)
    obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := L.hts (∑ l, r l • p l)
    simp only [L.height] at k0 k1 k2 k3 k4 k5
    obtain ⟨w, s2, s3, s4, s1, -⟩ := (view_low V S L.hh L.h0 L.ht (by decide) (by decide) (by decide)).outlines L.M (L.dir r)
    refine high_diagonal H.injective (a := 1) (b := 2) (c := 4) (d := 5) (by decide) (s1 (r0.trans_le (rl_nonneg L.h0 L.ht s.le 0))) s2 s3 s4 ?_ ?_
    · rw [k2, k4]
      linarith [mul_pos p10 (mul_pos r0 W0), mul_pos p11 (mul_pos r1 W1), mul_nonneg (sub_nonneg.2 q2) (mul_pos r2 W2).le]
    · have e1 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) := by module
      have e2 : x 4 - x 1 = low q t 1 0 • (x 0 - x 6) + (low q t 1 1 - 1) • (x 1 - x 6) + low q t 1 2 • (x 2 - x 6) := by rw [show x 4 - x 1 = (x 4 - x 6) - (x 1 - x 6) by abel, H.a1]; module
      have e4 : x 5 - x 1 = low q t 2 0 • (x 0 - x 6) + (low q t 2 1 - 1) • (x 1 - x 6) + low q t 2 2 • (x 2 - x 6) := by rw [show x 5 - x 1 = (x 5 - x 6) - (x 1 - x 6) by abel, H.a2]; module
      have h2' : P (low q t) 2 0 ≤ P (low q t) 1 0 := by
        rw [low_P S L.ht, low_P S L.ht]; linarith [mul_le_mul_of_nonneg_left h2 (sub_pos.2 L.ht).le]
      rw [P, P, div_le_div_iff₀ (Shape.R_pos L.M.shape 2) (Shape.R_pos L.M.shape 1), Fin.sum_univ_three, Fin.sum_univ_three] at h2'
      rw [e1, e2, e4, det_lin]
      exact mul_nonneg (by linarith) hD.le
  · have key := key q1'.symm
    obtain ⟨r, hr'⟩ : ∃ r : Fin 3 → ℝ, r = fun m => q 1 m - if m = 0 then 1 else 0 := ⟨_, rfl⟩
    have r0 : r 0 = 0 := by rw [hr']; simp [← q1']
    have r1 : r 1 = q 1 1 := by rw [hr']; simp
    have r2 : r 2 = q 1 2 := by rw [hr']; simp
    have es : ∀ F' : Fin 3 → ℝ, ∑ m, F' m * r m = ∑ m, F' m * q 1 m - F' 0 := by rw [hr']; exact edge_sum
    have rs : ∑ m, r m = ∑ m, q 1 m - 1 := by simpa using es fun _ => 1
    have V : View n c h 0 1 2 r := by
      rw [hr']
      exact edge_view S L.hh (by decide) (by decide) (by decide) q1 (by rw [← q1', sub_self]; exact (mul_pos (S.c_pos 0) R1).le) key.le
    rcases le_or_gt (r 1 * ⟪p 1, p 1⟫) (r 2 * ⟪p 2, p 2⟫) with k | k
    · have big : 1 < q 2 1 + q 2 2 := by
        rw [P, P, div_le_div_iff₀ R2 R1, Fin.sum_univ_three, Fin.sum_univ_three, ← q1'] at h2
        linarith [mul_nonneg (S.pos 2 0).le (sub_nonneg.2 q2), mul_pos (S.pos 2 0) p11]
      have H1 : 0 < r 1 * ⟪p 1, p 1⟫ := by rw [r1]; exact mul_pos p11 W1
      refine unimodal_view L V ?_ ?_
      · rw [r0, zero_mul, mul_zero]
        linarith [mul_nonneg (S.pos 2 2).le (sub_nonneg.2 k), mul_pos (sub_pos.2 big) H1]
      · rw [r0, zero_mul, mul_zero]
        linarith [mul_pos p11 H1, mul_nonneg (sub_nonneg.2 q2) (H1.le.trans k)]
    · obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := L.hts (∑ l, r l • p l)
      simp only [L.height] at k0 k1 k2 k3 k4 k5
      -- the tilt toward `p 0 - p 1`
      obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = ![1, -1, 0] := ⟨_, rfl⟩
      have w0 : w 0 = 1 := by rw [hw]; rfl
      have w1 : w 1 = -1 := by rw [hw]; rfl
      have w2 : w 2 = 0 := by rw [hw]; rfl
      have ws : ∑ m, w m = 0 := by rw [Fin.sum_univ_three, w0, w1, w2]; norm_num
      obtain ⟨-, -, -, m20, -⟩ := H.sides hD (∑ l, r l • p l) (∑ l, w l • p l)
      obtain ⟨m12, m51, m05, -⟩ := H.sides' hD (∑ l, r l • p l) (∑ l, w l • p l)
      have f2 := L.f_neg r w 2 (.inl (by rw [rs, r2]; linarith [S.off 2 1 (by decide)]))
      refine rim4 H.injective (L.ne_zero (r := r) (l := 1) (by rw [r1]; exact p11.ne')) 1 2 0 5 (by decide)
        (m12 (L.f_pos r w 0 (.inl ?_)) (L.t_neg r w 0 (by rw [rs]; exact R1.le) (.inr ⟨r0, ws.ge, by rw [w0]; norm_num⟩)))
        (m20 (L.f_pos r w 1 (.inr ⟨?_, ?_⟩)) (L.t_neg r w 1 (by rw [rs]; exact R1.le) (.inl (by rw [r1]; exact p11))))
        (m05 (L.g_pos r w 0 (.inr ⟨?_, ?_⟩)) f2) (m51 (L.g_pos r w 1 (.inl ?_)) f2) (fun _ _ a _ => ?_) fun a _ _ _ => ?_
      · rw [rs, r0, sub_zero]; exact mul_pos (S.c_pos 0) R1
      · rw [rs, r1, S.diag, sub_self]
      · rw [ws, w1]; norm_num
      · rw [es, (S.face 0 1 (by decide)).2, S.one, sub_self]
      · rw [Fin.sum_univ_three, w0, w1, w2, S.one]; linarith [(S.face 0 1 (by decide)).1]
      · rw [es]; linarith
      · rw [k2, k0, r0, r2] at a; linarith [mul_pos p12 W2]
      · rw [k1, k2] at a; linarith

/-- **The edge from `p 0` to `A 1`, if `p 2` is higher than `p 1` along it.** If `q 1 0 = 1`, the tip can be on the outline, or `p 0` is a corner behind `A 1`. -/
theorem edge_climb (q1 : 1 ≤ q 1 0) (q2 : 1 ≤ q 1 2) (h2 : q 1 0 - 1 ≤ c 0 * (∑ m, q 1 m - 1)) (key : n 1 0 < ∑ m, n 1 m * q 1 m) (q3 : q 2 0 ≤ 1) (q4 : q 2 1 ≤ 1)
    (hW : q 1 1 * ⟪p 1, p 1⟫ < q 1 2 * ⟪p 2, p 2⟫) : IsLocallyRupert (univ.image x) := by
  have H := L.M.solid
  have S := L.S
  have hD := L.M.det
  have R1 := Shape.R_pos S 1
  have W0 := L.W 0
  have W1 := L.W 1
  have W2 := L.W 2
  have p10 := S.pos 1 0
  have p11 := S.pos 1 1
  have p12 := S.pos 1 2
  have p20 := S.pos 2 0
  have p22 := S.pos 2 2
  obtain ⟨r, hr'⟩ : ∃ r : Fin 3 → ℝ, r = fun m => q 1 m - if m = 0 then 1 else 0 := ⟨_, rfl⟩
  have r0 : r 0 = q 1 0 - 1 := by rw [hr']; simp
  have r1 : r 1 = q 1 1 := by rw [hr']; simp
  have r2 : r 2 = q 1 2 := by rw [hr']; simp
  have es : ∀ F' : Fin 3 → ℝ, ∑ m, F' m * r m = ∑ m, F' m * q 1 m - F' 0 := by rw [hr']; exact edge_sum
  have rs : ∑ m, r m = ∑ m, q 1 m - 1 := by simpa using es fun _ => 1
  have V : View n c h 0 1 2 r := by rw [hr']; exact edge_view S L.hh (by decide) (by decide) (by decide) q1 h2 key.le
  have y1 : 0 < q 1 1 * (r 1 * ⟪p 1, p 1⟫) := by rw [r1]; exact mul_pos p11 (mul_pos p11 W1)
  have y4 : r 2 * ⟪p 2, p 2⟫ < q 1 0 * (r 0 * ⟪p 0, p 0⟫) + q 1 1 * (r 1 * ⟪p 1, p 1⟫) + q 1 2 * (r 2 * ⟪p 2, p 2⟫) := by
    rw [r0, r2]
    linarith [mul_nonneg p10.le (mul_nonneg (sub_nonneg.2 q1) W0.le), mul_nonneg (sub_nonneg.2 q2) (mul_pos p12 W2).le]
  have y2 : r 1 * ⟪p 1, p 1⟫ < r 2 * ⟪p 2, p 2⟫ := by rw [r1, r2]; exact hW
  rcases q1.lt_or_eq with q1' | q1'
  · exact climb L V (by rw [r0]; linarith) y2 y4
  have r0 : r 0 = 0 := by rw [r0, ← q1', sub_self]
  rcases lt_or_ge (r 1 * ⟪p 1, p 1⟫) (q 2 0 * (r 0 * ⟪p 0, p 0⟫) + q 2 1 * (r 1 * ⟪p 1, p 1⟫) + q 2 2 * (r 2 * ⟪p 2, p 2⟫)) with k | k
  · exact unimodal_view L V k y4
  -- the outline `p 1`, `p 2`, `A 1`, `p 0`, `A 2`
  obtain ⟨e, he⟩ : ∃ e, e = q 2 2 * ⟪p 2, p 2⟫ / (q 2 0 * ⟪p 0, p 0⟫) := ⟨_, rfl⟩
  have ee : e * (q 2 0 * ⟪p 0, p 0⟫) = q 2 2 * ⟪p 2, p 2⟫ := by rw [he, div_mul_cancel₀ _ (mul_pos p20 W0).ne']
  have e0 : 0 < e := by rw [he]; exact div_pos (mul_pos p22 W2) (mul_pos p20 W0)
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = ![e, 1, -(1 + e)] := ⟨_, rfl⟩
  have w0 : w 0 = e := by rw [hw]; rfl
  have w1 : w 1 = 1 := by rw [hw]; rfl
  have w2 : w 2 = -(1 + e) := by rw [hw]; rfl
  have ws : ∑ m, w m = 0 := by rw [Fin.sum_univ_three, w0, w1, w2]; ring
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := L.hts (∑ l, r l • p l)
  obtain ⟨l0, l1, l2, l3, l4, l5, l6⟩ := L.hts (∑ l, w l • p l)
  simp only [L.height] at k0 k1 k2 k3 k4 k5 l0 l1 l2 l3 l4 l5
  obtain ⟨-, -, -, -, m24, m40, -⟩ := H.sides hD (∑ l, r l • p l) (∑ l, w l • p l)
  obtain ⟨m12, m51, m05, -⟩ := H.sides' hD (∑ l, r l • p l) (∑ l, w l • p l)
  obtain ⟨b1, b2⟩ := steep S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) q1 q3
  have f2 := L.f_neg r w 2 (.inl (by rw [rs, r2]; linarith [S.off 2 1 (by decide)]))
  have f1 := L.f_neg r w 1 (.inr ⟨by rw [rs, r1, S.diag, sub_self], by rw [ws, w1]; norm_num⟩)
  have g0 := L.g_pos r w 0 (.inr ⟨by rw [es, (S.face 0 1 (by decide)).2, S.one, sub_self], by
    rw [Fin.sum_univ_three, w0, w1, w2, S.one]; linarith [mul_nonneg (neg_nonneg.2 b1) (by linarith : 0 ≤ 1 + e)]⟩)
  have s12 := m12 (L.f_pos r w 0 (.inl (by rw [rs, r0, sub_zero]; exact mul_pos (S.c_pos 0) R1))) (L.t_neg r w 0 (by rw [rs]; exact R1.le) (.inr ⟨r0, ws.ge, by rw [w0]; exact e0⟩))
  have s24 := m24 (L.g_pos r w 2 (.inl (by rw [es, (S.face 2 1 (by decide)).2]; linarith [(S.face 2 0 (by decide)).1]))) f1
  have s40 := m40 g0 f1
  have s05 := m05 g0 f2
  have s51 := m51 (L.g_pos r w 1 (.inl (by rw [es]; linarith))) f2
  have t1 : ⟪x 5 - x 6, ∑ l, r l • p l⟫ < ⟪x 1 - x 6, ∑ l, r l • p l⟫ ∨ ⟪x 5 - x 6, ∑ l, r l • p l⟫ = ⟪x 1 - x 6, ∑ l, r l • p l⟫ ∧ ⟪x 5 - x 6, ∑ l, w l • p l⟫ < ⟪x 1 - x 6, ∑ l, w l • p l⟫ := by
    rw [k1, k5, l1, l5, w0, w1, w2]
    rcases k.lt_or_eq with k | k
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith [mul_nonneg (sub_nonneg.2 q4) W1.le, mul_pos e0 (mul_pos p22 W2)]⟩
  obtain ⟨s, c1, c2, c3, c4, c5, d1, d2, d3, d4⟩ := ((side_near s12).and <| (side_near s24).and <| (side_near s40).and <| (side_near s05).and <| (side_near s51).and <| (near_lt t1).and <|
    (near_lt (v := ∑ l, w l • p l) (.inl (by rw [k1, k2]; linarith : ⟪x 1 - x 6, ∑ l, r l • p l⟫ < ⟪x 2 - x 6, ∑ l, r l • p l⟫))).and <|
    (near_lt (v := ∑ l, w l • p l) (.inl (by rw [k4, k2]; linarith : ⟪x 2 - x 6, ∑ l, r l • p l⟫ < ⟪x 4 - x 6, ∑ l, r l • p l⟫))).and <|
    near_lt (v := ∑ l, w l • p l) (.inl (by rw [k4, k0, r0]; rw [r0, r1] at y4; rw [r1] at y2 ⊢; linarith [mul_pos p11 W1] : ⟪x 0 - x 6, ∑ l, r l • p l⟫ < ⟪x 4 - x 6, ∑ l, r l • p l⟫))).exists
  refine unimodal5 H.injective (fun h => ?_) 0 5 1 2 4 (by decide) c4 c5 c1 c2 c3 d4 (fun _ a => not_lt.2 a d1) fun a _ => not_lt.2 a d2
  rw [h, inner_zero_right, inner_zero_right] at d1; exact lt_irrefl _ d1

/-- **The edge from `p 2` to `p 1`.** The tip is a corner and a valley, or lower than `p 1`. -/
theorem base_edge (q1 : 1 ≤ q 1 0) (q2 : 1 ≤ q 1 2) (h1 : P q 1 2 < P q 0 2) (h2 : P q 1 0 < P q 2 0) (q3 : q 2 0 ≤ 1) (q4 : q 0 2 ≤ 1) (q5 : q 0 1 < 1)
    (N : q 1 2 * (1 - q 0 1) < q 0 2 * (1 - q 1 1)) (hW : q 1 2 * ⟪p 2, p 2⟫ ≤ q 1 1 * ⟪p 1, p 1⟫) : IsLocallyRupert (univ.image x) := by
  have H := L.M.solid
  have S := L.S
  have hD := L.M.det
  have R1 := Shape.R_pos S 1
  have W0 := L.W 0
  have W1 := L.W 1
  have W2 := L.W 2
  have p11 := S.pos 1 1
  have d1 : q 1 1 < 1 := by
    by_contra! d
    linarith [mul_pos (S.pos 1 2) (sub_pos.2 q5), mul_nonneg (S.pos 0 2).le (sub_nonneg.2 d)]
  have d2 : q 1 1 < q 0 1 := by
    have : q 0 2 * (1 - q 1 1) ≤ q 1 2 * (1 - q 1 1) := mul_le_mul_of_nonneg_right (q4.trans q2) (sub_pos.2 d1).le
    have := lt_of_mul_lt_mul_left (N.trans_le this) (S.pos 1 2).le
    linarith
  have top := top_lt S L.hh (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) h1 h2 (sum_lt S q2 q4 h1) (sum_lt S q1 q3 h2)
  obtain ⟨b1, b2⟩ := steep S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) q1 q3
  have c0 := S.c_pos 0
  have c1 : c 0 < 1 := by
    have := S.off 0 1 (by decide)
    by_contra! k
    rw [Fin.sum_univ_three] at this R1
    linarith [mul_nonneg (sub_nonneg.2 k) R1.le]
  -- the tilt toward `p 0 + a • p 1`
  obtain ⟨a, ha⟩ : ∃ a, a = (1 / c 0 - 1) / 2 := ⟨_, rfl⟩
  have ea : c 0 * (1 + a) = (c 0 + 1) / 2 := by rw [ha]; field_simp; ring
  have a0 : 0 < a := by rw [ha]; linarith [(one_lt_div c0).2 c1]
  obtain ⟨r, hr⟩ : ∃ r : Fin 3 → ℝ, r = ![0, 1, -1] := ⟨_, rfl⟩
  have r0 : r 0 = 0 := by rw [hr]; rfl
  have r1 : r 1 = 1 := by rw [hr]; rfl
  have r2 : r 2 = -1 := by rw [hr]; rfl
  have rs : ∑ m, r m = 0 := by rw [Fin.sum_univ_three, r0, r1, r2]; norm_num
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = ![1, a, 0] := ⟨_, rfl⟩
  have w0 : w 0 = 1 := by rw [hw]; rfl
  have w1 : w 1 = a := by rw [hw]; rfl
  have w2 : w 2 = 0 := by rw [hw]; rfl
  have ws : ∑ m, w m = 1 + a := by rw [Fin.sum_univ_three, w0, w1, w2]; ring
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := L.hts (∑ l, r l • p l)
  obtain ⟨l0, l1, l2, l3, l4, l5, l6⟩ := L.hts (∑ l, w l • p l)
  have kT : ⟪∑ l, t l • p l, ∑ l, r l • p l⟫ = t 1 * ⟪p 1, p 1⟫ - t 2 * ⟪p 2, p 2⟫ := by
    rw [sum_inner, Fin.sum_univ_three]; simp only [real_inner_smul_left, L.height, r0, r1, r2]; ring
  simp only [L.height] at k0 k1 k2 k3 k4 k5 l0 l1 l2 l3 l4 l5
  have t2 : ⟪T 2, ∑ l, r l • p l⟫ = 1 := by rw [L.tn, rl, rs, r2]; ring
  have t1 : ⟪T 1, ∑ l, r l • p l⟫ = -1 := by rw [L.tn, rl, rs, r1]; ring
  obtain ⟨-, m13, -, -, -, m40, m61, -⟩ := H.sides hD (∑ l, r l • p l) (∑ l, w l • p l)
  obtain ⟨-, -, -, m60⟩ := H.sides' hD (-∑ l, r l • p l) (-∑ l, w l • p l)
  have s34 := side34 H hD L.M.top L.M.ntop (∑ l, r l • p l) (∑ l, w l • p l) (pl L.weight' (L.mn r) (L.mn w) (.inl (by rw [Fin.sum_univ_three, r0, r1, r2]; linarith)))
    (L.g_neg r w 2 (by rw [Fin.sum_univ_three, r0, r1, r2, S.one]; linarith [(S.face 2 1 (by decide)).1]))
  have s61 := m61 (.inl (by rw [t2]; norm_num)) (L.t_neg r w 0 rs.ge (.inr ⟨r0, by rw [ws]; linarith, by rw [w0]; norm_num⟩))
  have s13 := m13 (L.g_pos r w 1 (.inl (by rw [Fin.sum_univ_three, r0, r1, r2, S.one]; linarith [(S.face 1 2 (by decide)).1])))
    (L.f_neg r w 0 (.inr ⟨by rw [rs, r0]; ring, by rw [ws, w0, ea]; linarith⟩))
  have s40 := m40 (L.g_pos r w 0 (lex_pos (by rw [Fin.sum_univ_three, r0, r1, r2]; linarith) fun _ => by rw [Fin.sum_univ_three, w0, w1, w2, S.one]; linarith [mul_nonneg b2 a0.le]))
    (L.f_neg r w 1 (.inl (by rw [rs, r1]; norm_num)))
  have s06 := side_rev (m60 (.inl (by rw [inner_neg_right, t1]; norm_num)) (.inl (by rw [inner_neg_right, t2]; norm_num)))
  have t04 : ⟪x 0 - x 6, ∑ l, r l • p l⟫ < ⟪x 4 - x 6, ∑ l, r l • p l⟫ ∨ ⟪x 0 - x 6, ∑ l, r l • p l⟫ = ⟪x 4 - x 6, ∑ l, r l • p l⟫ ∧ ⟪x 0 - x 6, ∑ l, w l • p l⟫ < ⟪x 4 - x 6, ∑ l, w l • p l⟫ := by
    rw [k0, k4, l0, l4, r0, r1, r2, w0, w1, w2]
    rcases hW.lt_or_eq with k | k
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith [mul_nonneg (sub_nonneg.2 q1) W0.le, mul_pos p11 (mul_pos a0 W1)]⟩
  have u43 : ⟪x 4 - x 6, ∑ l, r l • p l⟫ < ⟪x 3 - x 6, ∑ l, r l • p l⟫ := by
    rw [k3, k4, r0, r1, r2]; linarith [mul_pos (sub_pos.2 d2) W1, mul_nonneg (sub_nonneg.2 (q4.trans q2)) W2.le]
  have u61 : ⟪x 6 - x 6, ∑ l, r l • p l⟫ < ⟪x 1 - x 6, ∑ l, r l • p l⟫ := by
    have ht := L.ht
    rw [Fin.sum_univ_three] at ht
    rw [k6, k1, kT, r1]; linarith [mul_pos (by linarith [L.h0 0, L.h0 2] : 0 < 1 - t 1) W1, mul_nonneg (L.h0 2) W2.le]
  obtain ⟨s, c1, c2, c3, c4, c5, d1, d2, d3⟩ := ((side_near s40).and <| (side_near s06).and <| (side_near s61).and <| (side_near s13).and <| (side_near s34).and <| (near_lt t04).and <|
    (near_lt (v := ∑ l, w l • p l) (.inl u43)).and <| near_lt (v := ∑ l, w l • p l) (.inl u61)).exists
  refine unimodal5 H.injective (fun h => ?_) 4 0 6 1 3 (by decide) c1 c2 c3 c4 c5 d2 (fun a _ => not_lt.2 a d1) fun a _ => not_lt.2 a d3
  rw [h, inner_zero_right, inner_zero_right] at d1; exact lt_irrefl _ d1

/-- **A view in the plane of the face `p 1`, `p 2`, `A 0`.** The coordinates `1` and `2` of the direction are `q 1 1` and `q 1 2`, as for `A 1`. So `p 1`, `p 2`, `A 1` have increasing heights, for the same reason as in `edge_climb`. -/
theorem ratio_view (q2 : 1 ≤ q 1 2) (hs : P q 0 0 + P q 1 1 + P q 1 2 < 1) (q4 : q 0 2 ≤ 1) (q5 : q 0 1 ≤ 1) (hW : q 1 1 * ⟪p 1, p 1⟫ < q 1 2 * ⟪p 2, p 2⟫) : IsLocallyRupert (univ.image x) := by
  have S := L.S
  have R0 := Shape.R_pos S 0
  have R1 := Shape.R_pos S 1
  have W0 := L.W 0
  have W1 := L.W 1
  have W2 := L.W 2
  have p11 := S.pos 1 1
  have p12 := S.pos 1 2
  have c0 := S.c_pos 0
  rw [Shape.P_diag S] at hs
  have c1 : 0 < 1 - c 0 := by linarith [P_pos S 1 1, P_pos S 1 2]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (q 1 1 + q 1 2) / (1 - c 0) := ⟨_, rfl⟩
  have eσ : σ * (1 - c 0) = q 1 1 + q 1 2 := by rw [hσ, div_mul_cancel₀ _ c1.ne']
  have σ0 : 0 < σ := by rw [hσ]; exact div_pos (by linarith) c1
  have hR : σ < ∑ m, q 1 m - 1 := by
    rw [hσ, div_lt_iff₀ c1]
    have := mul_lt_mul_of_pos_right (by linarith : P q 1 1 + P q 1 2 < 1 - c 0) R1
    linarith [P_mul S 1 1, P_mul S 1 2]
  obtain ⟨r, hr⟩ : ∃ r : Fin 3 → ℝ, r = ![c 0 * σ, q 1 1, q 1 2] := ⟨_, rfl⟩
  have r0 : r 0 = c 0 * σ := by rw [hr]; rfl
  have r1 : r 1 = q 1 1 := by rw [hr]; rfl
  have r2 : r 2 = q 1 2 := by rw [hr]; rfl
  have rs : ∑ m, r m = σ := by rw [Fin.sum_univ_three, r0, r1, r2]; linarith
  -- `A 0` minus a multiple of the direction is a mean of `p 1` and `p 2`
  have dg := S.diag 0
  have e3 : ∑ m, q 0 m = q 0 0 + q 0 1 + q 0 2 := Fin.sum_univ_three _
  have f1 : 0 ≤ q 0 1 * σ - (∑ m, q 0 m - 1) * q 1 1 := by
    refine nonneg_of_mul_nonneg_left ?_ c1
    have : (q 0 1 * σ - (∑ m, q 0 m - 1) * q 1 1) * (1 - c 0) = q 0 1 * q 1 2 + q 1 1 * (1 - q 0 2) := by linear_combination q 0 1 * eσ + q 1 1 * dg - q 1 1 * e3
    rw [this]; exact add_nonneg (mul_pos (S.pos 0 1) p12).le (mul_nonneg p11.le (by linarith))
  have f2 : 0 ≤ q 0 2 * σ - (∑ m, q 0 m - 1) * q 1 2 := by
    refine nonneg_of_mul_nonneg_left ?_ c1
    have : (q 0 2 * σ - (∑ m, q 0 m - 1) * q 1 2) * (1 - c 0) = q 0 2 * q 1 1 + q 1 2 * (1 - q 0 1) := by linear_combination q 0 2 * eσ + q 1 2 * dg - q 1 2 * e3
    rw [this]; exact add_nonneg (mul_pos (S.pos 0 2) p11).le (mul_nonneg p12.le (by linarith))
  have f3 : (q 0 1 * σ - (∑ m, q 0 m - 1) * q 1 1) + (q 0 2 * σ - (∑ m, q 0 m - 1) * q 1 2) = σ := by linear_combination (∑ m, q 0 m - 1) * eσ + σ * dg - σ * e3
  have mean : ∀ b : Fin 3 → ℝ, ∑ m, b m * q 0 m = 1 → (∑ m, q 0 m - 1) * ∑ m, b m * r m = (1 - b 1) * (q 0 1 * σ - (∑ m, q 0 m - 1) * q 1 1) + (1 - b 2) * (q 0 2 * σ - (∑ m, q 0 m - 1) * q 1 2) := fun b hb => by
    rw [Fin.sum_univ_three] at hb
    rw [Fin.sum_univ_three (f := fun m => b m * r m), r0, r1, r2]
    linear_combination σ * hb - f3 + b 0 * σ * dg
  have V : View n c h 0 1 2 r := by
    constructor
    · rw [r0]; exact (mul_pos c0 σ0).le
    · rw [r0, rs]
    · rw [r1, rs, ← S.diag 1]; exact mul_le_mul_of_nonneg_left hR.le (S.c_pos 1).le
    · rw [r2, rs]; exact (mul_le_mul_of_nonneg_left hR.le (S.c_pos 2).le).trans (S.off 2 1 (by decide)).le
    · have a := (S.face 0 1 (by decide)).2
      rw [Fin.sum_univ_three, S.one] at a
      rw [Fin.sum_univ_three, S.one, r0, r1, r2]
      have := mul_lt_mul_of_pos_left hR c0
      rw [Fin.sum_univ_three] at this hR
      linarith [mul_nonneg c0.le (sub_pos.2 hR).le]
    · refine nonneg_of_mul_nonneg_right ?_ R0
      rw [mean _ (S.face 1 0 (by decide)).2, S.one]; linarith [mul_nonneg (sub_pos.2 (S.face 1 2 (by decide)).1).le f2]
    · refine nonneg_of_mul_nonneg_right ?_ R0
      rw [mean _ (S.face 2 0 (by decide)).2, S.one]; linarith [mul_nonneg (sub_pos.2 (S.face 2 1 (by decide)).1).le f1]
    · refine pos_of_mul_pos_right ?_ R0.le
      rw [mean _ (L.hh 0).2]
      have a1 := sub_pos.2 (L.hh 1).1
      have a2 := sub_pos.2 (L.hh 2).1
      rcases f1.lt_or_eq with f | f
      · exact add_pos_of_pos_of_nonneg (mul_pos a1 f) (mul_nonneg a2.le f2)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg a1.le f1) (mul_pos a2 (by linarith))
  refine climb L V (by rw [r0]; exact mul_pos c0 σ0) (by rw [r1, r2]; exact hW) ?_
  rw [r0, r1, r2]
  linarith [mul_pos (S.pos 1 0) (mul_pos (mul_pos c0 σ0) W0), mul_pos p11 (mul_pos p11 W1), mul_nonneg (sub_nonneg.2 q2) (mul_pos p12 W2).le]

/-- **Both inequalities point away from row `1`.** One ratio of heights decides between the views. -/
theorem outward (q1 : 1 ≤ q 1 0) (q2 : 1 ≤ q 1 2) (h1 : P q 1 2 < P q 0 2) (h2 : P q 1 0 < P q 2 0) (q3 : q 2 0 ≤ 1) (q4 : q 0 2 ≤ 1) (q5 : q 0 1 < 1) (q6 : q 2 1 < 1)
    (N : q 1 2 * (1 - q 0 1) < q 0 2 * (1 - q 1 1)) : IsLocallyRupert (univ.image x) := by
  have S := L.S
  have R1 := Shape.R_pos S 1
  rcases le_or_gt (q 1 2 * ⟪p 2, p 2⟫) (q 1 1 * ⟪p 1, p 1⟫) with hW | hW
  · exact base_edge L q1 q2 h1 h2 q3 q4 q5 N hW
  rcases lt_or_ge (P q 0 0 + P q 1 1 + P q 1 2) 1 with hs | hs
  · exact ratio_view L q2 hs q4 q5.le hW
  have tot : P q 1 0 + P q 1 1 + P q 1 2 = 1 + 1 / (∑ m, q 1 m - 1) := by simpa using plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (fun _ => 0) 1
  have e1 := plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (n 1) 0
  have e3 := plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (n 1) 1
  rw [(S.face 1 0 (by decide)).2, S.one, sub_self, zero_div] at e1
  rw [S.one] at e3
  have E0 : P q 1 0 - 1 / (∑ m, q 1 m - 1) ≤ P q 0 0 := by linarith
  refine edge_climb L q1 q2 ?_ ?_ q3 q6.le hW
  · rw [← Shape.P_diag S]
    have := mul_le_mul_of_nonneg_right E0 R1.le
    rwa [sub_mul, P_mul S, one_div_mul_cancel R1.ne'] at this
  · have k : (1 - ∑ m, n 1 m * q 1 m) / (∑ m, q 1 m - 1) < (1 - n 1 0) / (∑ m, q 1 m - 1) := by
      rw [show (1 - n 1 0) / (∑ m, q 1 m - 1) = (1 - n 1 0) * (1 / (∑ m, q 1 m - 1)) by ring]
      linarith [mul_nonneg (sub_pos.2 (S.face 1 0 (by decide)).1).le (sub_nonneg.2 E0), mul_pos (sub_pos.2 (S.face 1 2 (by decide)).1) (sub_pos.2 h1)]
    linarith [(div_lt_div_iff_of_pos_right R1).1 k]

/-- **Both inequalities point to row `1`.** -/
theorem inward (q1 : 1 ≤ q 1 0) (q2 : 1 ≤ q 1 2) (h1 : P q 0 2 < P q 1 2) (h2 : P q 2 0 < P q 1 0) (h3 : P q 2 0 - P q 0 0 ≤ P q 0 2 - P q 2 2) (h4 : 1 ≤ P q 0 0 + P q 1 1 + P q 0 2) :
    IsLocallyRupert (univ.image x) := by
  have S := L.S
  have R := Shape.R_pos S 1
  have tot : P q 1 0 + P q 1 1 + P q 1 2 = 1 + 1 / (∑ m, q 1 m - 1) := by simpa using plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (fun _ => 0) 1
  have e1 := plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (n 1) 0
  have e2 := plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (n 1) 2
  have e3 := plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (n 1) 1
  rw [(S.face 1 0 (by decide)).2, S.one, sub_self, zero_div] at e1
  rw [(S.face 1 2 (by decide)).2, S.one, sub_self, zero_div] at e2
  rw [S.one] at e3
  have al := sub_pos.2 (S.face 1 0 (by decide)).1
  have be := sub_pos.2 (S.face 1 2 (by decide)).1
  have X := sub_pos.2 (Shape.P_lt S (l := 2) (m := 0) (by decide))
  have ab : 1 - n 1 2 ≤ 1 - n 1 0 := by
    refine le_of_mul_le_mul_right ?_ X
    linarith [mul_nonneg be.le (sub_nonneg.2 h3)]
  have k0 : 0 ≤ P q 0 0 - (P q 1 0 - 1 / (∑ m, q 1 m - 1)) := by linarith
  have v1 : q 1 0 - 1 ≤ c 0 * (∑ m, q 1 m - 1) := by
    rw [← Shape.P_diag S]
    have := mul_le_mul_of_nonneg_right (sub_nonneg.1 k0) R.le
    rwa [sub_mul, P_mul S, one_div_mul_cancel R.ne'] at this
  have ed : (1 - n 1 0) / (∑ m, q 1 m - 1) = (1 - n 1 0) * (1 / (∑ m, q 1 m - 1)) := by ring
  have v2 : n 1 0 ≤ ∑ m, n 1 m * q 1 m := by
    have : (1 - ∑ m, n 1 m * q 1 m) / (∑ m, q 1 m - 1) ≤ (1 - n 1 0) / (∑ m, q 1 m - 1) := by
      rw [ed]
      linarith [mul_nonneg (sub_nonneg.2 ab) k0, mul_nonneg be.le (by linarith : 0 ≤ P q 0 0 - (P q 1 0 - 1 / (∑ m, q 1 m - 1)) - (P q 1 2 - P q 0 2))]
    linarith [(div_le_div_iff_of_pos_right R).1 this]
  have V := edge_view S L.hh (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) q1 v1 v2
  rcases le_or_gt 1 (q 2 1) with q5 | q5
  · -- both heights
    obtain ⟨r, hr⟩ : ∃ r : Fin 3 → ℝ, r = fun m => q 1 m - if m = 0 then 1 else 0 := ⟨_, rfl⟩
    rw [← hr] at V
    obtain ⟨r1, r2⟩ := V.pos S.c_pos (by decide) (by decide) (by decide)
    have y0 := mul_nonneg V.n0 (L.W 0).le
    have y1 := mul_pos r1 (L.W 1)
    have y2 := mul_pos r2 (L.W 2)
    refine unimodal_view L V ?_ ?_
    · linarith [mul_nonneg (S.pos 2 0).le y0, mul_nonneg (sub_nonneg.2 q5) y1.le, mul_pos (S.pos 2 2) y2]
    · linarith [mul_nonneg (S.pos 1 0).le y0, mul_nonneg (sub_nonneg.2 q2) y2.le, mul_pos (S.pos 1 1) y1]
  · refine diagonal L q1 q2 h2.le (fun q1' => ⟨_, V, by simpa using q1'⟩) fun _ => ?_
    have b : 1 < P q 2 2 + P q 2 0 := by
      have := Shape.R_pos S 2
      rw [P, P, ← add_div, lt_div_iff₀ this, Fin.sum_univ_three]; linarith
    have := P_pos S 1 1
    have : (1 - ∑ m, n 1 m * q 1 m) / (∑ m, q 1 m - 1) < (1 - n 1 0) / (∑ m, q 1 m - 1) := by
      rw [ed]
      linarith [mul_nonneg (sub_nonneg.2 ab) k0, mul_pos be (by linarith : 0 < P q 0 0 - (P q 1 0 - 1 / (∑ m, q 1 m - 1)) - (P q 1 2 - P q 0 2))]
    linarith [(div_lt_div_iff_of_pos_right R).1 this]

/-- **One inequality points to row `1` and the other one away from it.** -/
theorem mixed (q1 : 1 ≤ q 1 0) (q2 : 1 ≤ q 1 2) (h1 : P q 1 2 ≤ P q 0 2) (h2 : P q 2 0 ≤ P q 1 0) : IsLocallyRupert (univ.image x) := by
  have S := L.S
  have R1 := Shape.R_pos S 1
  refine diagonal L q1 q2 h2 (fun q1' => ?_) fun q1' => ?_
  · have s1 := two_le S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) 1 q1
    obtain ⟨r, B⟩ := exists_between (z := 0) (q := q) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (Shape.R_pos S) le_rfl zero_le_one (by linarith [Shape.P_lt S (l := 0) (m := 1) (by decide)]) (by linarith) (by linarith) (P_pos S 0 0)
    refine ⟨r, B.view S L.hh (by decide) (by decide) (by decide), ?_⟩
    rcases B.tie with e | ⟨e1, e2⟩
    · rw [e]; exact P_pos S 0 0
    · have : P q 1 1 + P q 1 2 < 1 := by
        rw [P, P, ← add_div, div_lt_one R1, Fin.sum_univ_three]; linarith
      linarith [B.sum]
  · have pl0 := plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (n 1) 0
    have pl1 := plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (n 1) 1
    rw [(S.face 1 0 (by decide)).2, S.one, sub_self, zero_div] at pl0
    rw [S.one] at pl1
    have a0 := mul_pos (sub_pos.2 (S.face 1 0 (by decide)).1) (P_pos S 0 0)
    have a2 := mul_nonneg (sub_pos.2 (S.face 1 2 (by decide)).1).le (sub_nonneg.2 h1)
    have k : (1 - ∑ m, n 1 m * q 1 m) / (∑ m, q 1 m - 1) < (1 - n 1 0) / (∑ m, q 1 m - 1) := by
      have : (1 - n 1 0) * P q 1 0 = (1 - n 1 0) / (∑ m, q 1 m - 1) := by rw [P, q1']; ring
      linarith
    linarith [(div_lt_div_iff_of_pos_right R1).1 k]

end Views

/-! ## All orders of the indices -/

/-- We can assume that the indices are `0`, `1`, `2`. -/
theorem localize (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (main : ∀ π : Equiv.Perm (Fin 3), π 0 = i → π 1 = j → π 2 = k → ∀ p' x T F G m, Low p' (fun a b => q (π a) (π b)) (fun a b => n (π a) (π b)) (c ∘ π) (h ∘ π) (t ∘ π) x T F G m → IsLocallyRupert (univ.image x)) :
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ univ.image fun i => ∑ m, q i m • p m) := by
  obtain ⟨π, e0, e1, e2⟩ := exists_perm hij hjk hik
  have ht' : ∑ m, (t ∘ π) m < 1 := by rwa [show ∑ m, (t ∘ π) m = ∑ m, t m from Equiv.sum_comp π t]
  have h0' : ∀ l, 0 ≤ (t ∘ π) l := fun l => h0 _
  have hh' : ∀ i, (h ∘ π) i < 1 ∧ ∑ m, (h ∘ π) m * q (π i) (π m) = 1 := fun i => ⟨(hh _).1, by rw [← (hh (π i)).2]; exact Equiv.sum_comp π fun j => h j * q (π i) j⟩
  refine image_low ht ?_
  rw [← points_perm _ _ π]
  have eq : (fun a b => low q t (π a) (π b)) = low (fun a b => q (π a) (π b)) (t ∘ π) := by
    ext a b
    rw [low, low, Equiv.sum_comp π fun m => q (π a) m, show ∑ m, (t ∘ π) m = ∑ m, t m from Equiv.sum_comp π t]; rfl
  have ep : (fun m => p m - ∑ l, t l • p l) ∘ π = fun m => (p ∘ π) m - ∑ l, (t ∘ π) l • (p ∘ π) l := by
    ext1 m
    rw [show ∑ l, (t ∘ π) l • (p ∘ π) l = ∑ l, t l • p l from Equiv.sum_comp π fun l => t l • p l]; rfl
  rw [eq, ep]
  refine of_det_pos (fun p' => ∃ p₀ : Fin 3 → ℝ³, LinearIndependent ℝ p₀ ∧ (∀ l m, l ≠ m → ⟪p₀ l, p₀ m⟫ = 0) ∧ p' = fun m => p₀ m - ∑ l, (t ∘ π) l • p₀ l) ?_ ?_
    (low_independent (hp.comp _ π.injective) ht') ⟨p ∘ π, hp.comp _ π.injective, fun l m h => hr _ _ (π.injective.ne h), rfl⟩
  · rintro _ ⟨p₀, a, b, rfl⟩
    refine ⟨fun i => -p₀ i, ?_, fun l m h => by rw [inner_neg_neg]; exact b l m h, ?_⟩
    · convert a.units_smul fun _ => (-1 : ℝˣ) using 1
      ext1 i; simp
    · ext1 i; simp only [smul_neg, sum_neg_distrib]; abel
  · rintro _ ⟨p₀, a, b, rfl⟩ hD
    obtain ⟨T, F, G, m, M⟩ := exists_model (p := fun m => p₀ m - ∑ l, (t ∘ π) l • p₀ l) (h := hl (h ∘ π) (t ∘ π)) (low_shape (S.perm π) h0' ht') (low_top hh' h0' ht') hD
    rw [← image_pts]
    exact main π e0 e1 e2 p₀ _ T F G m ⟨M, S.perm π, hh', b, fun l => real_inner_self_pos.2 (a.ne_zero l), h0', ht', sub_zero _, sub_zero _, sub_zero _⟩

/-- **A full large row.** The two conditions exclude one region each. -/
theorem full_row (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : 1 ≤ q j i) (q2 : 1 ≤ q j k)
    (H1 : q i k ≤ 1 ∧ q k i ≤ 1 ∨ 1 ≤ q i j ∨ 1 ≤ q k j ∨ P q i k ≤ P q j k ∨ P q k i ≤ P q j i)
    (H2 : 1 ≤ q i k ∨ 1 ≤ q k i ∨ P q j k ≤ P q i k ∨ P q j i ≤ P q k i ∨ 1 ≤ P q i i + P q j j + P q i k ∨ 1 ≤ P q k k + P q j j + P q k i) :
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ univ.image fun i => ∑ m, q i m • p m) := by
  have loc := fun {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) => localize (i := i) (j := j) (k := k) hp S hh hr h0 ht hij hjk hik
  have mix : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j i → 1 ≤ q j k → P q j k ≤ P q i k → P q k i ≤ P q j i →
      IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ univ.image fun i => ∑ m, q i m • p m) := by
    intro i j k hij hjk hik q1 q2 h1 h2
    refine loc hij hjk hik ?_
    rintro π rfl rfl rfl p' x T F G m L
    exact mixed L q1 q2 (by rwa [P_perm, P_perm]) (by rwa [P_perm, P_perm])
  rcases le_or_gt (P q j k) (P q i k) with a1 | a1 <;> rcases le_or_gt (P q k i) (P q j i) with a2 | a2
  · exact mix hij hjk hik q1 q2 a1 a2
  · rcases le_or_gt (P q i k) (P q j k) with a3 | a3
    · exact mix hjk.symm hij.symm hik.symm q2 q1 a2.le a3
    -- both point away from row `j`
    rcases le_or_gt 1 (q k j) with q3 | q3
    · exact three_low hp S hh hr hij hjk hik h0 ht q1 q2 q3 (.inr a1)
    rcases le_or_gt 1 (q i j) with q4 | q4
    · exact three_low hp S hh hr hjk.symm hij.symm hik.symm h0 ht q2 q1 q4 (.inr a2.le)
    obtain ⟨q5, q6⟩ : q i k ≤ 1 ∧ q k i ≤ 1 := by
      rcases H1 with H | H | H | H | H
      · exact H
      all_goals linarith
    rcases one_order S hij hjk hik a3 a2 q4 q3 with N | N
    · refine loc hij hjk hik ?_
      rintro π rfl rfl rfl p' x T F G m L
      exact outward L q1 q2 (by rwa [P_perm, P_perm]) (by rwa [P_perm, P_perm]) q6 q5 q4 q3 N
    · refine loc hjk.symm hij.symm hik.symm ?_
      rintro π rfl rfl rfl p' x T F G m L
      exact outward L q2 q1 (by rwa [P_perm, P_perm]) (by rwa [P_perm, P_perm]) q5 q6 q3 q4 N
  · rcases le_or_gt (P q j i) (P q k i) with a3 | a3
    · exact mix hjk.symm hij.symm hik.symm q2 q1 a3 a1.le
    -- both point to row `j`
    by_cases large : 1 ≤ q k j ∧ 1 ≤ q k i ∨ 1 ≤ q i j ∧ 1 ≤ q i k
    · rcases large with ⟨q3, q4⟩ | ⟨q3, q4⟩
      · exact three_low hp S hh hr hij hjk hik h0 ht q1 q2 q3 (.inl q4)
      · exact three_low hp S hh hr hjk.symm hij.symm hik.symm h0 ht q2 q1 q3 (.inl q4)
    have small : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → q i j < 1 → 1 ≤ P q i i + P q j j + P q i k := by
      intro i j k hij hjk hik q4
      have : 1 < P q i i + P q i k := by
        have := Shape.R_pos S i
        rw [P, P, ← add_div, lt_div_iff₀ this, sum_three hij hjk hik fun m => q i m]; linarith
      linarith [P_pos S j j]
    have H : 1 ≤ P q i i + P q j j + P q i k ∨ 1 ≤ P q k k + P q j j + P q k i := by
      rcases H2 with H | H | H | H | H
      · exact .inl (small hij hjk hik (lt_of_not_ge fun h => large (.inr ⟨h, H⟩)))
      · exact .inr (small hjk.symm hij.symm hik.symm (lt_of_not_ge fun h => large (.inl ⟨h, H⟩)))
      · linarith
      · linarith
      · exact H
    rcases le_total (P q k i - P q i i) (P q i k - P q k k) with D | D
    · refine loc hij hjk hik ?_
      rintro π rfl rfl rfl p' x T F G m L
      refine inward L q1 q2 ?_ ?_ ?_ ?_ <;> simp only [P_perm] <;> first | assumption | (rcases H with H | H <;> linarith)
    · refine loc hjk.symm hij.symm hik.symm ?_
      rintro π rfl rfl rfl p' x T F G m L
      refine inward L q2 q1 ?_ ?_ ?_ ?_ <;> simp only [P_perm] <;> first | assumption | (rcases H with H | H <;> linarith)
  · exact mix hjk.symm hij.symm hik.symm q2 q1 a2.le a1.le

/-! ## The statements -/

/-- **The other four coefficients are at most `1`** (one of the two in column `j` can be larger). Then the conditions of `full_row` are true. -/
theorem only_row (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : 1 ≤ q j i) (q2 : 1 ≤ q j k) (q3 : q i k ≤ 1) (q4 : q k i ≤ 1) (q5 : q i j ≤ 1 ∨ q k j ≤ 1) :
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ univ.image fun i => ∑ m, q i m • p m) := by
  have small : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → q i j ≤ 1 → 1 ≤ P q i i + P q j j + P q i k := by
    intro i j k hij hjk hik q4
    have : 1 ≤ P q i i + P q i k := by
      have := Shape.R_pos S i
      rw [P, P, ← add_div, le_div_iff₀ this, sum_three hij hjk hik fun m => q i m]; linarith
    linarith [P_pos S j j]
  exact full_row hp S hh hr h0 ht hij hjk hik q1 q2 (.inl ⟨q3, q4⟩)
    (.inr (.inr (.inr (.inr (q5.imp (small hij hjk hik) (small hjk.symm hij.symm hik.symm))))))

theorem _root_.MinimalityExtra.fullLargeRowBelowRightAnglesIsLocallyRupert : FullLargeRowBelowRightAnglesIsLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ hp S hH hr h0 ht hij hjk hik q1 q2 H1 H2 => full_row hp (shape_of S) hH hr h0 ht hij hjk hik q1 q2 H1 H2

theorem _root_.MinimalityExtra.rightAngledTipWithFullLargeRowIsLocallyRupert : RightAngledTipWithFullLargeRowIsLocallyRupert := by
  intro p q b c H i j k hp S hH hr hij hjk hik q1 q2 a H1 H2
  have := full_row (t := fun _ => 0) hp (shape_of S) hH hr (fun _ => le_rfl) (by simp) hij hjk hik q1 q2 H1 H2
  simp only [zero_smul, sum_const_zero] at this
  exact this

/-! ## Examples -/

/-- Only row `1` is large, and `a 1 2 < a 0 2` and `a 1 0 < a 2 0`. -/
noncomputable def outwardRow : Fin 3 → Fin 3 → ℝ := ![![1 / 4, 3 / 4, 7 / 8], ![1, 1 / 4, 1], ![7 / 8, 3 / 4, 1 / 4]]

theorem outwardRow_faces : HasFacesAroundTheTip outwardRow ![![1, 2 / 11, -(1 / 22)], ![2 / 9, 1, 2 / 9], ![-(1 / 22), 2 / 11, 1]] ![2 / 7, 1 / 5, 2 / 7] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [outwardRow]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [outwardRow, Fin.sum_univ_three]
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [outwardRow, Fin.sum_univ_three]
  · intro i; fin_cases i <;> rfl
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [outwardRow, Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [outwardRow, Fin.sum_univ_three]

theorem outwardRow_top (l : Fin 3) : (![16 / 39, 28 / 39, 16 / 39] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![16 / 39, 28 / 39, 16 / 39] : Fin 3 → ℝ) m * outwardRow l m = 1 := by
  fin_cases l <;> norm_num [outwardRow, Fin.sum_univ_three]

/-- The conditions of `RightAngledTipWithFullLargeRowIsLocallyRupert` can be satisfied. -/
theorem outwardRow_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p outwardRow) :=
  MinimalityExtra.rightAngledTipWithFullLargeRowIsLocallyRupert p _ _ _ _ 0 1 2 hp outwardRow_faces outwardRow_top hr (by decide) (by decide) (by decide) (by norm_num [outwardRow]) (by norm_num [outwardRow])
    (.inl ⟨by norm_num [outwardRow], by norm_num [outwardRow]⟩) (.inr (.inr (.inl (by norm_num [outwardRow, Fin.sum_univ_three]))))

/-- Only row `1` is large, and `a 0 2 < a 1 2` and `a 2 0 < a 1 0`. -/
noncomputable def inwardRow : Fin 3 → Fin 3 → ℝ := ![![1 / 2, 7 / 8, 7 / 8], ![1, 1 / 4, 1], ![7 / 8, 7 / 8, 1 / 2]]

theorem inwardRow_faces : HasFacesAroundTheTip inwardRow ![![1, 1 / 6, -(1 / 24)], ![1 / 11, 1, 1 / 11], ![-(1 / 24), 1 / 6, 1]] ![2 / 5, 1 / 5, 2 / 5] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [inwardRow]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [inwardRow, Fin.sum_univ_three]
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [inwardRow, Fin.sum_univ_three]
  · intro i; fin_cases i <;> rfl
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [inwardRow, Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [inwardRow, Fin.sum_univ_three]

theorem inwardRow_top (l : Fin 3) : (![4 / 9, 4 / 9, 4 / 9] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![4 / 9, 4 / 9, 4 / 9] : Fin 3 → ℝ) m * inwardRow l m = 1 := by
  fin_cases l <;> norm_num [inwardRow, Fin.sum_univ_three]

/-- The conditions of `RightAngledTipWithFullLargeRowIsLocallyRupert` can be satisfied. -/
theorem inwardRow_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p inwardRow) :=
  MinimalityExtra.rightAngledTipWithFullLargeRowIsLocallyRupert p _ _ _ _ 0 1 2 hp inwardRow_faces inwardRow_top hr (by decide) (by decide) (by decide) (by norm_num [inwardRow]) (by norm_num [inwardRow])
    (.inl ⟨by norm_num [inwardRow], by norm_num [inwardRow]⟩) (.inr (.inr (.inr (.inr (.inl (by norm_num [inwardRow, Fin.sum_univ_three]))))))

/-- The tip is on the outline of the view, and `a 1 2 = a 0 2` and `a 2 0 < a 1 0`. -/
noncomputable def tipView : Fin 3 → Fin 3 → ℝ := ![![1 / 2, 3 / 4, 1], ![1, 1 / 4, 1], ![1, 7 / 8, 1 / 2]]

theorem tipView_faces : HasFacesAroundTheTip tipView ![![1, 0, 0], ![0, 1, 1 / 4], ![0, 0, 1]] ![2 / 5, 1 / 5, 4 / 11] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [tipView]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [tipView, Fin.sum_univ_three]
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [tipView, Fin.sum_univ_three]
  · intro i; fin_cases i <;> rfl
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [tipView, Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [tipView, Fin.sum_univ_three]

theorem tipView_top (l : Fin 3) : (![2 / 5, 2 / 5, 1 / 2] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![2 / 5, 2 / 5, 1 / 2] : Fin 3 → ℝ) m * tipView l m = 1 := by
  fin_cases l <;> norm_num [tipView, Fin.sum_univ_three]

/-- The conditions of `RightAngledTipWithFullLargeRowIsLocallyRupert` can be satisfied. -/
theorem tipView_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p tipView) :=
  MinimalityExtra.rightAngledTipWithFullLargeRowIsLocallyRupert p _ _ _ _ 0 1 2 hp tipView_faces tipView_top hr (by decide) (by decide) (by decide) (by norm_num [tipView]) (by norm_num [tipView])
    (.inl ⟨by norm_num [tipView], by norm_num [tipView]⟩) (.inl (by norm_num [tipView]))

/-- The conditions of `FullLargeRowBelowRightAnglesIsLocallyRupert` can be satisfied. -/
theorem outwardRow_low (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) :
    IsLocallyRupert ({∑ l, (1 / 4 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, outwardRow l m • p m) :=
  MinimalityExtra.fullLargeRowBelowRightAnglesIsLocallyRupert p _ _ _ _ (fun _ => 1 / 4) 0 1 2 hp outwardRow_faces outwardRow_top hr quarter quarter_sum (by decide) (by decide) (by decide)
    (by norm_num [outwardRow]) (by norm_num [outwardRow]) (.inl ⟨by norm_num [outwardRow], by norm_num [outwardRow]⟩) (.inr (.inr (.inl (by norm_num [outwardRow, Fin.sum_univ_three]))))

end MinimalityExtra.FullLargeRow
