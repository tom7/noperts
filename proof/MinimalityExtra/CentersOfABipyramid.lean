module

public import MinimalityExtra.AnglesOfABipyramid
public import MinimalityExtra.TwoWalls
public import MinimalityExtra.QuadOutline
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# Quadrilateral outlines around the vertices of a pentagon

Proofs of `OutlinesOnBothSidesOfAVertexGiveAView` and `BipyramidHasTwoNeighboringQuadOutlines`.

- `cone`, `agree`, `opposite`: Two faces with a common edge are both visible or both hidden, if the edge is inside the outline. Exactly one is visible, if the edge is a side of the outline.
- `Bal`: A bipyramid whose vertex `0` separates `1`, `2` from `3`, `4`. `Bal.mirror`, `Bal.swap`: The other direction of the pentagon, and the apexes exchanged.
- `Cen`: The outline `3 5 0 6`. `Bal.signs`: The visible faces.
- `Bal.half`: The first view, without the last sign. `Bal.views`: One of the two views exists.
- `Bal.pair`: The outlines around `4` and `1` do not both occur, if there is a wrong order and none of the four views exists.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.CentersOfABipyramid

open Minimality.TricappedViews (on off off' Side gram det3_eq_zero)
open PlaneThroughTwoEdges (outer_of)
open EdgeViewOfABipyramid (rename)
open Minimality.QuadOutline (exists_two)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {u : ℝ³}

/-! ### The faces next to an edge -/

/-- `y` is between `a` and `b` in the projection along `u`. -/
theorem cone {m1 m2 n a b y : ℝ³} (u0 : u ≠ 0) (h1 : ⟪m1, u⟫ = 0) (h2 : ⟪m2, u⟫ = 0) (hn : ⟪n, u⟫ = 0) (a1 : ⟪m1, a⟫ = 0) (b1 : ⟪m1, b⟫ < 0) (y1 : ⟪m1, y⟫ < 0)
    (b2 : ⟪m2, b⟫ = 0) (a2 : ⟪m2, a⟫ < 0) (y2 : ⟪m2, y⟫ < 0) (na : ⟪n, a⟫ ≤ 0) (nb : ⟪n, b⟫ ≤ 0) (nab : ⟪n, a⟫ + ⟪n, b⟫ < 0) : ⟪n, y⟫ < 0 := by
  have g := gram m1 m2 n a b y
  rw [det3_eq_zero u0 h1 h2 hn, a1, b2] at g
  have p := mul_pos_of_neg_of_neg b1 a2
  have p1 := mul_pos_of_neg_of_neg b1 y2
  have p2 := mul_pos_of_neg_of_neg y1 a2
  by_contra! h
  have k := mul_nonneg p.le h
  have k1 := mul_nonneg p1.le (neg_nonneg.2 na)
  have k2 := mul_nonneg p2.le (neg_nonneg.2 nb)
  rcases na.lt_or_eq with na | na
  · linarith [mul_pos p1 (neg_pos.2 na)]
  · linarith [mul_pos p2 (show 0 < -⟪n, b⟫ by linarith)]

variable {t t' : Finset (Fin 7)} {F G : ℝ³}

theorem agree (u0 : u ≠ 0) {p a b : Fin 7} (A : Side x u p a) (B : Side x u p b) (y : Fin 7) (hF : IsOuterNormal x t F) (hG : IsOuterNormal x t' G)
    (h : (p ∈ t ∧ y ∈ t ∧ p ∈ t' ∧ y ∈ t') ∧ (a ∉ t ∨ b ∉ t) ∧ (a ∉ t' ∨ b ∉ t') ∧ (a ≠ p ∧ b ≠ p ∧ y ≠ p ∧ a ≠ b ∧ y ≠ a ∧ y ≠ b) := by decide) : 0 < ⟪F, u⟫ * ⟪G, u⟫ := by
  obtain ⟨⟨pt, yt, pt', yt'⟩, h1, h2, ap, bp, yp, ab, ya, yb⟩ := h
  obtain ⟨m1, u1, a1, s1⟩ := A
  obtain ⟨m2, u2, b2, s2⟩ := B
  have le : ∀ {t : Finset (Fin 7)} {F : ℝ³}, IsOuterNormal x t F → p ∈ t → ∀ i, ⟪F, x i - x p⟫ ≤ 0 := fun h hp i => Minimality.TricappedViews.le h i p hp
  have lt : ∀ {t : Finset (Fin 7)} {F : ℝ³}, IsOuterNormal x t F → p ∈ t → (a ∉ t ∨ b ∉ t) → ⟪F, x a - x p⟫ + ⟪F, x b - x p⟫ < 0 := fun h hp hh => by
    rcases hh with hh | hh
    · linarith [off h a p hh hp, le h hp b]
    · linarith [off h b p hh hp, le h hp a]
  have key : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → 0 < α + β → α * ⟪F, u⟫ + β * ⟪G, u⟫ = 0 → False := fun α β α0 β0 αβ e => by
    have ev : ∀ z, ⟪α • F + β • G, z⟫ = α * ⟪F, z⟫ + β * ⟪G, z⟫ := fun z => by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have := cone (n := α • F + β • G) u0 u1 u2 (by rw [ev, e]) a1 (s1 b bp ab.symm) (s1 y yp ya) b2 (s2 a ap ab) (s2 y yp yb)
      (by rw [ev]; linarith [mul_nonneg α0 (neg_nonneg.2 (le hF pt a)), mul_nonneg β0 (neg_nonneg.2 (le hG pt' a))])
      (by rw [ev]; linarith [mul_nonneg α0 (neg_nonneg.2 (le hF pt b)), mul_nonneg β0 (neg_nonneg.2 (le hG pt' b))])
      (by
        rw [ev, ev]
        rcases α0.lt_or_eq with h | h
        · linarith [mul_pos h (neg_pos.2 (lt hF pt h1)), mul_nonneg β0 (neg_pos.2 (lt hG pt' h2)).le]
        · linarith [mul_nonneg α0 (neg_pos.2 (lt hF pt h1)).le, mul_pos (show 0 < β by linarith) (neg_pos.2 (lt hG pt' h2))])
    rw [ev, on hF y p yt pt, on hG y p yt' pt'] at this
    simp at this
  rcases lt_trichotomy ⟪F, u⟫ 0 with f | f | f
  · rcases lt_or_ge ⟪G, u⟫ 0 with g | g
    · exact mul_pos_of_neg_of_neg f g
    · exact (key ⟪G, u⟫ (-⟪F, u⟫) g (by linarith) (by linarith) (by ring)).elim
  · exact (key 1 0 (by norm_num) le_rfl (by norm_num) (by rw [f]; ring)).elim
  · rcases lt_or_ge 0 ⟪G, u⟫ with g | g
    · exact mul_pos f g
    · exact (key (-⟪G, u⟫) ⟪F, u⟫ (by linarith) f.le (by linarith) (by ring)).elim

theorem opposite (hx : Function.Injective x) {p b : Fin 7} (S : Side x u p b) (f g : Fin 7) (hF : IsOuterNormal x t F) (hG : IsOuterNormal x t' G)
    (h : (p ∈ t ∧ b ∈ t ∧ p ∈ t' ∧ b ∈ t') ∧ (f ∈ t ∧ f ∉ t' ∧ g ∈ t' ∧ g ∉ t) ∧ b ≠ p := by decide) (F0 : 0 < ⟪F, u⟫) : ⟪G, u⟫ < 0 := by
  obtain ⟨⟨pt, bt, pt', bt'⟩, ⟨ft, ft', gt', gt⟩, bp⟩ := h
  obtain ⟨m, u1, e1, s1⟩ := S
  have e := gram m F G (x f - x p) (x g - x p) u
  rw [det3_eq_zero (sub_ne_zero.2 (hx.ne bp)) e1 (on hF b p bt pt) (on hG b p bt' pt'), on hF f p ft pt, on hG g p gt' pt', u1] at e
  have k1 := mul_pos_of_neg_of_neg (s1 f (by rintro rfl; exact ft' pt') (by rintro rfl; exact ft' bt')) (off hF g p gt pt)
  have k2 := mul_pos_of_neg_of_neg (s1 g (by rintro rfl; exact gt pt) (by rintro rfl; exact gt bt)) (off hG f p ft' pt')
  by_contra! h
  linarith [mul_nonneg k1.le h, mul_pos k2 F0]

/-! ### A balanced vertex -/

/-- A bipyramid such that the plane of `0`, `5`, `6` separates `1` and `2` from `3` and `4`. -/
structure Bal (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop where
  a0 : IsOuterNormal x {0, 1, 5} (U 0)
  a1 : IsOuterNormal x {1, 2, 5} (U 1)
  a2 : IsOuterNormal x {2, 3, 5} (U 2)
  a3 : IsOuterNormal x {3, 4, 5} (U 3)
  a4 : IsOuterNormal x {0, 4, 5} (U 4)
  b0 : IsOuterNormal x {0, 1, 6} (V 0)
  b1 : IsOuterNormal x {1, 2, 6} (V 1)
  b2 : IsOuterNormal x {2, 3, 6} (V 2)
  b3 : IsOuterNormal x {3, 4, 6} (V 3)
  b4 : IsOuterNormal x {0, 4, 6} (V 4)
  o1 : 0 < det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0)
  o4 : 0 < det3 (x 5 - x 0) (x 6 - x 0) (x 4 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0)

/-- The other direction of the pentagon. -/
def ρ : Fin 7 → Fin 7 := ![0, 4, 3, 2, 1, 5, 6]

/-- The apexes are exchanged. -/
def τ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 6, 5]

theorem Bal.mirror (W : Bal x U V) : Bal (fun i => x (ρ i)) ![U 4, U 3, U 2, U 1, U 0] ![V 4, V 3, V 2, V 1, V 0] :=
  ⟨rename W.a4 ρ (by decide), rename W.a3 ρ (by decide), rename W.a2 ρ (by decide), rename W.a1 ρ (by decide), rename W.a0 ρ (by decide),
    rename W.b4 ρ (by decide), rename W.b3 ρ (by decide), rename W.b2 ρ (by decide), rename W.b1 ρ (by decide), rename W.b0 ρ (by decide), W.o4, W.o1⟩

theorem Bal.swap (W : Bal x U V) : Bal (fun i => x (τ i)) V U := by
  have sw : ∀ i, det3 (x 6 - x 0) (x 5 - x 0) (x i - x 0) = -det3 (x 5 - x 0) (x 6 - x 0) (x i - x 0) := fun i => by simp only [det3]; ring
  refine ⟨rename W.b0 τ (by decide), rename W.b1 τ (by decide), rename W.b2 τ (by decide), rename W.b3 τ (by decide), rename W.b4 τ (by decide),
    rename W.a0 τ (by decide), rename W.a1 τ (by decide), rename W.a2 τ (by decide), rename W.a3 τ (by decide), rename W.a4 τ (by decide), ?_, ?_⟩
  · change 0 < det3 (x 6 - x 0) (x 5 - x 0) (x 1 - x 0) * det3 (x 6 - x 0) (x 5 - x 0) (x 2 - x 0)
    rw [sw, sw, neg_mul_neg]; exact W.o1
  · change 0 < det3 (x 6 - x 0) (x 5 - x 0) (x 4 - x 0) * det3 (x 6 - x 0) (x 5 - x 0) (x 3 - x 0)
    rw [sw, sw, neg_mul_neg]; exact W.o4

/-- Four sides `bp`, `pd`, `dq`, `qb`. -/
structure Cen (x : Fin 7 → ℝ³) (b d p q : Fin 7) (u : ℝ³) : Prop where
  u0 : u ≠ 0
  bp : Side x u b p
  dp : Side x u d p
  bq : Side x u b q
  dq : Side x u d q

theorem cen_of {b p d q : Fin 7} (h : HasOutline x u ![b, p, d, q]) : Cen x b d p q u := by
  obtain ⟨hu, h⟩ := h
  have h1 : Side x u b p := h 0
  have h2 : Side x u p d := h 1
  have h3 : Side x u d q := h 2
  have h4 : Side x u q b := h 3
  exact ⟨hu, h1, h2.symm, h4.symm, h3⟩

theorem side_comp {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) {a b : Fin 7} (h : Side x u (σ a) (σ b)) : Side (fun i => x (σ i)) u a b := by
  obtain ⟨m, h1, h2, h3⟩ := h
  exact ⟨m, h1, h2, fun j ja jb => h3 _ (hσ.ne ja) (hσ.ne jb)⟩

theorem Cen.comp {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) {b d p q : Fin 7} (C : Cen x (σ b) (σ d) (σ p) (σ q) u) : Cen (fun i => x (σ i)) b d p q u :=
  ⟨C.u0, side_comp hσ C.bp, side_comp hσ C.dp, side_comp hσ C.bq, side_comp hσ C.dq⟩

theorem Cen.swap {b d p q : Fin 7} (C : Cen x b d p q u) : Cen x b d q p u := ⟨C.u0, C.bq, C.dq, C.bp, C.dp⟩
theorem Cen.flip {b d p q : Fin 7} (C : Cen x b d p q u) : Cen x d b p q u := ⟨C.u0, C.dp, C.bp, C.dq, C.bq⟩

theorem Cen.neg {b d p q : Fin 7} (C : Cen x b d p q u) : Cen x b d p q (-u) := by
  have n : ∀ {i j}, Side x u i j → Side x (-u) i j := fun ⟨m, h, h'⟩ => ⟨m, by rw [inner_neg_right, h, neg_zero], h'⟩
  exact ⟨neg_ne_zero.2 C.u0, n C.bp, n C.dp, n C.bq, n C.dq⟩

/-- In the view `w`, the faces at `4` are hidden, and those at the sides `01` and `23` are visible. -/
structure Signs (U V : Fin 5 → ℝ³) (w : ℝ³) : Prop where
  u0 : 0 < ⟪U 0, w⟫
  v0 : 0 < ⟪V 0, w⟫
  u2 : 0 < ⟪U 2, w⟫
  v2 : 0 < ⟪V 2, w⟫
  v3 : ⟪V 3, w⟫ < 0
  v4 : ⟪V 4, w⟫ < 0

theorem Bal.inj (W : Bal x U V) : Function.Injective x := by
  obtain ⟨s, H⟩ := AnglesOfABipyramid.bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
  exact H.hx

theorem Bal.signs (W : Bal x U V) (C : Cen x 3 0 5 6 u) : ∃ w, Signs U V w := by
  have key : ∀ {u}, Cen x 3 0 5 6 u → 0 < ⟪U 0, u⟫ → Signs U V u := fun {u} C h0 => by
    have p : ∀ {a b : ℝ}, 0 < a * b → 0 < a → 0 < b := fun h ha => pos_of_mul_pos_right h ha.le
    have n : ∀ {a b : ℝ}, 0 < a * b → a < 0 → b < 0 := fun h ha => neg_of_mul_pos_right h ha.le
    have h1 := p (agree C.u0 C.bp.symm C.dp.symm 1 W.a0 W.a1) h0
    have h2 := p (agree C.u0 C.bp.symm C.dp.symm 2 W.a1 W.a2) h1
    have k0 := p (agree C.u0 C.dp C.dq 1 W.a0 W.b0) h0
    have k1 := p (agree C.u0 C.bq.symm C.dq.symm 1 W.b0 W.b1) k0
    have k2 := p (agree C.u0 C.bq.symm C.dq.symm 2 W.b1 W.b2) k1
    have k4 := opposite W.inj C.dq 1 4 W.b0 W.b4 (F0 := k0)
    have k3 := n (agree C.u0 C.bq.symm C.dq.symm 4 W.b4 W.b3) k4
    exact ⟨h0, k0, h2, k2, k3, k4⟩
  rcases lt_trichotomy ⟪U 0, u⟫ 0 with h | h | h
  · exact ⟨-u, key C.neg (by rw [inner_neg_right]; linarith)⟩
  · have := agree C.u0 C.dp C.dq 1 W.a0 W.b0
    rw [h, zero_mul] at this; exact (lt_irrefl _ this).elim
  · exact ⟨u, key C h⟩

/-! ### Coordinates -/

/-- Coordinates with the origin `0`. -/
structure Num (x : Fin 7 → ℝ³) (J c k i d f a b m : ℝ) : Prop where
  hA : x 2 - x 0 = J • (x 5 - x 0) + c • (x 1 - x 0) + k • (x 6 - x 0)
  hB : x 3 - x 0 = i • (x 5 - x 0) + (-d) • (x 1 - x 0) + f • (x 6 - x 0)
  hC : x 4 - x 0 = a • (x 5 - x 0) + (-b) • (x 1 - x 0) + m • (x 6 - x 0)
  J0 : 0 < J
  c0 : 0 < c
  k0 : 0 < k
  i0 : 0 < i
  d0 : 0 < d
  f0 : 0 < f
  b0 : 0 < b

theorem ev {n y P Q R : ℝ³} {p q r : ℝ} (h : y = p • P + q • Q + r • R) : ⟪n, y⟫ = p * ⟪n, P⟫ + q * ⟪n, Q⟫ + r * ⟪n, R⟫ := by
  rw [h]; simp only [inner_add_right, real_inner_smul_right]

theorem pos_of {y n z : ℝ} (h : z = y * n) (hz : z < 0) (hn : n < 0) : 0 < y := by
  by_contra! hy
  linarith [mul_nonneg_of_nonpos_of_nonpos hy hn.le]

theorem eqv {n : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∈ t := by decide) (hj : j ∈ t := by decide) : ⟪n, x i - x 0⟫ = ⟪n, x j - x 0⟫ := by
  rw [inner_sub_right, inner_sub_right, (h j hj i).1 hi]

theorem ltv {n : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∉ t := by decide) (hj : j ∈ t := by decide) : ⟪n, x i - x 0⟫ < ⟪n, x j - x 0⟫ := by
  rw [inner_sub_right, inner_sub_right]; linarith [(h j hj i).2 hi]

theorem Bal.co (W : Bal x U V) (y : ℝ³) : ∃ α β γ : ℝ, y = α • (x 5 - x 0) + β • (x 1 - x 0) + γ • (x 6 - x 0) ∧ det3 (x 5 - x 0) (x 6 - x 0) y = β * det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) := by
  have D : det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) ≠ 0 := left_ne_zero_of_mul W.o1.ne'
  exact ⟨_, det3 (x 5 - x 0) (x 6 - x 0) y / det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0), _, (TwoWalls.coordinates D y).trans (by abel), (div_mul_cancel₀ _ D).symm⟩

theorem Bal.num (W : Bal x U V) : ∃ J c k i d f a b m : ℝ, Num x J c k i d f a b m := by
  obtain ⟨J, c, k, hA, dA⟩ := W.co (x 2 - x 0)
  obtain ⟨i, d, f, hB, dB⟩ := W.co (x 3 - x 0)
  obtain ⟨a, b, m, hC, dC⟩ := W.co (x 4 - x 0)
  have DD := mul_self_pos.2 (left_ne_zero_of_mul W.o1.ne')
  have o1 := W.o1
  have o4 := W.o4
  rw [dA] at o1
  rw [dB, dC] at o4
  have c0 : 0 < c := by
    by_contra! h
    nlinarith [mul_nonneg (neg_nonneg.2 h) DD.le]
  have J0 : 0 < J := by
    have := ev (n := V 0) hA; rw [on W.b0 1 0, on W.b0 6 0, mul_zero, mul_zero, add_zero, add_zero] at this
    exact pos_of this (off W.b0 2 0) (off W.b0 5 0)
  have i0 : 0 < i := by
    have := ev (n := V 0) hB; rw [on W.b0 1 0, on W.b0 6 0, mul_zero, mul_zero, add_zero, add_zero] at this
    exact pos_of this (off W.b0 3 0) (off W.b0 5 0)
  have a0 : 0 < a := by
    have := ev (n := V 0) hC; rw [on W.b0 1 0, on W.b0 6 0, mul_zero, mul_zero, add_zero, add_zero] at this
    exact pos_of this (off W.b0 4 0) (off W.b0 5 0)
  have k0 : 0 < k := by
    have := ev (n := U 0) hA; rw [on W.a0 1 0, on W.a0 5 0, mul_zero, mul_zero, zero_add, zero_add] at this
    exact pos_of this (off W.a0 2 0) (off W.a0 6 0)
  have f0 : 0 < f := by
    have := ev (n := U 0) hB; rw [on W.a0 1 0, on W.a0 5 0, mul_zero, mul_zero, zero_add, zero_add] at this
    exact pos_of this (off W.a0 3 0) (off W.a0 6 0)
  have b0 : b < 0 := by
    have := ev (n := V 4) hC; rw [on W.b4 4 0, on W.b4 6 0, mul_zero, add_zero] at this
    by_contra! h
    linarith [mul_pos a0 (neg_pos.2 (off W.b4 5 0)), mul_nonneg h (neg_pos.2 (off W.b4 1 0)).le]
  have d0 : d < 0 := by
    by_contra! h
    nlinarith [mul_nonneg (mul_nonneg (neg_pos.2 b0).le h) DD.le]
  exact ⟨J, c, k, i, -d, f, a, -b, m, hA, by rw [neg_neg]; exact hB, by rw [neg_neg]; exact hC, J0, c0, k0, i0, neg_pos.2 d0, f0, neg_pos.2 b0⟩

/-! ### The views -/

theorem view_inner (n : ℝ³) (r : ℝ) (g e : ℝ³) : ⟪n, r • g - e⟫ = r * ⟪n, g⟫ - ⟪n, e⟫ := by rw [inner_sub_right, real_inner_smul_right]

/-- The product of two numbers less than `1`, with weights. -/
theorem prod_lt {κ G H K μ ν s : ℝ} (κ0 : 0 < κ) (K0 : 0 < K) (Gκ : G < κ) (HK : H < K) (μ0 : 0 < μ) (ν0 : 0 < ν) (s0 : 0 < s) (h1 : μ * κ + ν * G = s * κ) (h2 : μ * H + ν * K = s * K) : G * H < κ * K := by
  have p := mul_pos κ0 K0
  rcases le_or_gt G 0 with g | g
  · rcases le_or_gt 0 H with h | h
    · linarith [mul_nonneg (neg_nonneg.2 g) h]
    · have q1 : 0 ≤ μ - s := by
        by_contra! h'
        linarith [mul_pos (neg_pos.2 h') κ0, mul_nonneg ν0.le (neg_nonneg.2 g)]
      have q2 : 0 < ν - s := by
        by_contra! h'
        linarith [mul_nonneg (neg_nonneg.2 h') K0.le, mul_pos μ0 (neg_pos.2 h)]
      have e : (μ * ν) * (κ * K - G * H) = (s * (μ + ν - s)) * (κ * K) := by linear_combination (-(H * μ)) * h1 + (-((s - μ) * κ)) * h2
      refine sub_pos.1 (pos_of_mul_pos_right (a := μ * ν) ?_ (mul_pos μ0 ν0).le)
      rw [e]; exact mul_pos (mul_pos s0 (by linarith)) p
  · rcases le_or_gt H 0 with h | h
    · linarith [mul_nonneg g.le (neg_nonneg.2 h)]
    · linarith [mul_pos g (sub_pos.2 HK), mul_pos (sub_pos.2 Gκ) K0]

/-- The first view, without the sign of `045`. -/
theorem Bal.half (W : Bal x U V) (C : Cen x 3 0 5 6 u) (h : ⟪V 0, x 2 - x 3⟫ < 0) : ∃ r : ℝ, 0 < r ∧ 0 < ⟪U 2, x 6 - x 0⟫ ∧ ⟪U 2, r • (x 6 - x 0) - (x 1 - x 0)⟫ = 0 ∧
    ⟪V 2, r • (x 6 - x 0) - (x 1 - x 0)⟫ < 0 ∧ 0 < ⟪V 3, r • (x 6 - x 0) - (x 1 - x 0)⟫ := by
  obtain ⟨w, S⟩ := W.signs C
  obtain ⟨J, c, k, i, d, f, a, b, m, N⟩ := W.num
  obtain ⟨p, e, g, hw, -⟩ := W.co w
  have sp : ∀ n, ⟪n, x 2 - x 3⟫ = ⟪n, x 2 - x 0⟫ - ⟪n, x 3 - x 0⟫ := fun n => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have iJ : i < J := by
    rw [sp, ev N.hA, ev N.hB, on W.b0 1 0, on W.b0 6 0] at h
    by_contra! h'
    linarith [mul_nonneg (sub_nonneg.2 h') (neg_pos.2 (off W.b0 5 0)).le]
  have p0 : p < 0 := by
    have := S.v0; rw [ev hw, on W.b0 1 0, on W.b0 6 0] at this
    by_contra! h'
    linarith [mul_nonneg h' (neg_pos.2 (off W.b0 5 0)).le]
  have g0 : g < 0 := by
    have := S.u0; rw [ev hw, on W.a0 1 0, on W.a0 5 0] at this
    by_contra! h'
    linarith [mul_nonneg h' (neg_pos.2 (off W.a0 6 0)).le]
  have e0 : 0 < e := by
    have := S.v4; rw [ev hw, on W.b4 6 0] at this
    by_contra! h'
    linarith [mul_pos (neg_pos.2 p0) (neg_pos.2 (off W.b4 5 0)), mul_nonneg (neg_nonneg.2 h') (neg_pos.2 (off W.b4 1 0)).le]
  -- the faces `235` and `236`
  have κ0 := off' W.a2 5 0
  have Gκ := ltv W.a2 6 5
  have K0 := off' W.b2 6 0
  have HK := ltv W.b2 5 6
  have eA := ev (n := U 2) N.hA
  have eB := ev (n := U 2) N.hB
  have fA := ev (n := V 2) N.hA
  have fB := ev (n := V 2) N.hB
  rw [eqv W.a2 2 5] at eA
  rw [eqv W.a2 3 5] at eB
  rw [eqv W.b2 2 6] at fA
  rw [eqv W.b2 3 6] at fB
  have su := S.u2
  have sv := S.v2
  have s3 := S.v3
  rw [ev hw] at su sv s3
  set κ := ⟪U 2, x 5 - x 0⟫
  set G := ⟪U 2, x 6 - x 0⟫
  set t := ⟪U 2, x 1 - x 0⟫
  set H := ⟪V 2, x 5 - x 0⟫
  set K := ⟪V 2, x 6 - x 0⟫
  set y := ⟪V 2, x 1 - x 0⟫
  have q : G * H < κ * K := prod_lt κ0 K0 Gκ HK (μ := d * J + c * i) (ν := d * k + c * f) (s := c + d) (add_pos (mul_pos N.d0 N.J0) (mul_pos N.c0 N.i0)) (add_pos (mul_pos N.d0 N.k0) (mul_pos N.c0 N.f0))
    (add_pos N.c0 N.d0) (by linear_combination (-d) * eA - c * eB) (by linear_combination (-d) * fA - c * fB)
  have cd : (c + d) * (G * y - t * K) = (J - i) * (κ * K - G * H) := by linear_combination G * (fB - fA) - K * (eB - eA)
  have ty : t * K < G * y := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := c + d) ?_ (add_pos N.c0 N.d0).le)
    rw [cd]; exact mul_pos (sub_pos.2 iJ) (sub_pos.2 q)
  have G0 : 0 < G := by
    by_contra! h'
    linarith [mul_pos K0 su, mul_nonneg (neg_nonneg.2 h') sv.le, mul_pos e0 (sub_pos.2 ty), mul_pos (neg_pos.2 p0) (sub_pos.2 q)]
  have t0 : 0 < t := by
    refine pos_of_mul_pos_right (a := e) ?_ e0.le
    linarith [mul_pos (neg_pos.2 p0) κ0, mul_pos (neg_pos.2 g0) G0]
  obtain ⟨r, hr⟩ : ∃ r, r = t / G := ⟨_, rfl⟩
  have rG : r * G = t := by rw [hr, div_mul_cancel₀ _ G0.ne']
  have r0 : 0 < r := by rw [hr]; exact div_pos t0 G0
  refine ⟨r, r0, G0, by rw [view_inner]; linarith, ?_, ?_⟩
  · rw [view_inner]
    have : 0 < G * (y - r * K) := by linarith [congrArg (· * K) rG]
    linarith [pos_of_mul_pos_right this G0.le]
  · have g3 := off' W.b3 6 0
    have l3 := ltv W.b3 5 6
    rw [view_inner]
    set g3' := ⟪V 3, x 6 - x 0⟫
    have T : 0 < e * r + p + g := by
      refine pos_of_mul_pos_right (a := G) ?_ G0.le
      linarith [congrArg (e * ·) rG, mul_pos (neg_pos.2 p0) (sub_pos.2 Gκ)]
    refine pos_of_mul_pos_right (a := e) ?_ e0.le
    linarith [mul_pos g3 T, mul_pos (neg_pos.2 p0) (sub_pos.2 l3)]

/-- There is a view `r • g - e` with these signs. -/
def Lab (n0 n1 n2 n3 g e : ℝ³) : Prop := ∃ r : ℝ, 0 < r ∧ ⟪n0, r • g - e⟫ = 0 ∧ ⟪n1, r • g - e⟫ < 0 ∧ 0 < ⟪n2, r • g - e⟫ ∧ 0 < ⟪n3, r • g - e⟫

theorem ρ_inj : Function.Injective ρ := by decide
theorem τ_inj : Function.Injective τ := by decide

/-- One of the two views exists. -/
theorem Bal.views {u' : ℝ³} (W : Bal x U V) (C : Cen x 3 0 5 6 u) (C' : Cen x 0 2 5 6 u') (h : ⟪V 0, x 2 - x 3⟫ < 0) :
    Lab (U 2) (V 2) (V 3) (U 4) (x 6 - x 0) (x 1 - x 0) ∨
      Lab (V 2) (U 2) (U 1) (V 0) (x 5 - x 0) (x 4 - x 0) := by
  obtain ⟨r, r0, G0, h1, h2, h3⟩ := W.half C h
  by_cases h4 : 0 < ⟪U 4, r • (x 6 - x 0) - (x 1 - x 0)⟫
  · exact .inl ⟨r, r0, h1, h2, h3, h4⟩
  rw [not_lt] at h4
  obtain ⟨J, c, k, i, d, f, a, b, m, N⟩ := W.num
  have sp : ∀ n, ⟪n, x 2 - x 3⟫ = ⟪n, x 2 - x 0⟫ - ⟪n, x 3 - x 0⟫ := fun n => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have iJ : i < J := by
    rw [sp, ev N.hA, ev N.hB, on W.b0 1 0, on W.b0 6 0] at h
    by_contra! h'
    linarith [mul_nonneg (sub_nonneg.2 h') (neg_pos.2 (off W.b0 5 0)).le]
  rw [view_inner] at h1 h2 h4
  have g4 := off W.a4 6 0
  have w4 : ⟪U 4, x 3 - x 2⟫ < 0 := by
    have e2 : ⟪U 2, x 2 - x 0⟫ = ⟪U 2, x 3 - x 0⟫ := eqv W.a2 2 3
    rw [ev N.hA, ev N.hB] at e2
    have e4 := sp (U 4)
    rw [ev N.hA, ev N.hB, on W.a4 5 0] at e4
    have : 0 < ⟪U 2, x 6 - x 0⟫ * ⟪U 4, x 2 - x 3⟫ := by
      have k1 := mul_nonneg (mul_pos (add_pos N.c0 N.d0) G0).le (neg_nonneg.2 h4)
      have k2 := mul_pos (mul_pos (sub_pos.2 iJ) (off' W.a2 5 0)) (neg_pos.2 g4)
      refine lt_of_lt_of_eq (add_pos_of_nonneg_of_pos k1 k2) ?_
      rw [e4]
      linear_combination (-⟪U 4, x 6 - x 0⟫) * e2 - ((c + d) * ⟪U 4, x 6 - x 0⟫) * h1
    have := pos_of_mul_pos_right this G0.le
    rw [← neg_sub, inner_neg_right]; linarith
  obtain ⟨t, t0, H0, k1, k2, k3⟩ := W.swap.mirror.half (Cen.comp (σ := fun i => τ (ρ i)) (τ_inj.comp ρ_inj) (C'.swap.flip)) w4
  refine .inr ⟨t, t0, k1, k2, k3, ?_⟩
  change 0 < ⟪V 0, t • (x 5 - x 0) - (x 4 - x 0)⟫
  change 0 < ⟪V 2, x 5 - x 0⟫ at H0
  change ⟪V 2, t • (x 5 - x 0) - (x 4 - x 0)⟫ = 0 at k1
  rw [view_inner, ev N.hC] at k1
  rw [view_inner, ev N.hC, on W.b0 1 0, on W.b0 6 0]
  have K0 := off' W.b2 6 0
  have e4 := ev (n := U 4) N.hC
  rw [on W.a4 4 0, on W.a4 5 0] at e4
  have q1 : m ≤ b * r := by
    by_contra! h'
    linarith [mul_nonneg N.b0.le (neg_nonneg.2 h4), mul_pos (sub_pos.2 h') (neg_pos.2 g4)]
  have q2 : t < a := by
    by_contra! h'
    linarith [mul_nonneg (sub_nonneg.2 h') H0.le, mul_pos N.b0 (neg_pos.2 h2), mul_nonneg (sub_nonneg.2 q1) K0.le]
  linarith [mul_pos (sub_pos.2 q2) (neg_pos.2 (off W.b0 5 0))]

/-- The outlines around `4` and `1` do not both occur. -/
theorem Bal.pair {u' : ℝ³} (W : Bal x U V) (C : Cen x 3 0 5 6 u) (C' : Cen x 0 2 5 6 u')
    (h : ⟪V 0, x 2 - x 3⟫ < 0 ∨ ⟪U 0, x 2 - x 3⟫ < 0 ∨ 0 < ⟪V 4, x 2 - x 3⟫ ∨ 0 < ⟪U 4, x 2 - x 3⟫)
    (n1 : ¬ Lab (U 2) (V 2) (V 3) (U 4) (x 6 - x 0) (x 1 - x 0)) (n2 : ¬ Lab (V 2) (U 2) (U 3) (V 4) (x 5 - x 0) (x 1 - x 0)) (n3 : ¬ Lab (U 2) (V 2) (V 1) (U 0) (x 6 - x 0) (x 4 - x 0))
    (n4 : ¬ Lab (V 2) (U 2) (U 1) (V 0) (x 5 - x 0) (x 4 - x 0)) : False := by
  have ng : ∀ {n}, 0 < ⟪n, x 2 - x 3⟫ → ⟪n, x 3 - x 2⟫ < 0 := fun h => by rw [← neg_sub, inner_neg_right]; linarith
  rcases h with h | h | h | h
  · exact (W.views C C' h).elim n1 n4
  · exact (W.swap.views (Cen.comp τ_inj C.swap) (Cen.comp τ_inj C'.swap) h).elim n2 n3
  · exact (W.mirror.views (Cen.comp ρ_inj C'.flip) (Cen.comp ρ_inj C.flip) (ng h)).elim n3 n2
  · exact (W.swap.mirror.views (Cen.comp (σ := fun i => τ (ρ i)) (τ_inj.comp ρ_inj) C'.swap.flip) (Cen.comp (σ := fun i => τ (ρ i)) (τ_inj.comp ρ_inj) C.swap.flip) (ng h)).elim n4 n1

/-! ### The theorems -/

theorem _root_.MinimalityExtra.outlinesOnBothSidesOfAVertexGiveAView : OutlinesOnBothSidesOfAVertexGiveAView := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o o1 o4 ⟨u, C⟩ ⟨u', C'⟩ h
  exact Bal.views ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, o1, o4⟩ (cen_of C) (cen_of C') h

/-- The rotation of the pentagon by `k` steps. -/
def rot (k : Fin 5) : Fin 7 → Fin 7 := ![Fin.castAdd 2 k, Fin.castAdd 2 (k + 1), Fin.castAdd 2 (k + 2), Fin.castAdd 2 (k + 3), Fin.castAdd 2 (k + 4), 5, 6]

theorem rot_inj : ∀ k, Function.Injective (rot k) := by decide +kernel

/-- A set of numbers modulo 5 with at least two elements, and no two elements with the difference 2. -/
theorem two_neighbors (S : Fin 5 → Bool) (h : ∃ i j, i ≠ j ∧ S i ∧ S j) (h' : ∀ k, ¬ (S (k + 4) ∧ S (k + 1))) : ∃ k, ∀ j, S j ↔ j = k ∨ j = k + 1 := by
  have key : ∀ a b c d e : Bool, (∃ i j : Fin 5, i ≠ j ∧ ![a, b, c, d, e] i ∧ ![a, b, c, d, e] j) → (∀ k : Fin 5, ¬ (![a, b, c, d, e] (k + 4) ∧ ![a, b, c, d, e] (k + 1))) →
    ∃ k : Fin 5, ∀ j : Fin 5, ![a, b, c, d, e] j ↔ j = k ∨ j = k + 1 := by decide +kernel
  have e : S = ![S 0, S 1, S 2, S 3, S 4] := by funext i; fin_cases i <;> rfl
  rw [e] at h h' ⊢
  exact key _ _ _ _ _ h h'

theorem _root_.MinimalityExtra.bipyramidHasTwoNeighboringQuadOutlines : BipyramidHasTwoNeighboringQuadOutlines := by
  classical
  intro x U V hU hV y o ho hw hn
  let S : Fin 5 → Bool := fun j => decide (∃ u, HasOutline x u ![Fin.castAdd 2 (j - 1), 5, Fin.castAdd 2 (j + 1), 6])
  have hS : ∀ j, S j = true ↔ ∃ u, HasOutline x u ![Fin.castAdd 2 (j - 1), 5, Fin.castAdd 2 (j + 1), 6] := fun j => decide_eq_true_iff
  obtain ⟨k, hk⟩ := two_neighbors S (by
    obtain ⟨i, j, ij, hi, hj⟩ := exists_two (x := x) (by
      simp only [Minimality.QuadOutline.Bipyramid, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      exact ⟨⟨_, rename (hU 0) id (by decide)⟩, ⟨_, rename (hU 1) id (by decide)⟩, ⟨_, rename (hU 2) id (by decide)⟩, ⟨_, rename (hU 3) id (by decide)⟩, ⟨_, rename (hU 4) id (by decide)⟩,
        ⟨_, rename (hV 0) id (by decide)⟩, ⟨_, rename (hV 1) id (by decide)⟩, ⟨_, rename (hV 2) id (by decide)⟩, ⟨_, rename (hV 3) id (by decide)⟩, _, rename (hV 4) id (by decide)⟩)
    exact ⟨i, j, ij, (hS i).2 hi, (hS j).2 hj⟩) (by
    rintro k ⟨h4, h1⟩
    obtain ⟨u, h4⟩ := (hS _).1 h4
    obtain ⟨u', h1⟩ := (hS _).1 h1
    have C := cen_of h4
    have C' := cen_of h1
    have W : Bal (fun i => x (rot k i)) ![U k, U (k + 1), U (k + 2), U (k + 3), U (k + 4)] ![V k, V (k + 1), V (k + 2), V (k + 3), V (k + 4)] :=
      ⟨rename (hU k) (rot k) (by clear * -; revert k; decide +kernel), rename (hU (k + 1)) (rot k) (by clear * -; revert k; decide +kernel), rename (hU (k + 2)) (rot k) (by clear * -; revert k; decide +kernel),
        rename (hU (k + 3)) (rot k) (by clear * -; revert k; decide +kernel), rename (hU (k + 4)) (rot k) (by clear * -; revert k; decide +kernel),
        rename (hV k) (rot k) (by clear * -; revert k; decide +kernel), rename (hV (k + 1)) (rot k) (by clear * -; revert k; decide +kernel), rename (hV (k + 2)) (rot k) (by clear * -; revert k; decide +kernel),
        rename (hV (k + 3)) (rot k) (by clear * -; revert k; decide +kernel), rename (hV (k + 4)) (rot k) (by clear * -; revert k; decide +kernel), (ho k).1, (ho k).2⟩
    have e : ∀ k : Fin 5, k + 4 - 1 = k + 3 ∧ k + 4 + 1 = k ∧ k + 1 - 1 = k ∧ k + 1 + 1 = k + 2 := by decide
    obtain ⟨e1, e2, e3, e4⟩ := e k
    rw [e1, e2] at C
    rw [e3, e4] at C'
    exact W.pair (Cen.comp (rot_inj k) C) (Cen.comp (rot_inj k) C') (hw k) (fun ⟨r, r0, h⟩ => (hn k r r0).1 h) (fun ⟨r, r0, h⟩ => (hn k r r0).2.1 h)
      (fun ⟨r, r0, h⟩ => (hn k r r0).2.2.1 h) (fun ⟨r, r0, h⟩ => (hn k r r0).2.2.2 h))
  exact ⟨k, fun j => (hS j).symm.trans (hk j)⟩

/-! ### An example -/

local macro "face" d:ident : tactic => `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- A bipyramid that satisfies the hypotheses of the second theorem. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1, -1, -1], !₂[1, 3, 0], !₂[-2, 5, 0], !₂[-2, 0, 4], !₂[0, -2, -4], !₂[0, 0, 6], !₂[0, 0, -6]]

/-- The outer normals of `ex` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[27, -1, 4], !₂[12, 18, 11], !₂[-10, 8, 10], !₂[-4, -20, 4], !₂[4, -10, 2]]

/-- The outer normals of `ex` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[21, 1, -4], !₂[12, 18, -11], !₂[-50, -8, -10], !₂[-20, -4, -4], !₂[8, -2, -2]]

theorem exU_normal : ∀ i : Fin 5, IsOuterNormal ex {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (exU i) := by
  have h0 : IsOuterNormal ex {0, 1, 5} !₂[27, -1, 4] := outer_of 24 (by face ex)
  have h1 : IsOuterNormal ex {1, 2, 5} !₂[12, 18, 11] := outer_of 66 (by face ex)
  have h2 : IsOuterNormal ex {2, 3, 5} !₂[-10, 8, 10] := outer_of 60 (by face ex)
  have h3 : IsOuterNormal ex {3, 4, 5} !₂[-4, -20, 4] := outer_of 24 (by face ex)
  have h4 : IsOuterNormal ex {0, 4, 5} !₂[4, -10, 2] := outer_of 12 (by face ex)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exV_normal : ∀ i : Fin 5, IsOuterNormal ex {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (exV i) := by
  have h0 : IsOuterNormal ex {0, 1, 6} !₂[21, 1, -4] := outer_of 24 (by face ex)
  have h1 : IsOuterNormal ex {1, 2, 6} !₂[12, 18, -11] := outer_of 66 (by face ex)
  have h2 : IsOuterNormal ex {2, 3, 6} !₂[-50, -8, -10] := outer_of 60 (by face ex)
  have h3 : IsOuterNormal ex {3, 4, 6} !₂[-20, -4, -4] := outer_of 24 (by face ex)
  have h4 : IsOuterNormal ex {0, 4, 6} !₂[8, -2, -2] := outer_of 12 (by face ex)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem ex_outlines : ∃ k : Fin 5, ∀ j : Fin 5, (∃ u, HasOutline ex u ![Fin.castAdd 2 (j - 1), 5, Fin.castAdd 2 (j + 1), 6]) ↔ j = k ∨ j = k + 1 := by
  refine bipyramidHasTwoNeighboringQuadOutlines ex exU exV exU_normal exV_normal ?_ ?_ ?_
  · intro k; fin_cases k <;> simp [ex, det3] <;> norm_num
  · intro k; fin_cases k <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · intro k r r0
    fin_cases k <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> linarith

end MinimalityExtra.CentersOfABipyramid
