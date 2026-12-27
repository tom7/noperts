module

public import MinimalityExtra.EdgeWall
public import MinimalityExtra.RightAngledComparison

/-!
# Opposite edges of a solid that is not locally Rupert

The solid has the type of the Septopert, with the tip `6`. We look along the edge from `0` to `4`.

- `row_of`: the inequality for one edge, if the tip is lower than `2`. Only two conditions on the coordinates and one product of a normal are used.
- `row_of_strict`: the same with a bound for the product of two edges at the tip.
- `oppositeEdgesOfSolidThatIsNotLocallyRupert`: the bound is `RightAngledComparison.strict`, and the six orders are `TipPiercing.six_of`.
- `one_order`: for each vertex of the base, the two edges form no acute angle for at least one order of the other two.
- `oppositeEdgesAtARightAngledTipFormNoAcuteAngle`: right angles and equal lengths at the tip.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.OppositeEdges

open TipPiercing

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-- The normal of the face `1`, `3`, `5` does not point down. -/
theorem side_up (H : Solid x q t f g) (h1 : q 1 0 ≤ 1) (h2 : 1 ≤ q 1 1 + q 1 0) (b : 0 ≤ ⟪g 1, x 2 - x 6⟫) : 0 ≤ ⟪g 1, x 4 - x 0⟫ := by
  have l : ⟪g 1, x 0 - x 6⟫ < 1 := (less H.g1 (i := 1) (by decide) (by decide)).trans_eq H.ng1
  rw [← sub_sub_sub_cancel_right (x 4) (x 0) (x 6), inner_sub_right, H.a1, comb, H.ng1]
  linarith [mul_nonneg H.pos.2.1.2.2.le b, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 l.le)]

/-- The normal of the face `1`, `2`, `6` does not point down. -/
theorem tip_up (H : Solid x q t f g) (h1 : q 1 0 ≤ 1) : 0 ≤ ⟪t 0, x 4 - x 0⟫ := by
  obtain ⟨⟨a, b⟩, -⟩ := H.tip
  rw [← sub_sub_sub_cancel_right (x 4) (x 0) (x 6), inner_sub_right, H.a1, comb, H.nt0, a, b]
  linarith

/-- **The inequality for one edge.** The normals need not have positive products with all edges at the tip. -/
theorem row_of (H : Solid x q t f g) {n : ℝ³} (h : IsOuterNormal x {3, 4, 5} n) (h1 : q 1 0 ≤ 1) (h2 : 1 ≤ q 1 1 + q 1 0) (b : 0 ≤ ⟪g 1, x 2 - x 6⟫) (h3 : 0 < ⟪x 2 - x 6, x 4 - x 0⟫)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : ⟪x 4 - x 5, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 5 - x 1, x 4 - x 0⟫ ≤ 0 := by
  by_contra! k
  refine hN (oppositeEdgesAtAnAcuteAngleAreLocallyRupert x (g 1) (t 0) (f 0) ?_ H.g1 H.t0 H.f0 k.2 k.1 (side_up H h1 h2 b) (fun _ => h3) fun l => absurd (tip_up H h1) l.not_ge)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  exact ⟨⟨_, H.t1⟩, ⟨_, H.t2⟩, ⟨_, H.f1⟩, ⟨_, H.f2⟩, ⟨_, H.g0⟩, ⟨_, H.g2⟩, _, h⟩

/-- The computation: `L` is the square of the length of the edge to `2`, and `G` is its product with the edge to `1`. -/
theorem above_aux {a z R c r S L G : ℝ} (hz : 0 < z) (hR : 0 < R) (hS : 0 < S) (hr : r = S - c) (ha : a / R + c / S ≤ 1) (hc : c / S < z / R) (hL : 0 < L) (ha0 : 0 < a) (h : -G * r < c * L) : 0 < z * L + a * G := by
  rcases le_or_gt 0 G with g | g
  · linarith [mul_pos hz hL, mul_nonneg ha0.le g]
  have e1 : a * S ≤ r * R := by
    rw [div_add_div _ _ hR.ne' hS.ne', div_le_one (mul_pos hR hS)] at ha
    rw [hr]; linarith
  have e2 : c * R < z * S := by rwa [div_lt_div_iff₀ hS hR] at hc
  refine pos_of_mul_pos_right (a := S) ?_ hS.le
  linarith [mul_le_mul_of_nonneg_left e1 (neg_nonneg.2 g.le), mul_lt_mul_of_pos_right h hR, mul_lt_mul_of_pos_right e2 hL]

/-- The tip is lower than `2`. -/
theorem above (H : Solid x q t f g) (h1 : q 1 0 ≤ 1) (h4 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0) (h5 : -⟪x 2 - x 6, x 1 - x 6⟫ * (q 2 0 + q 2 1 - 1) < q 2 2 * ⟪x 2 - x 6, x 2 - x 6⟫)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : 0 < ⟪x 2 - x 6, x 4 - x 0⟫ := by
  obtain ⟨⟨R0, R1, R2⟩, c⟩ := H.excess
  have s := H.sum_le hN
  have p := H.pos
  have d := div_pos p.1.1 R0
  have L : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_nonneg.lt_of_ne fun h => by
    have := H.nt2
    rw [inner_self_eq_zero.1 h.symm, inner_zero_right] at this
    norm_num at this
  have k := above_aux p.2.1.2.2 R1 R2 (r := q 2 0 + q 2 1 - 1) (by ring) (by linarith) (by rw [div_lt_div_iff₀ R2 R1]; linarith) L p.2.1.2.1 h5
  rw [← sub_sub_sub_cancel_right (x 4) (x 0) (x 6), inner_sub_right, H.a1, comb, real_inner_comm (x 0 - x 6)]
  linarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 h4)]

/-- The inequality for one edge, with a bound for the product of two edges at the tip. -/
theorem row_of_strict (H : Solid x q t f g) {n : ℝ³} (h : IsOuterNormal x {3, 4, 5} n) (h1 : q 1 0 ≤ 1) (h2 : 1 ≤ q 1 1 + q 1 0) (b : 0 ≤ ⟪g 1, x 2 - x 6⟫) (h4 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0)
    (h5 : -⟪x 2 - x 6, x 1 - x 6⟫ * (q 2 0 + q 2 1 - 1) < q 2 2 * ⟪x 2 - x 6, x 2 - x 6⟫) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : ⟪x 4 - x 5, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 5 - x 1, x 4 - x 0⟫ ≤ 0 :=
  row_of H h h1 h2 b (above H h1 h4 h5 hN) hN

/-- The solid is not locally Rupert, and it has the tenth face. -/
def Top (x : Fin 7 → ℝ³) : Prop := ¬ IsLocallyRupert (Finset.univ.image x) ∧ ∃ n, IsOuterNormal x {3, 4, 5} n

theorem Top.swap (h : Top x) : Top (x ∘ ![1, 0, 2, 4, 3, 5, 6]) := ⟨not_swap h.1, h.2.imp fun _ hn => relabel hn _ (by decide)⟩

theorem Top.cycle (h : Top x) : Top (x ∘ ![1, 2, 0, 4, 5, 3, 6]) := ⟨not_cycle h.1, h.2.imp fun _ hn => relabel hn _ (by decide)⟩

theorem row (H : Solid x q t f g) (P : Pos x g) (h : Top x) : ⟪x 4 - x 5, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 5 - x 1, x 4 - x 0⟫ ≤ 0 := by
  obtain ⟨hN, n, hn⟩ := h
  have s : 1 ≤ q 1 1 + q 1 0 := H.swap.coordinates P.swap (not_swap hN)
  have l : q 1 0 < 1 := H.swap.lt_one' P.swap
  have k : -⟪x 2 - x 6, x 1 - x 6⟫ * (q 2 0 + q 2 1 - 1) < q 2 2 * ⟪x 2 - x 6, x 2 - x 6⟫ := RightAngledComparison.strict H.cycle.cycle P.cycle.cycle (not_cycle (not_cycle hN))
  exact row_of_strict H hn l.le s P.b12.le (H.tips P hN).2.1 k hN

theorem _root_.MinimalityExtra.oppositeEdgesOfSolidThatIsNotLocallyRupert : OppositeEdgesOfSolidThatIsNotLocallyRupert := by
  intro x h hp hN i j k hij hjk hik
  have h' : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m := fun s hs =>
    h s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; clear * - hs; tauto)
  obtain ⟨q, hq⟩ := exists_coordinates fun s hs => h s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)
  obtain ⟨t, f, g, H⟩ := exists_solid h' hq
  exact six_of (N := Top) (C := fun x _ => ⟪x 4 - x 5, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 5 - x 1, x 4 - x 0⟫ ≤ 0) Top.swap Top.cycle row H (H.positive hp) ⟨hN, h _ (by decide)⟩ i j k hij hjk hik

/-- Two angles of one triangle: at most one of them is not acute. -/
theorem two_angles {a b p : ℝ³} (h : a ≠ b) (h1 : ⟪a - b, a - p⟫ ≤ 0) : 0 < ⟪b - a, b - p⟫ := by
  have e : ⟪a - b, a - p⟫ + ⟪b - a, b - p⟫ = ⟪a - b, a - b⟫ := by
    rw [← neg_sub a b, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right, sub_sub_sub_cancel_right]
  linarith [real_inner_self_pos.2 (sub_ne_zero.2 h)]

/-- For each vertex `i` of the base, the edges form no acute angle for at least one order of the other two. -/
theorem one_order (h : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hp : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ ≤ 0 ∨ ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ ≤ 0 := by
  rcases oppositeEdgesOfSolidThatIsNotLocallyRupert x h hp hN i j k hij hjk hik with a | a
  · refine .inr ((oppositeEdgesOfSolidThatIsNotLocallyRupert x h hp hN i k j hik hjk.symm hij).resolve_left (two_angles (fun e => ?_) a).not_ge)
    obtain ⟨m0, h0⟩ := h {0, 4, 5} (by decide)
    obtain ⟨m1, h1⟩ := h {1, 3, 5} (by decide)
    have n1 : x 3 ≠ x 4 := fun e => (less h1 (i := 1) (j := 4) (by decide) (by decide)).ne (e ▸ same h1 (i := 1) (j := 3) (by decide) (by decide))
    have n2 : x 5 ≠ x 4 := fun e => (less h1 (i := 1) (j := 4) (by decide) (by decide)).ne (e ▸ same h1 (i := 1) (j := 5) (by decide) (by decide))
    have n3 : x 5 ≠ x 3 := fun e => (less h0 (i := 0) (j := 3) (by decide) (by decide)).ne (e ▸ same h0 (i := 0) (j := 5) (by decide) (by decide))
    fin_cases j <;> fin_cases k <;> first
    | exact hjk rfl
    | exact n1 e
    | exact n1 e.symm
    | exact n2 e
    | exact n2 e.symm
    | exact n3 e
    | exact n3 e.symm
  · exact .inl a

theorem _root_.MinimalityExtra.oppositeEdgesAtARightAngledTipFormNoAcuteAngle : OppositeEdgesAtARightAngledTipFormNoAcuteAngle := fun x L h hp hr hL hN i j k hij hjk hik =>
  (oppositeEdgesOfSolidThatIsNotLocallyRupert x h hp hN i j k hij hjk hik).resolve_left (sixProductsOfRightAngledSolidThatIsNotLocallyRupert x L h hp hr hL hN j k i hjk hik.symm hij.symm).not_ge

/-! ## Examples -/

/-- The products for the symmetric solids of `EveryTipBeyondTheEdgeWallIsLocallyRupert`: The first one is not negative, and the second one is the edge wall. -/
theorem pts_products (d x a b c : ℝ) : ⟪EdgeWall.pts d x a b c 4 - EdgeWall.pts d x a b c 5, EdgeWall.pts d x a b c 4 - EdgeWall.pts d x a b c 0⟫ = (x - d) ^ 2 ∧
    ⟪EdgeWall.pts d x a b c 5 - EdgeWall.pts d x a b c 1, EdgeWall.pts d x a b c 4 - EdgeWall.pts d x a b c 0⟫ = x ^ 2 + 2 * d * x - x - d := by
  constructor <;> simp [EdgeWall.pts, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- The conditions of both theorems can hold together, for the SeptopertM18. -/
theorem exampleM18_products (h : RightAngledSolidsAroundSeptopertM18AreNotLocallyRupert) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⟪![RightAngledTipBounds.exampleM18 3, RightAngledTipBounds.exampleM18 4, RightAngledTipBounds.exampleM18 5] k - ![RightAngledTipBounds.exampleM18 0, RightAngledTipBounds.exampleM18 1, RightAngledTipBounds.exampleM18 2] j,
      ![RightAngledTipBounds.exampleM18 3, RightAngledTipBounds.exampleM18 4, RightAngledTipBounds.exampleM18 5] j - ![RightAngledTipBounds.exampleM18 0, RightAngledTipBounds.exampleM18 1, RightAngledTipBounds.exampleM18 2] i⟫ ≤ 0 :=
  have c := RightAngledTipBounds.exampleM18_conditions
  oppositeEdgesAtARightAngledTipFormNoAcuteAngle _ 1 c.1 c.2.1 c.2.2.1 c.2.2.2 (RightAngledTipBounds.exampleM18_not_isLocallyRupert h) i j k hij hjk hik

end MinimalityExtra.OppositeEdges
