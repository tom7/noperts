module

public import MinimalityExtra.SixVertices
public import MinimalityExtra.EdgeMeetsPlane
public import MinimalityExtra.OutlineWithOneApex

/-!
# Edge shadows in the coefficients of a solid

Proofs of `ShapeRulesForATipAndTwoTriangles`, `SixVerticesWithFourLargeCoefficientsAreLocallyRupert` and `BipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert`.

- `Sd`: a side of the shadow along an edge, with one end of the edge left out. `sd1`: from a face that is seen from the side. `sd2`: from a visible and a hidden face.
- `edge_rule`: `EdgeThroughThePlaneOfItsShadowIsLocallyRupert` for seven points, with four such sides. `plane_test`: the condition on the plane, from any normal of it.
- `top_exists`: The nine faces of `HasFacesAroundTheTip` imply the tenth face `A 0`, `A 1`, `A 2`. So this face is never an extra hypothesis.
- `rule_far`, `rule_near`, `rule_top`: the three rules, for the indices `0`, `1`, `2`. `rules`: for all indices.
- `gate`: The face `p j`, `A i`, `A k` is hidden along the edge from `p i` to `A j`, if the coefficients at `P j` are at least `1`. `six_rule`: the first rule in the coefficients at the common point of the three planes.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.EdgeShadowRules

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices
open Minimality.TricappedViews (on off off')

variable {x : Fin 7 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {t f g' : Fin 3 → ℝ³} {p P : Fin 3 → ℝ³} {v m F G : ℝ³} {b g c h : Fin 3 → ℝ} {i j k : Fin 3}

/-! ## The shadow along an edge -/

/-- The segment from `x i` to `x j` is a side of the shadow along `v`. The point `x e` is left out. -/
def Sd (x : Fin 7 → ℝ³) (v : ℝ³) (e i j : Fin 7) : Prop := ∃ m : ℝ³, ⟪m, v⟫ = 0 ∧ ⟪m, x j - x i⟫ = 0 ∧ ∀ l, l ≠ i → l ≠ j → l ≠ e → ⟪m, x l - x i⟫ < 0

theorem sd1 {s : Finset (Fin 7)} {e i j : Fin 7} (H : IsOuterNormal x s F) (hv : ⟪F, v⟫ = 0) (ht : i ∈ s ∧ j ∈ s ∧ ∀ l ∈ s, l = i ∨ l = j ∨ l = e := by decide) : Sd x v e i j := by
  obtain ⟨hi, hj, hs⟩ := ht
  refine ⟨F, hv, ?_, fun l l1 l2 l3 => ?_⟩
  · rw [inner_sub_right, (H i hi j).1 hj, sub_self]
  · rw [inner_sub_right]
    have := (H i hi l).2 fun hl => by rcases hs l hl with h | h | h <;> contradiction
    linarith

theorem sd2 {s s' : Finset (Fin 7)} {e i j : Fin 7} (H : IsOuterNormal x s F) (H' : IsOuterNormal x s' G) (hF : ⟪F, v⟫ < 0) (hG : 0 < ⟪G, v⟫)
    (ht : i ∈ s ∧ j ∈ s ∧ i ∈ s' ∧ j ∈ s' ∧ ∀ l ∈ s, l ∈ s' → l = i ∨ l = j := by decide) : Sd x v e i j := by
  obtain ⟨hi, hj, hi', hj', hs⟩ := ht
  have le : ∀ {r : Finset (Fin 7)} {N : ℝ³}, IsOuterNormal x r N → i ∈ r → ∀ l, ⟪N, x l - x i⟫ ≤ 0 := fun {r N} K hr l => by
    rw [inner_sub_right]
    by_cases hl : l ∈ r
    · rw [(K i hr l).1 hl, sub_self]
    · linarith [(K i hr l).2 hl]
  have lt : ∀ {r : Finset (Fin 7)} {N : ℝ³}, IsOuterNormal x r N → i ∈ r → ∀ l, l ∉ r → ⟪N, x l - x i⟫ < 0 := fun {r N} K hr l hl => by
    rw [inner_sub_right]; linarith [(K i hr l).2 hl]
  have z : ∀ {r : Finset (Fin 7)} {N : ℝ³}, IsOuterNormal x r N → i ∈ r → j ∈ r → ⟪N, x j - x i⟫ = 0 := fun {r N} K hr hr' => by
    rw [inner_sub_right, (K i hr j).1 hr', sub_self]
  have ex : ∀ w : ℝ³, ⟪⟪G, v⟫ • F - ⟪F, v⟫ • G, w⟫ = ⟪G, v⟫ * ⟪F, w⟫ - ⟪F, v⟫ * ⟪G, w⟫ := fun w => by rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  refine ⟨⟪G, v⟫ • F - ⟪F, v⟫ • G, ?_, ?_, fun l l1 l2 _ => ?_⟩
  · rw [ex]; ring
  · rw [ex, z H hi hj, z H' hi' hj']; ring
  · rw [ex]
    by_cases hl : l ∈ s
    · have hl' : l ∉ s' := fun hl' => by rcases hs l hl hl' with h | h <;> contradiction
      have a1 := mul_nonneg hG.le (neg_nonneg.2 (le H hi l))
      have a2 := mul_pos (neg_pos.2 hF) (neg_pos.2 (lt H' hi' l hl'))
      linarith
    · have a1 := mul_pos hG (neg_pos.2 (lt H hi l hl))
      have a2 := mul_nonneg (neg_pos.2 hF).le (neg_nonneg.2 (le H' hi' l))
      linarith

/-- The condition on the plane, from a normal of the plane. -/
theorem plane_test {B E X Y N : ℝ³} (N0 : N ≠ 0) (h1 : ⟪N, B⟫ = 0) (h2 : ⟪N, E⟫ = 0) (h : ⟪N, X⟫ * ⟪N, Y⟫ ≤ 0) : det3 B E X * det3 B E Y ≤ 0 := by
  have key : ∀ Z : ℝ³, ⟪N, N⟫ * det3 B E Z = det3 B E N * ⟪N, Z⟫ := fun Z => by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1 h2 ⊢
    simp only [det3]
    linear_combination (E 0 * (N 2 * Z 1 - N 1 * Z 2) + E 1 * (N 0 * Z 2 - N 2 * Z 0) + E 2 * (N 1 * Z 0 - N 0 * Z 1)) * h1 - (B 0 * (N 2 * Z 1 - N 1 * Z 2) + B 1 * (N 0 * Z 2 - N 2 * Z 0) + B 2 * (N 1 * Z 0 - N 0 * Z 1)) * h2
  have n0 := real_inner_self_pos.2 N0
  have e : (⟪N, N⟫ * ⟪N, N⟫) * (det3 B E X * det3 B E Y) = (det3 B E N * det3 B E N) * (⟪N, X⟫ * ⟪N, Y⟫) := by
    linear_combination (⟪N, N⟫ * det3 B E Y) * key X + (det3 B E N * ⟪N, X⟫) * key Y
  by_contra! C
  linarith [mul_pos (mul_pos n0 n0) C, mul_nonneg (mul_self_nonneg (det3 B E N)) (neg_nonneg.2 h)]

/-- **An edge from `x a` to `x e` whose shadow has the corners `a`, `b`, `c`, `d`.** The plane of `b`, `c`, `d` meets the edge. -/
theorem edge_rule {N : ℝ³} {a b c d e : Fin 7} (hv : ⟪N, x e - x a⟫ ≠ 0) (hn : Function.Injective ![a, b, c, d]) (he : ∀ l, ![a, b, c, d] l ≠ e) (s1 : Sd x (x e - x a) e a b) (s2 : Sd x (x e - x a) e b c) (s3 : Sd x (x e - x a) e c d) (s4 : Sd x (x e - x a) e d a)
    (hp : det3 (x b - x c) (x d - x c) (x a - x c) * det3 (x b - x c) (x d - x c) (x e - x c) ≤ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (x i)) := by
  choose r hr using fun l => Fin.exists_succAbove_eq (he l)
  have hr0 : e.succAbove (r 0) = a := hr 0
  have hr1 : e.succAbove (r 1) = b := hr 1
  have hr2 : e.succAbove (r 2) = c := hr 2
  have hr3 : e.succAbove (r 3) = d := hr 3
  have ri : Function.Injective r := fun l l' h => hn (by rw [← hr l, ← hr l', h])
  have side : ∀ {i j : Fin 6}, Sd x (x e - x a) e (e.succAbove i) (e.succAbove j) → ∃ m : ℝ³, ⟪m, x e - x a⟫ = 0 ∧ ⟪m, x (e.succAbove j) - x (e.succAbove i)⟫ = 0 ∧ ∀ l, l ≠ i → l ≠ j → ⟪m, x (e.succAbove l) - x (e.succAbove i)⟫ < 0 :=
    fun {i j} ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l l1 l2 => h3 _ (Fin.succAbove_right_injective.ne l1) (Fin.succAbove_right_injective.ne l2) (Fin.succAbove_ne _ _)⟩
  have v0 : x e - x a ≠ 0 := fun h => hv (by rw [h, inner_zero_right])
  have O : HasOutline (fun i => x (e.succAbove i)) (x e - x (e.succAbove (r 0))) r := by
    rw [hr0]
    refine ⟨v0, fun i => ?_⟩
    fin_cases i
    · exact side (by rw [← hr0, ← hr1] at s1; rw [← hr0]; exact s1)
    · exact side (by rw [← hr1, ← hr2] at s2; exact s2)
    · exact side (by rw [← hr2, ← hr3] at s3; exact s3)
    · exact side (by rw [← hr3, ← hr0] at s4; rw [← hr0]; exact s4)
  obtain ⟨σ, hσ⟩ := EdgeRow.exists_sign (by decide) ri O
  have k := edgeThroughThePlaneOfItsShadowByDeterminants 6 (fun i => x (e.succAbove i)) (x e) r σ le_rfl ri (fun i j j1 j2 => hσ i j j1 j2) (by
    change det3 (x (e.succAbove (r 1)) - x (e.succAbove (r 2))) (x (e.succAbove (r 3)) - x (e.succAbove (r 2))) (x (e.succAbove (r 0)) - x (e.succAbove (r 2))) *
      det3 (x (e.succAbove (r 1)) - x (e.succAbove (r 2))) (x (e.succAbove (r 3)) - x (e.succAbove (r 2))) (x e - x (e.succAbove (r 2))) ≤ 0
    rw [hr0, hr1, hr2, hr3]; exact hp) A
  convert k using 1
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i = e
    · exact ⟨0, by rw [h]; rfl⟩
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
      exact ⟨l.succ, rfl⟩
  · rintro ⟨i, rfl⟩
    refine Fin.cases ⟨e, rfl⟩ (fun l => ⟨e.succAbove l, rfl⟩) i

/-! ## The tenth face -/

theorem top_num {a0 a1 a2 b0 b1 b2 d0 d1 d2 n1 n2 : ℝ} (h1 : b0 + n1 * b1 + n2 * b2 = 1) (h2 : d0 + n1 * d1 + n2 * d2 = 1) :
    (a0 * (b1 * d2 - b2 * d1) - a1 * (b0 * d2 - b2 * d0) + a2 * (b0 * d1 - b1 * d0)) - ((b1 * d2 - b2 * d1) - a1 * (d2 - b2) + a2 * (d1 - b1)) = (1 - (a0 + n1 * a1 + n2 * a2)) * (b2 * d1 - b1 * d2) := by
  linear_combination (-a1 * d2 + a2 * d1) * h1 + (a1 * b2 - a2 * b1) * h2

/-- **The tenth face** follows from the nine others. -/
theorem top_exists (S : Shape q n c) : ∃ h : Fin 3 → ℝ, ∀ l, h l < 1 ∧ ∑ m, h m * q l m = 1 := by
  have off : ∀ l m, l ≠ m → 0 < q l m * q m l - q l l * q m m := fun l m h => by
    rw [← S.diag l, ← S.diag m]
    have := mul_lt_mul'' (S.off m l h.symm) (S.off l m h) (mul_pos (S.c_pos m) (Shape.R_pos S l)).le (mul_pos (S.c_pos l) (Shape.R_pos S m)).le
    linarith
  have F := fun i l (h : i ≠ l) => (S.face i l h).2
  have B := S.below
  have O := S.one
  have R := Shape.R_pos S 0
  simp only [Fin.sum_univ_three] at F B R
  have k0 := top_num (a0 := q 0 0) (a1 := q 0 1) (a2 := q 0 2) (b0 := q 1 0) (b1 := q 1 1) (b2 := q 1 2) (d0 := q 2 0) (d1 := q 2 1) (d2 := q 2 2) (n1 := n 0 1) (n2 := n 0 2) (by have := F 0 1 (by decide); rw [O] at this; linarith) (by have := F 0 2 (by decide); rw [O] at this; linarith)
  have k1 := top_num (a0 := q 1 1) (a1 := q 1 2) (a2 := q 1 0) (b0 := q 2 1) (b1 := q 2 2) (b2 := q 2 0) (d0 := q 0 1) (d1 := q 0 2) (d2 := q 0 0) (n1 := n 1 2) (n2 := n 1 0) (by have := F 1 2 (by decide); rw [O] at this; linarith) (by have := F 1 0 (by decide); rw [O] at this; linarith)
  have k2 := top_num (a0 := q 2 2) (a1 := q 2 0) (a2 := q 2 1) (b0 := q 0 2) (b1 := q 0 0) (b2 := q 0 1) (d0 := q 1 2) (d1 := q 1 0) (d2 := q 1 1) (n1 := n 2 0) (n2 := n 2 1) (by have := F 2 0 (by decide); rw [O] at this; linarith) (by have := F 2 1 (by decide); rw [O] at this; linarith)
  have p0 := mul_pos (sub_pos.2 (B 0)) (off 1 2 (by decide))
  have p1 := mul_pos (sub_pos.2 (B 1)) (off 2 0 (by decide))
  have p2 := mul_pos (sub_pos.2 (B 2)) (off 0 1 (by decide))
  rw [O] at p0 p1 p2
  obtain ⟨D, hD⟩ : ∃ D, D = q 0 0 * (q 1 1 * q 2 2 - q 1 2 * q 2 1) - q 0 1 * (q 1 0 * q 2 2 - q 1 2 * q 2 0) + q 0 2 * (q 1 0 * q 2 1 - q 1 1 * q 2 0) := ⟨_, rfl⟩
  obtain ⟨w0, h0⟩ : ∃ w, w = (q 1 1 * q 2 2 - q 1 2 * q 2 1) - q 0 1 * (q 2 2 - q 1 2) + q 0 2 * (q 2 1 - q 1 1) := ⟨_, rfl⟩
  obtain ⟨w1, h1⟩ : ∃ w, w = (q 2 2 * q 0 0 - q 2 0 * q 0 2) - q 1 2 * (q 0 0 - q 2 0) + q 1 0 * (q 0 2 - q 2 2) := ⟨_, rfl⟩
  obtain ⟨w2, h2⟩ : ∃ w, w = (q 0 0 * q 1 1 - q 0 1 * q 1 0) - q 2 0 * (q 1 1 - q 0 1) + q 2 1 * (q 1 0 - q 0 0) := ⟨_, rfl⟩
  have l0 : w0 < D := by linarith
  have l1 : w1 < D := by linarith
  have l2 : w2 < D := by linarith
  have D0 : 0 < D := by
    refine pos_of_mul_pos_right (a := q 0 0 + q 0 1 + q 0 2 - 1) ?_ R.le
    have e : q 0 0 * w0 + q 0 1 * w1 + q 0 2 * w2 = D := by rw [h0, h1, h2, hD]; ring
    linarith [mul_pos (S.pos 0 0) (sub_pos.2 l0), mul_pos (S.pos 0 1) (sub_pos.2 l1), mul_pos (S.pos 0 2) (sub_pos.2 l2)]
  refine ⟨![w0 / D, w1 / D, w2 / D], fun l => ⟨?_, ?_⟩⟩
  · fin_cases l
    exacts [(div_lt_one D0).2 l0, (div_lt_one D0).2 l1, (div_lt_one D0).2 l2]
  · have e : w0 * q l 0 + w1 * q l 1 + w2 * q l 2 = D := by rw [h0, h1, h2, hD]; fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
    rw [Fin.sum_univ_three]
    change w0 / D * q l 0 + w1 / D * q l 1 + w2 / D * q l 2 = 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, e, div_self D0.ne']

/-! ## The three rules for the indices `0`, `1`, `2` -/

/-- A vector with given products, also with the `A l`. -/
theorem values (M : Model x q n c h t f g' m) (y0 y1 y2 : ℝ) : ∃ N : ℝ³, (⟪N, x 0 - x 6⟫ = y0 ∧ ⟪N, x 1 - x 6⟫ = y1 ∧ ⟪N, x 2 - x 6⟫ = y2) ∧
    ⟪N, x 3 - x 6⟫ = q 0 0 * y0 + q 0 1 * y1 + q 0 2 * y2 ∧ ⟪N, x 4 - x 6⟫ = q 1 0 * y0 + q 1 1 * y1 + q 1 2 * y2 ∧ ⟪N, x 5 - x 6⟫ = q 2 0 * y0 + q 2 1 * y1 + q 2 2 * y2 := by
  obtain ⟨N, h0, h1, h2⟩ := TipPiercing.exists_vec (p := fun l : Fin 3 => ![x 0 - x 6, x 1 - x 6, x 2 - x 6] l) M.det.ne' y0 y1 y2
  change ⟪N, x 0 - x 6⟫ = y0 at h0
  change ⟪N, x 1 - x 6⟫ = y1 at h1
  change ⟪N, x 2 - x 6⟫ = y2 at h2
  exact ⟨N, ⟨h0, h1, h2⟩, by rw [M.solid.a0, comb, h0, h1, h2], by rw [M.solid.a1, comb, h0, h1, h2], by rw [M.solid.a2, comb, h0, h1, h2]⟩

theorem split (N a b : ℝ³) (e : ℝ³) : ⟪N, a - b⟫ = ⟪N, a - e⟫ - ⟪N, b - e⟫ := by rw [← inner_sub_right]; congr 1; abel

theorem id_image (h : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i))) : IsLocallyRupert (univ.image x) := h (LinearEquiv.refl ℝ ℝ³)

/-- The faces `p j`, `p k`, `A i` and `p j`, `A i`, `A k` along the edge from `p i` to `A j`. -/
theorem front (M : Model x q n c h t f g' m) : ⟪f 0, x 4 - x 0⟫ = (1 + c 0 * (∑ m, q 1 m - 1) - q 1 0) / c 0 ∧ ⟪g' 1, x 4 - x 0⟫ = ∑ m, n 1 m * q 1 m - n 1 0 := by
  have c0 := (M.shape.c_pos 0).ne'
  constructor
  · have e : ⟪f 0, x 2 - x 6⟫ = 1 := by rw [same M.solid.f0 (i := 1) (j := 2) (by decide) (by decide), M.solid.nf0]
    rw [split _ _ _ (x 6), M.solid.a1, comb, M.fn.1, M.solid.nf0, e, Fin.sum_univ_three]
    field_simp; ring
  · rw [split _ _ _ (x 6), M.solid.a1, comb, (M.gn 1).1, (M.gn 1).2.1, (M.gn 1).2.2, Fin.sum_univ_three]; ring

theorem rule_far (M : Model x q n c h t f g' m) (h1 : 1 + c 0 * (∑ m, q 1 m - 1) < q 1 0) (h2 : ∑ m, n 1 m * q 1 m < n 1 0) (le : q 2 1 * (∑ m, q 0 m - 1) ≤ q 0 1 * (∑ m, q 2 m - 1)) : IsLocallyRupert (univ.image x) := by
  obtain ⟨v1, v2⟩ := front M
  have H := M.solid
  have S := M.shape
  refine id_image (edge_rule (a := 0) (b := 2) (c := 3) (d := 5) (e := 4) (off' H.g2 4 0).ne' (by decide) (by decide) (sd1 H.f1 (on H.f1 4 0)) (sd2 H.f0 H.g2 ?_ (off' H.g2 4 0)) (sd2 H.g1 M.top ?_ (off' M.top 4 0)) (sd1 H.g0 (on H.g0 4 0)) ?_)
  · rw [v1]; exact div_neg_of_neg_of_pos (by linarith) (S.c_pos 0)
  · rw [v2]; linarith
  have R0 := Shape.R_pos S 0
  have R1 := Shape.R_pos S 1
  have R2 := Shape.R_pos S 2
  have e00 : c 0 * (∑ m, q 0 m - 1) = q 0 0 := S.diag 0
  have e11 : c 1 * (∑ m, q 1 m - 1) = q 1 1 := S.diag 1
  have a01 := P_mul S 0 1
  have a10 := P_mul S 1 0
  have a20 := P_mul S 2 0
  have a21 := P_mul S 2 1
  have o1 := Shape.P_lt S (l := 1) (m := 0) (by decide)
  rw [Shape.P_diag S] at o1
  have T := fun l => plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (n 2) l
  have t0 := T 0
  have t1 := T 1
  have t2 := T 2
  rw [(S.face 2 0 (by decide)).2, S.one, Shape.P_diag S] at t0
  rw [(S.face 2 1 (by decide)).2, S.one, Shape.P_diag S] at t1
  rw [S.one] at t2
  have t2' := div_pos (sub_pos.2 (S.below 2)) R2
  have d0 := sub_pos.2 (S.face 2 0 (by decide)).1
  have d1 := sub_pos.2 (S.face 2 1 (by decide)).1
  have le' : P q 2 1 ≤ P q 0 1 := by rw [P, P, div_le_div_iff₀ R2 R0]; exact le
  have s0 : ∑ m, q 0 m = q 0 0 + q 0 1 + q 0 2 := Fin.sum_univ_three _
  have s1 : ∑ m, q 1 m = q 1 0 + q 1 1 + q 1 2 := Fin.sum_univ_three _
  have s2 : ∑ m, q 2 m = q 2 0 + q 2 1 + q 2 2 := Fin.sum_univ_three _
  generalize P q 0 1 = p01 at *
  generalize P q 1 0 = p10 at *
  generalize P q 2 0 = p20 at *
  generalize P q 2 1 = p21 at *
  have pos : 0 < (p10 - c 0) * (p21 - p01) + (p01 - c 1) * (p20 - c 0) := by
    refine pos_of_mul_pos_right (a := 1 - n 2 1) ?_ d1.le
    have := mul_pos (sub_pos.2 o1) t2'
    have e : (1 - n 2 1) * ((p10 - c 0) * (p21 - p01) + (p01 - c 1) * (p20 - c 0)) = (p10 - c 0) * ((1 - ∑ m, n 2 m * q 2 m) / (∑ m, q 2 m - 1)) := by
      linear_combination (p10 - c 0) * t2 - (p10 - c 0) * t0 + (p20 - c 0) * (t0 - t1)
    rw [e]; exact this
  obtain ⟨N, ⟨n0, n1, n2⟩, n3, n4, n5⟩ := values M ((1 - c 0) * (p21 - p01) + p01 * (p20 - c 0)) (-c 0 * (p21 - p01) - (1 - p01) * (p20 - c 0)) (-c 0 * (p21 - p01) + p01 * (p20 - c 0))
  have k3 : ⟪N, x 3 - x 6⟫ = ⟪N, x 2 - x 6⟫ := by
    rw [n3, n2]; rw [s0] at e00 a01
    linear_combination (p21 - p01) * (-e00) + (p20 - c 0) * a01
  have k5 : ⟪N, x 5 - x 6⟫ = ⟪N, x 2 - x 6⟫ := by
    rw [n5, n2]; rw [s2] at a20 a21
    linear_combination (p21 - p01) * (-a20) + (p20 - c 0) * a21
  have k0 : ⟪N, x 0 - x 3⟫ = p21 - p01 := by rw [split _ _ _ (x 6), k3, n0, n2]; ring
  have k4 : ⟪N, x 4 - x 3⟫ = (∑ m, q 1 m - 1) * ((p10 - c 0) * (p21 - p01) + (p01 - c 1) * (p20 - c 0)) := by
    rw [split _ _ _ (x 6), k3, n4, n2]; rw [s1] at e11 a10 ⊢
    linear_combination (p21 - p01) * (-a10) + (p20 - c 0) * e11
  have p4 := mul_pos R1 pos
  refine plane_test (N := N) (fun h => ?_) (by rw [split _ _ _ (x 6), k3, sub_self]) (by rw [split _ _ _ (x 6), k3, k5, sub_self]) ?_
  · rw [h, inner_zero_left] at k4; linarith
  · rw [k0, k4]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) p4.le

theorem rule_near (M : Model x q n c h t f g' m) (h0 : 1 < q 1 0) (h1 : q 1 0 < 1 + c 0 * (∑ m, q 1 m - 1)) (h2 : n 1 0 < ∑ m, n 1 m * q 1 m) (le : q 1 0 * (∑ m, q 2 m - 1) ≤ q 2 0 * (∑ m, q 1 m - 1)) : IsLocallyRupert (univ.image x) := by
  obtain ⟨v1, v2⟩ := front M
  have H := M.solid
  have S := M.shape
  refine id_image (edge_rule (a := 0) (b := 2) (c := 1) (d := 5) (e := 4) (off' H.g2 4 0).ne' (by decide) (by decide) (sd1 H.f1 (on H.f1 4 0)) (sd2 H.t0 H.f0 ?_ ?_) (sd2 H.f2 H.g1 (off H.f2 4 0) ?_) (sd1 H.g0 (on H.g0 4 0)) ?_)
  · rw [split _ _ _ (x 6), H.a1, comb, H.nt0, H.tip.1.1, H.tip.1.2]; linarith
  · rw [v1]; exact div_pos (by linarith) (S.c_pos 0)
  · rw [v2]; linarith
  have R1 := Shape.R_pos S 1
  have R2 := Shape.R_pos S 2
  have a10 := P_mul S 1 0
  have a20 := P_mul S 2 0
  have le' : P q 1 0 ≤ P q 2 0 := by rw [P, P, div_le_div_iff₀ R1 R2]; exact le
  have s1 : ∑ m, q 1 m = q 1 0 + q 1 1 + q 1 2 := Fin.sum_univ_three _
  have s2 : ∑ m, q 2 m = q 2 0 + q 2 1 + q 2 2 := Fin.sum_univ_three _
  generalize P q 1 0 = p10 at *
  generalize P q 2 0 = p20 at *
  obtain ⟨N, ⟨n0, n1, n2⟩, -, n4, n5⟩ := values M (1 - p20) (-p20) (-p20)
  have k0 : ⟪N, x 0 - x 1⟫ = 1 := by rw [split _ _ _ (x 6), n0, n1]; ring
  have k4 : ⟪N, x 4 - x 1⟫ = (∑ m, q 1 m - 1) * (p10 - p20) := by
    rw [split _ _ _ (x 6), n4, n1]; rw [s1] at a10 ⊢; linear_combination -a10
  refine plane_test (N := N) (fun h => ?_) (by rw [split _ _ _ (x 6), n1, n2, sub_self]) ?_ ?_
  · rw [h, inner_zero_left] at k0; exact zero_ne_one k0
  · rw [split _ _ _ (x 6), n5, n1]; rw [s2] at a20; linear_combination -a20
  · rw [k0, k4, one_mul]; exact mul_nonpos_of_nonneg_of_nonpos R1.le (by linarith)

theorem rule_top (M : Model x q n c h t f g' m) (h1 : q 0 1 < q 1 1) (h2 : c 2 * ((∑ m, q 1 m - 1) - (∑ m, q 0 m - 1)) < q 1 2 - q 0 2) (le : q 2 1 * (∑ m, q 0 m - 1) ≤ q 0 1 * (∑ m, q 2 m - 1)) : IsLocallyRupert (univ.image x) := by
  have H := M.solid
  have S := M.shape
  have c2 := S.c_pos 2
  refine id_image (edge_rule (a := 3) (b := 2) (c := 0) (d := 5) (e := 4) (off' H.f1 4 3).ne' (by decide) (by decide) (sd1 H.g2 (on H.g2 4 3)) (sd2 H.t1 H.f1 ?_ (off' H.f1 4 3)) (sd2 H.f2 H.g0 ?_ (off' H.g0 4 3)) (sd1 M.top (on M.top 4 3)) ?_)
  · rw [split _ _ _ (x 6), H.a1, H.a0, comb, comb, H.nt1, H.tip.2.1.1, H.tip.2.1.2]; linarith
  · have e : ⟪f 2, x 1 - x 6⟫ = 1 := by rw [same H.f2 (i := 0) (j := 1) (by decide) (by decide), H.nf2]
    have k : ⟪f 2, x 4 - x 3⟫ = (c 2 * ((∑ m, q 1 m - 1) - (∑ m, q 0 m - 1)) - (q 1 2 - q 0 2)) / c 2 := by
      rw [split _ _ _ (x 6), H.a1, H.a0, comb, comb, M.fn.2.2, H.nf2, e, Fin.sum_univ_three, Fin.sum_univ_three]
      have := c2.ne'
      field_simp; ring
    rw [k]; exact div_neg_of_neg_of_pos (by linarith) c2
  have R0 := Shape.R_pos S 0
  have R1 := Shape.R_pos S 1
  have R2 := Shape.R_pos S 2
  have e11 : c 1 * (∑ m, q 1 m - 1) = q 1 1 := S.diag 1
  have a01 := P_mul S 0 1
  have a21 := P_mul S 2 1
  have o1 := Shape.P_lt S (l := 2) (m := 1) (by decide)
  rw [Shape.P_diag S] at o1
  have le' : P q 2 1 ≤ P q 0 1 := by rw [P, P, div_le_div_iff₀ R2 R0]; exact le
  have s0 : ∑ m, q 0 m = q 0 0 + q 0 1 + q 0 2 := Fin.sum_univ_three _
  have s1 : ∑ m, q 1 m = q 1 0 + q 1 1 + q 1 2 := Fin.sum_univ_three _
  have s2 : ∑ m, q 2 m = q 2 0 + q 2 1 + q 2 2 := Fin.sum_univ_three _
  generalize P q 0 1 = p01 at *
  generalize P q 2 1 = p21 at *
  obtain ⟨N, ⟨n0, n1, n2⟩, n3, n4, n5⟩ := values M (-p21) (1 - p21) (-p21)
  have k3 : ⟪N, x 3 - x 0⟫ = (∑ m, q 0 m - 1) * (p01 - p21) := by
    rw [split _ _ _ (x 6), n3, n0]; rw [s0] at a01 ⊢; linear_combination -a01
  have k4 : ⟪N, x 4 - x 0⟫ = (∑ m, q 1 m - 1) * (c 1 - p21) := by
    rw [split _ _ _ (x 6), n4, n0]; rw [s1] at e11 ⊢; linear_combination -e11
  have p4 : (∑ m, q 1 m - 1) * (c 1 - p21) < 0 := mul_neg_of_pos_of_neg R1 (by linarith)
  refine plane_test (N := N) (fun h => ?_) (by rw [split _ _ _ (x 6), n0, n2, sub_self]) ?_ ?_
  · rw [h, inner_zero_left] at k4; linarith
  · rw [split _ _ _ (x 6), n5, n0]; rw [s2] at a21; linear_combination -a21
  · rw [k3, k4]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg R0.le (by linarith)) p4.le

/-- **The three rules**, for all indices. -/
theorem rules (hp : LinearIndependent ℝ p) (S : Shape q n c) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (1 + c i * (∑ m, q j m - 1) < q j i → ∑ m, n j m * q j m < n j i → q i j * (∑ m, q k m - 1) < q k j * (∑ m, q i m - 1)) ∧
    (1 < q j i → q j i < 1 + c i * (∑ m, q j m - 1) → n j i < ∑ m, n j m * q j m → q k i * (∑ m, q j m - 1) < q j i * (∑ m, q k m - 1)) ∧
    (q i j < q j j → c k * ((∑ m, q j m - 1) - (∑ m, q i m - 1)) < q j k - q i k → q i j * (∑ m, q k m - 1) < q k j * (∑ m, q i m - 1)) := by
  obtain ⟨h, hh⟩ := top_exists S
  obtain ⟨π, σ, x, t, f, g', ⟨rfl, rfl, rfl⟩, -, -, -, -, -, back, mod⟩ := frame hp S hij hjk hik
  obtain ⟨m, M⟩ := mod h hh
  have e : ∀ a, ∑ m, q (π a) (π m) = ∑ m, q (π a) m := fun a => Equiv.sum_comp π fun m => q (π a) m
  have e' : ∀ a, ∑ m, n (π a) (π m) * q (π a) (π m) = ∑ m, n (π a) m * q (π a) m := fun a => Equiv.sum_comp π fun m => n (π a) m * q (π a) m
  refine ⟨fun h1 h2 => ?_, fun h0 h1 h2 => ?_, fun h1 h2 => ?_⟩ <;> by_contra! C <;> refine hN (back ?_)
  · exact rule_far M (by simp only [e]; exact h1) (by simp only [e']; exact h2) (by simp only [e]; exact C)
  · exact rule_near M h0 (by simp only [e]; exact h1) (by simp only [e']; exact h2) (by simp only [e]; exact C)
  · exact rule_top M h1 (by simp only [e]; exact h2) (by simp only [e]; exact C)

theorem _root_.MinimalityExtra.shapeRulesForATipAndTwoTriangles : ShapeRulesForATipAndTwoTriangles := by
  intro p q b c hp S hN R i j k hij hjk hik
  exact rules hp (shape_of S) hN hij hjk hik

/-! ## Six vertices -/

/-- The face `p j`, `A i`, `A k` is hidden along the edge from `p i` to `A j`. -/
theorem gate (S : Shape q n c) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : 1 < coef q c j i) (h2 : 1 ≤ coef q c i j) (h3 : 1 ≤ coef q c k j) (h4 : 1 < coef q c i j ∨ 1 < coef q c k j) :
    ∑ m, n j m * q j m < n j i := by
  have z : ∀ l, coef q c l l = 0 := fun l => sub_eq_zero.2 (S.diag l).symm
  have s0 := sub_pos.2 hs
  have V := fun l => side_value (q := q) (n := n) (c := c) (i := j) l
  have T := fun l => sum_three hij hjk hik fun m => (1 - n j m) * coef q c l m
  have vi := V i
  have vj := V j
  have vk := V k
  rw [T, S.one, z, (S.face j i hij.symm).2] at vi
  rw [T, S.one, z] at vj
  rw [T, S.one, z, (S.face j k hjk).2] at vk
  have zi := sub_pos.2 (S.face j i hij.symm).1
  have zk := sub_pos.2 (S.face j k hjk).1
  have Ek := coef_pos S hik
  have Ei := coef_pos S hik.symm
  have Ejk := coef_pos S hjk
  have si := coef_sum S hij hjk hik
  have sj := coef_sum S hij.symm hik hjk
  have sk := coef_sum S hik.symm hij hjk.symm
  generalize 1 - ∑ m, c m * (1 - n j m) = Z at *
  have Z0 : 0 < Z := pos_of_mul_pos_right (a := ∑ m, q i m - 1) (by linarith [mul_pos zk Ek]) (Shape.R_pos S i).le
  obtain ⟨a, ha⟩ : ∃ a, a = (1 - ∑ m, c m) * (1 - n j k) - Z := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (1 - ∑ m, c m) * (1 - n j i) - Z := ⟨_, rfl⟩
  have ea : coef q c i k * a = (coef q c i j - 1) * Z := by rw [ha]; linear_combination -(1 - ∑ m, c m) * vi + Z * si
  have ed : coef q c k i * d = (coef q c k j - 1) * Z := by rw [hd]; linear_combination -(1 - ∑ m, c m) * vk + Z * sk
  have a0 : 0 ≤ a := nonneg_of_mul_nonneg_right (by rw [ea]; exact mul_nonneg (by linarith) Z0.le) Ek
  have d0 : 0 ≤ d := nonneg_of_mul_nonneg_right (by rw [ed]; exact mul_nonneg (by linarith) Z0.le) Ei
  have pos : 0 < d * (coef q c j i - 1) + a * coef q c j k := by
    rcases h4 with h | h
    · have : 0 < a := pos_of_mul_pos_right (by rw [ea]; exact mul_pos (by linarith) Z0) Ek.le
      linarith [mul_nonneg d0 (sub_pos.2 h1).le, mul_pos this Ejk]
    · have : 0 < d := pos_of_mul_pos_right (by rw [ed]; exact mul_pos (by linarith) Z0) Ei.le
      linarith [mul_pos this (sub_pos.2 h1), mul_nonneg a0 Ejk.le]
  refine sub_pos.1 (pos_of_mul_pos_right (a := 1 - ∑ m, c m) ?_ s0.le)
  refine pos.trans_eq ?_
  rw [ha, hd]
  linear_combination -(1 - ∑ m, c m) * vj + Z * sj

/-- **The first rule at the common point of the three planes.** It does not depend on the tip. -/
theorem six_rule (hp : LinearIndependent ℝ p) (S : Shape q n c) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : 1 < coef q c j i) (h2 : 1 ≤ coef q c i j) (h3 : 1 ≤ coef q c k j)
    (h4 : 1 < coef q c i j ∨ 1 < coef q c k j) : coef q c i j * (coef q c k i - 1) < coef q c k j * (coef q c i k - 1) := by
  have si := coef_sum S hij hjk hik
  have sk := coef_sum S hik.symm hij hjk.symm
  have s0 : 0 < 1 - ∑ m, c m := pos_of_mul_pos_left (by rw [si]; linarith [coef_pos S hik]) (Shape.R_pos S i).le
  have key := (rules hp S hN hij hjk hik).1 (by rw [SixVertices.coef] at h1; linarith) (gate S (sub_pos.1 s0) hij hjk hik h1 h2 h3 h4)
  have ei : q i j = coef q c i j + c j * (∑ m, q i m - 1) := by rw [SixVertices.coef]; ring
  have ek : q k j = coef q c k j + c j * (∑ m, q k m - 1) := by rw [SixVertices.coef]; ring
  rw [ei, ek] at key
  have := mul_pos s0 (sub_pos.2 key)
  linarith [congrArg (coef q c i j * ·) sk, congrArg (coef q c k j * ·) si]

/-- A large row and a large column. -/
theorem row_column (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : 1 < coef q c j i) (h1' : 1 < coef q c j k) (h2 : 1 ≤ coef q c i j) (h3 : 1 ≤ coef q c k j)
    (h4 : 1 < coef q c i j ∨ 1 < coef q c k j) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hN
  linarith [six_rule hp S hN hij hjk hik h1 h2 h3 h4, six_rule hp S hN hjk.symm hij.symm hik.symm h1' h3 h2 h4.symm]

/-- A large row and a large pair. -/
theorem row_pair (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : 1 ≤ coef q c j i) (h1' : 1 ≤ coef q c j k) (h2 : 1 < coef q c i k) (h3 : 1 < coef q c k i) :
    IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hN
  have a := six_rule hp S hN hik hjk.symm hij h3 h2.le h1' (.inl h2)
  have b1 : 1 < coef q c i j := by
    have := pos_of_mul_pos_right ((mul_nonneg (zero_le_one.trans h2.le) (sub_nonneg.2 h1)).trans_lt a) (zero_le_one.trans h1')
    linarith
  exact hN (row_column hp S hij.symm hik hjk b1 h2 h1 h3.le (.inr h3))

/-- From the tip as the origin back to the six vertices. -/
theorem of_tip (hs : ∑ m, c m ≠ 1) (h : IsLocallyRupert (tipAndTwoTriangles (fun l => P l - ∑ m, c m • P m) (tipRows b g c))) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l}) := by
  refine isLocallyRupert_of_isLocallyRupert_image_add (-∑ m, c m • P m) _ ?_
  convert h using 1
  have e : ∀ a : ℝ³, -∑ m, c m • P m + a = a - ∑ m, c m • P m := fun a => neg_add_eq_sub _ _
  ext y
  simp only [tipAndTwoTriangles, mem_image, mem_union, mem_insert, mem_singleton, mem_univ, true_and, tipRows_vec hs, e]
  constructor
  · rintro ⟨a, (⟨l, rfl⟩ | ⟨l, rfl⟩) | rfl, rfl⟩
    · left; fin_cases l <;> simp
    · exact .inr ⟨l, rfl⟩
    · left; left; exact sub_self _
  · rintro ((rfl | rfl | rfl | rfl) | ⟨l, rfl⟩)
    exacts [⟨_, .inr rfl, sub_self _⟩, ⟨_, .inl (.inl ⟨0, rfl⟩), rfl⟩, ⟨_, .inl (.inl ⟨1, rfl⟩), rfl⟩, ⟨_, .inl (.inl ⟨2, rfl⟩), rfl⟩, ⟨_, .inl (.inr ⟨l, rfl⟩), rfl⟩]

/-- The coefficients for the indices `j`, `j + 1`, `j + 2`. -/
theorem rows_all (j : Fin 3) : (rows b g j (j + 1) = b j ∧ rows b g j (j + 2) = g j) ∧ (rows b g (j + 1) (j + 2) = b (j + 1) ∧ rows b g (j + 1) j = g (j + 1)) ∧ (rows b g (j + 2) j = b (j + 2) ∧ rows b g (j + 2) (j + 1) = g (j + 2)) := by
  fin_cases j <;> simp [rows]

theorem _root_.MinimalityExtra.sixVerticesWithFourLargeCoefficientsAreLocallyRupert : SixVerticesWithFourLargeCoefficientsAreLocallyRupert := by
  intro P b g c j hP h0 hcl hc hs hb hg H
  have ha : ∀ l, 1 < b l + g l := fun l => by
    have cases3 : l = j ∨ l = j + 1 ∨ l = j + 2 := by clear * -; revert l j; decide
    have := (h0 l).1
    have := (h0 l).2
    rcases cases3 with rfl | rfl | rfl <;> rcases H with ⟨k1, k2⟩ | ⟨-, -, k1, k2, -⟩ <;> linarith
  have S := shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) ha hcl hc hs)
  have hp := independent hP hs.ne
  have n1 : j + 1 ≠ j := by clear * -; revert j; decide
  have n2 : j ≠ j + 2 := by clear * -; revert j; decide
  have n3 : j + 1 ≠ j + 2 := by clear * -; revert j; decide
  obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, r5, r6⟩ := rows_all (b := b) (g := g) j
  refine of_tip hs.ne ?_
  rcases H with ⟨k1, k2⟩ | ⟨k1, k2, k3, k4, k5⟩
  · refine row_pair hp S n1 n2 n3 ?_ ?_ ?_ ?_ <;> rw [coef_tipRows hs.ne]
    exacts [hb.trans_eq r1.symm, hg.trans_eq r2.symm, k1.trans_eq r3.symm, k2.trans_eq r6.symm]
  · refine row_column hp S n1 n2 n3 ?_ ?_ ?_ ?_ ?_ <;> simp only [coef_tipRows hs.ne]
    exacts [k1.trans_eq r1.symm, k2.trans_eq r2.symm, k3.trans_eq r4.symm, k4.trans_eq r5.symm, k5.imp (·.trans_eq r4.symm) (·.trans_eq r5.symm)]

/-! ## A bipyramid -/

/-- Two points on the same side of a plane through the origin. -/
theorem same_side {a b y z N : ℝ³} (h1 : ⟪N, a⟫ = 0) (h2 : ⟪N, b⟫ = 0) : det3 a b y * ⟪N, z⟫ = det3 a b z * ⟪N, y⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1 h2 ⊢
  simp only [det3]
  linear_combination (b 0 * (y 1 * z 2 - y 2 * z 1) + b 1 * (y 2 * z 0 - y 0 * z 2) + b 2 * (y 0 * z 1 - y 1 * z 0)) * h1 - (a 0 * (y 1 * z 2 - y 2 * z 1) + a 1 * (y 2 * z 0 - y 0 * z 2) + a 2 * (y 0 * z 1 - y 1 * z 0)) * h2

theorem _root_.MinimalityExtra.bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert : BipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert := by
  intro x U V u0 u1 v0 v1 v2 v4 o ho h2 h4
  refine edge_rule (a := 1) (b := 0) (c := 6) (d := 2) (e := 5) h2.ne' (by decide) (by decide) (sd1 u0 (on u0 5 1)) (sd2 v0 v4 (off v0 5 1) h4) (sd2 v1 v2 (off v1 5 1) h2) (sd1 u1 (on u1 5 1)) ?_
  have k := same_side (y := x 2 - x 6) (z := x 5 - x 6) (on v0 0 6) (on v0 1 6)
  have w2 := off v0 2 6
  have w5 := off v0 5 6
  have e1 : o 0 1 = -det3 (x 0 - x 6) (x 1 - x 6) (x 5 - x 6) := by simp only [o, det3, PiLp.sub_apply]; ring
  have e2 : o 0 2 = -det3 (x 0 - x 6) (x 2 - x 6) (x 5 - x 6) := by simp only [o, det3, PiLp.sub_apply]; ring
  have e3 : det3 (x 0 - x 6) (x 2 - x 6) (x 1 - x 6) = -det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by simp only [det3, PiLp.sub_apply]; ring
  rw [e1, e2] at ho
  rw [e3]
  by_contra! C
  have a1 := mul_pos C (neg_pos.2 w5)
  have a2 := mul_nonneg ho (neg_pos.2 w2).le
  linarith [congrArg (det3 (x 0 - x 6) (x 2 - x 6) (x 5 - x 6) * ·) k]

/-! ## Examples -/

/-- An example for `shapeRulesForATipAndTwoTriangles`. -/
noncomputable def ruleRows : Fin 3 → Fin 3 → ℝ := ![![1 / 2, 5 / 4, 5 / 4], ![5 / 2, 1 / 2, 5 / 2], ![5 / 4, 5 / 4, 1 / 2]]

theorem ruleRows_faces : HasFacesAroundTheTip ruleRows ![![1, 1 / 23, -14 / 23], ![-1 / 7, 1, -1 / 7], ![-14 / 23, 1 / 23, 1]] ![1 / 4, 1 / 9, 1 / 4] := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, fun i l h => ?_, fun i => ?_, fun i l h => ⟨?_, ?_⟩, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ruleRows]
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num [ruleRows, Fin.sum_univ_three]
  · fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [ruleRows, Fin.sum_univ_three]
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num
  · fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [ruleRows, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [ruleRows, Fin.sum_univ_three]

theorem ruleRows_all (hp : LinearIndependent ℝ p) : IsLocallyRupert (tipAndTwoTriangles p ruleRows) := by
  by_contra hN
  have k := (shapeRulesForATipAndTwoTriangles p _ _ _ hp ruleRows_faces hN 0 1 2 (by decide) (by decide) (by decide)).1 (by norm_num [ruleRows, Fin.sum_univ_three]) (by norm_num [ruleRows, Fin.sum_univ_three])
  norm_num [ruleRows, Fin.sum_univ_three] at k

/-- An example for the first case of `sixVerticesWithFourLargeCoefficientsAreLocallyRupert`. -/
theorem pair_all (hP : LinearIndependent ℝ P) : IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 2, 1 / 2] : Fin 3 → ℝ) l • P (l + 1) + (![1, 1 / 2, 2] : Fin 3 → ℝ) l • P (l + 2)) ∪ {∑ l, (1 / 4 : ℝ) • P l}) := by
  refine sixVerticesWithFourLargeCoefficientsAreLocallyRupert P _ _ (fun _ => 1 / 4) 0 hP (fun l => ?_) (fun l => ?_) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three]) le_rfl le_rfl (.inl ⟨?_, ?_⟩)
  · fin_cases l <;> norm_num
  · fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num
  · norm_num

/-- An example for the second case of `sixVerticesWithFourLargeCoefficientsAreLocallyRupert`. -/
theorem column_all (hP : LinearIndependent ℝ P) : IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![2, 1 / 2, 3 / 2] : Fin 3 → ℝ) l • P (l + 1) + (![2, 1, 1 / 2] : Fin 3 → ℝ) l • P (l + 2)) ∪ {∑ l, (1 / 4 : ℝ) • P l}) := by
  refine sixVerticesWithFourLargeCoefficientsAreLocallyRupert P _ _ (fun _ => 1 / 4) 0 hP (fun l => ?_) (fun l => ?_) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three]) ?_ ?_ (.inr ⟨?_, ?_, ?_, ?_, .inr ?_⟩)
  · fin_cases l <;> norm_num
  · fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  all_goals norm_num

open OutlineWithOneApex in
/-- An example for `bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert`. -/
theorem exC_all (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (exC i)) := by
  have F := exC_faces
  refine bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert exC exCU exCV F.a0 F.a1 F.b0 F.b1 F.b2 F.b4 ?_ ?_ ?_ L <;>
    simp [exC, exCV, det3, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

end MinimalityExtra.EdgeShadowRules
