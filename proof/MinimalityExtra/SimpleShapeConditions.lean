module

public import MinimalityExtra.AltitudeExcess
public import MinimalityExtra.CyclicTriangle
public import MinimalityExtra.CappedOctahedron.Statements10

/-!
# Short conditions for locally Rupert, for a capped octahedron

The proofs of the statements in `CappedOctahedron/Statements10.lean`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.SimpleShape

open TipPiercing Below AcuteBase Finset

theorem sum3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k
  any_goals exact absurd rfl hij
  any_goals exact absurd rfl hjk
  any_goals exact absurd rfl hik
  all_goals dsimp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
  all_goals abel

theorem third {i j : Fin 3} (hij : i ≠ j) : ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by
  revert hij; revert i j; decide

/-- The nine faces with their normalized normals, and the numbers that follow from them. -/
theorem setup {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ}
    (h : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) :
    ∃ g : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (g l)) ∧ (∀ l, ⟪g l, ![x 0, x 1, x 2] l - x 6⟫ = 1) ∧
      (∀ l m, l ≠ m → ⟪g l, ![x 0, x 1, x 2] m - x 6⟫ < 1) ∧ (∀ l m, l ≠ m → ∑ n, q m n * ⟪g l, ![x 0, x 1, x 2] n - x 6⟫ = 1) ∧
      (∀ i l, 0 < q i l) ∧ (∀ i, 0 < ∑ l, q i l - 1) := by
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten h) hq
  have N := H.nums
  refine ⟨g, fun l => ?_, fun l => N.diag l, fun l m hlm => N.below l m hlm, fun l m hlm => N.face l m hlm, N.pos, N.height⟩
  fin_cases l
  exacts [H.g0, H.g1, H.g2]

theorem two_rows : LocallyForPairBelowOneAndSecondRow := by
  intro x q h hq B a b k hab hbk hak hs hc
  obtain ⟨g, hg, diag, below, face, pos, height⟩ := setup h hq
  refine locallyForTwoCoordinatesWithSumBelowOne x q h hq B a k b hak hbk.symm hab hs (g k) (hg k) ?_
  have f := face k b hbk.symm
  rw [sum3 _ hab hbk hak, diag k] at f
  have t1 := below k b hbk.symm
  have w := diag k
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, w]
  generalize ⟪g k, ![x 0, x 1, x 2] a - x 6⟫ = s at *
  generalize ⟪g k, ![x 0, x 1, x 2] b - x 6⟫ = t at *
  have qba := pos b a
  have qkk := pos k k
  have k1 : 1 - q b b - q b k < q b a * s := by nlinarith [mul_lt_mul_of_pos_left t1 (pos b b)]
  rcases lt_or_ge s 0 with s0 | s0
  swap
  · exact .inl s0
  refine .inr ?_
  have Y : 0 < q b b + q b k - 1 := by nlinarith [mul_neg_of_pos_of_neg qba s0]
  have c := hc.resolve_left (by linarith)
  rcases le_or_gt (q k a + q k b - 1) 0 with E | E
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos E s0.le]
  refine pos_of_mul_pos_right (a := q b a) ?_ qba.le
  nlinarith [mul_lt_mul_of_pos_left k1 E]

theorem larger_piercing : LocallyForPairBelowOneAndLargerPiercingNumber := by
  intro x q c h hq B hc a b k hab hbk hak hs hbk'
  obtain ⟨g, -, -, -, -, pos, height⟩ := setup h hq
  refine two_rows x q h hq B a b k hab hbk hak hs ?_
  rcases le_or_gt (q b b + q b k) 1 with Y | Y
  · exact .inl Y
  refine .inr ?_
  have Rb := height b
  have Rk := height k
  rw [hc, hc, div_le_div_iff₀ Rb Rk, sum3 _ hab.symm hak hbk, sum3 _ hak.symm hab hbk.symm] at hbk'
  have qkk := pos k k
  have qba := pos b a
  have qbb := pos b b
  have h1 := B b k hbk
  rcases le_or_gt (q k a + q k b - 1) 0 with E | E
  · nlinarith [mul_pos qkk qba]
  nlinarith [mul_le_mul_of_nonneg_left (show q b b + q b k - 1 ≤ q b b by linarith) E.le, mul_le_mul_of_nonneg_left (show q b k ≤ 1 by linarith) qkk.le]

theorem normal_sum : LocallyForBaseNormalSumAboveOne := by
  intro x q h hq B p a b k hab hbk hak hc m hm hsum
  obtain ⟨-, -, -, -, -, pos, -⟩ := setup h hq
  obtain ⟨w0, t, f, g, H, hg⟩ := exists_solid_with (nine_of_ten h) hq a hm
  have N := H.nums
  have val : ∀ l, ⟪g a, p l⟫ = (⟪m, p a⟫)⁻¹ * ⟪m, p l⟫ := fun l => by rw [hg, real_inner_smul_left]
  have diag : ⟪g a, p a⟫ = 1 := N.diag a
  have tb : ⟪g a, p b⟫ < 1 := N.below a b hab
  have tk : ⟪g a, p k⟫ < 1 := N.below a k hak
  have fb : ∑ n, q b n * ⟪g a, p n⟫ = 1 := N.face a b hab
  have fk : ∑ n, q k n * ⟪g a, p n⟫ = 1 := N.face a k hak
  have s : 1 < ⟪g a, p b⟫ + ⟪g a, p k⟫ := by
    rw [val, val, ← mul_add, inv_mul_eq_div, one_lt_div w0]
    exact hsum
  rw [sum3 _ hab hbk hak, diag] at fb fk
  have tm : ∀ l, 0 ≤ ⟪g a, p l⟫ → 0 ≤ ⟪m, p l⟫ := fun l hl => by
    rw [val] at hl
    exact nonneg_of_mul_nonneg_right hl (inv_pos.2 w0)
  rcases hc with c | c
  · refine locallyForTwoCoordinatesWithSumBelowOne x q h hq B k a b hak.symm hab hbk.symm ?_ m hm (.inl (tm k (by linarith)))
    nlinarith [mul_le_mul_of_nonneg_right c (show 0 ≤ ⟪g a, p b⟫ by linarith), mul_lt_mul_of_pos_left s (pos k k)]
  · refine locallyForTwoCoordinatesWithSumBelowOne x q h hq B b a k hab.symm hak hbk ?_ m hm (.inl (tm b (by linarith)))
    nlinarith [mul_le_mul_of_nonneg_right c (show 0 ≤ ⟪g a, p k⟫ by linarith), mul_lt_mul_of_pos_left s (pos b b)]

/-- If the piercing numbers of `x (3 + b)` and `x (3 + k)` have a sum of at most one, then the condition on the coordinates in
`LocallyForBaseNormalSumAboveOne` holds. -/
theorem cross_of_piercing {q : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (B : ∀ i l, i ≠ l → q i l < 1) (height : ∀ i, 0 < ∑ l, q i l - 1)
    (hc : ∀ i, c i = q i i / (∑ l, q i l - 1)) {b k : Fin 3} (hbk : b ≠ k) (s : c b + c k ≤ 1) : q k k ≤ q k b ∨ q b b ≤ q b k := by
  have key : ∀ i j, i ≠ j → c i ≤ c j → c i + c j ≤ 1 → q i i ≤ q i j := by
    intro i j hij le s
    obtain ⟨l, hil, hjl⟩ := third hij
    have R := height i
    have e : c i * (∑ n, q i n - 1) = q i i := by rw [hc]; exact div_mul_cancel₀ _ R.ne'
    have e3 := sum3 (q i) hij hjl hil
    nlinarith [B i l hil, mul_le_mul_of_nonneg_right (show c i ≤ 1 - c j by linarith) R.le, mul_le_mul_of_nonneg_right le R.le]
  rcases le_total (c k) (c b) with le | le
  · exact .inl (key k b hbk.symm le (by linarith))
  · exact .inr (key b k hbk le s)

theorem corner_real {ci cj ck Di Dj Dk Δ W : ℝ} (hs : ci + cj + ck = 1) (hj : 0 ≤ cj) (hk : 0 ≤ ck) (hΔ : 0 ≤ Δ) (eΔ : Δ = Di * Dj + Dj * Dk + Dk * Di) (hW : 0 ≤ W)
    (ij : 0 ≤ Di + Dj) (ik : 0 ≤ Di + Dk)
    (ti : W ≤ ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk - ci * Di)
    (tj : W ≤ ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk - cj * Dj)
    (tk : W ≤ ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk - ck * Dk) : Di * W ≤ cj * ck * Δ := by
  rcases le_or_gt Di 0 with d | d
  · exact (mul_nonpos_of_nonpos_of_nonneg d hW).trans (mul_nonneg (mul_nonneg hj hk) hΔ)
  generalize hS : ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk = S at *
  have id : cj * ck * Δ - Di * (S - ci * Di) = (ci * Di - cj * Dj) * (ci * Di - ck * Dk) := by
    rw [eΔ, ← hS]; linear_combination (Di * (cj * Dj + ck * Dk)) * hs
  rcases le_or_gt 0 ((ci * Di - cj * Dj) * (ci * Di - ck * Dk)) with p | p
  · exact (mul_le_mul_of_nonneg_left ti d.le).trans (by linarith)
  have e1 : ci = 1 - cj - ck := by linarith
  rcases mul_neg_iff.1 p with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · have f : 0 ≤ (1 - ci) * Di + cj * Dj := by
      rw [e1]; nlinarith [mul_nonneg hj ij, mul_nonneg hk d.le]
    refine (mul_le_mul_of_nonneg_left tk d.le).trans ?_
    nlinarith [mul_nonneg (show 0 ≤ ck * Dk - ci * Di by linarith) f]
  · have f : 0 ≤ (1 - ci) * Di + ck * Dk := by
      rw [e1]; nlinarith [mul_nonneg hk ik, mul_nonneg hj d.le]
    refine (mul_le_mul_of_nonneg_left tj d.le).trans ?_
    nlinarith [mul_nonneg (show 0 ≤ cj * Dj - ci * Di by linarith) f]

/-- With equal heights, a product of two edges is the height squared plus a combination of the three numbers `D`. -/
theorem off {ci cj ck gii gjj gkk gij gik gjk W : ℝ} (hs : ci + cj + ck = 1) (h1 : ci * gii + cj * gij + ck * gik = W) (h2 : ci * gij + cj * gjj + ck * gjk = W)
    (h3 : ci * gik + cj * gjk + ck * gkk = W) :
    gjk = W + ci * (gjk - gij - gik + gii) - (ci * (1 - ci) * (gjk - gij - gik + gii) + cj * (1 - cj) * (gik - gij - gjk + gjj) + ck * (1 - ck) * (gij - gik - gjk + gkk)) := by
  linear_combination (-ci) * h1 + (1 - cj) * h2 + (1 - ck) * h3
    - (gjk + W - (ci * gii + cj * gjj + ck * gkk) + (ci * (gjk - gij - gik + gii) + cj * (gik - gij - gjk + gjj) + ck * (gij - gik - gjk + gkk))) * hs

theorem corner : BaseCornerBoundForEdgesNotAcute := by
  intro p c D u Δ hs hu hh hg hD hΔ i j k hij hjk hik cj ck
  have D0 := hD i j k hij hjk hik
  have D1 := hD j i k hij.symm hik hjk
  have D2 := hD k i j hik.symm hij hjk.symm
  have eΔ : Δ = D i * D j + D j * D k + D k * D i := by
    rw [hΔ]
    fin_cases i <;> fin_cases j <;> fin_cases k
    any_goals exact absurd rfl hij
    any_goals exact absurd rfl hjk
    any_goals exact absurd rfl hik
    all_goals dsimp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
    all_goals ring
  rw [sum3 _ hij hjk hik] at hs hu
  have hl : ∀ l, c i * ⟪p l, p i⟫ + c j * ⟪p l, p j⟫ + c k * ⟪p l, p k⟫ = ‖u‖ ^ 2 := fun l => by
    rw [← hh l]; conv_rhs => rw [hu]
    simp only [inner_add_right, real_inner_smul_right]
  have h1 := hl i
  have h2 := hl j
  have h3 := hl k
  simp only [real_inner_comm (p i) (p j), real_inner_comm (p i) (p k), real_inner_comm (p j) (p k)] at h1 h2 h3
  simp only [inner_sub_left, inner_sub_right, real_inner_comm (p i) (p j), real_inner_comm (p j) (p k)] at D0 D1 D2
  have g1 := hg i j hij
  have g2 := hg i k hik
  have g3 := hg j k hjk
  have oi := off hs h1 h2 h3
  have oj := off (ci := c j) (cj := c i) (ck := c k) (gii := ⟪p j, p j⟫) (gjj := ⟪p i, p i⟫) (gkk := ⟪p k, p k⟫) (gij := ⟪p i, p j⟫) (gik := ⟪p j, p k⟫) (gjk := ⟪p i, p k⟫) (W := ‖u‖ ^ 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have ok := off (ci := c k) (cj := c i) (ck := c j) (gii := ⟪p k, p k⟫) (gjj := ⟪p i, p i⟫) (gkk := ⟪p j, p j⟫) (gij := ⟪p i, p k⟫) (gik := ⟪p j, p k⟫) (gjk := ⟪p i, p j⟫) (W := ‖u‖ ^ 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have ei : D i = ⟪p j, p k⟫ - ⟪p i, p j⟫ - ⟪p i, p k⟫ + ⟪p i, p i⟫ := by rw [D0]; ring
  have ej : D j = ⟪p i, p k⟫ - ⟪p i, p j⟫ - ⟪p j, p k⟫ + ⟪p j, p j⟫ := by rw [D1]; ring
  have ek : D k = ⟪p i, p j⟫ - ⟪p i, p k⟫ - ⟪p j, p k⟫ + ⟪p k, p k⟫ := by rw [D2]; ring
  have n : ∀ l m, 0 ≤ ⟪p l - p m, p l - p m⟫ := fun l m => real_inner_self_nonneg
  have nij := n i j
  have nik := n i k
  simp only [inner_sub_left, inner_sub_right, real_inner_comm (p i) (p j), real_inner_comm (p i) (p k)] at nij nik
  have Δ0 : 0 ≤ Δ := by
    have cs := real_inner_mul_inner_self_le (p j - p i) (p k - p i)
    have e : Δ = ⟪p j - p i, p j - p i⟫ * ⟪p k - p i, p k - p i⟫ - ⟪p j - p i, p k - p i⟫ * ⟪p j - p i, p k - p i⟫ := by
      rw [eΔ, ei, ej, ek]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm (p i) (p j), real_inner_comm (p i) (p k)]
      ring
    linarith
  have Ai : ⟪p j, p k⟫ = ‖u‖ ^ 2 + c i * D i - (c i * (1 - c i) * D i + c j * (1 - c j) * D j + c k * (1 - c k) * D k) := by
    rw [ei, ej, ek]; linear_combination oi
  have Aj : ⟪p i, p k⟫ = ‖u‖ ^ 2 + c j * D j - (c i * (1 - c i) * D i + c j * (1 - c j) * D j + c k * (1 - c k) * D k) := by
    rw [ei, ej, ek]; linear_combination oj
  have Ak : ⟪p i, p j⟫ = ‖u‖ ^ 2 + c k * D k - (c i * (1 - c i) * D i + c j * (1 - c j) * D j + c k * (1 - c k) * D k) := by
    rw [ei, ej, ek]; linear_combination ok
  exact corner_real hs cj ck Δ0 eΔ (sq_nonneg _) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The facts about a solid that is not locally Rupert and has the sum of the piercing numbers one. -/
theorem sum_one {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} {u : ℝ³}
    (h : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1)
    (hc : ∀ i, c i = q i i / (∑ l, q i l - 1)) (hs : ∑ i, c i = 1) (hu : u = ∑ l, c l • (![x 0, x 1, x 2] l - x 6)) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    (∀ l, ⟪![x 0, x 1, x 2] l - x 6, u⟫ = ‖u‖ ^ 2) ∧ (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0) ∧ (∀ l, 0 < c l) ∧ 0 < ‖u‖ := by
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten h) hq
  obtain ⟨n, hn⟩ := h {3, 4, 5} (by decide)
  have N := H.nums
  have cpos : ∀ l, 0 < c l := fun l => by rw [hc]; exact div_pos (N.pos l l) (N.height l)
  have e : ∀ i, c i * (q i 0 + q i 1 + q i 2 - 1) = q i i := fun i => by
    rw [← Fin.sum_univ_three, hc]; exact div_mul_cancel₀ _ (N.height i).ne'
  have hs3 := hs
  rw [Fin.sum_univ_three] at hs3
  have hu3 := hu
  rw [Fin.sum_univ_three] at hu3
  have eq := H.equal_heights hN e hs3 hu3
  have same : ∀ l, ⟪![x 0, x 1, x 2] l - x 6, u⟫ = ⟪x 0 - x 6, u⟫ := fun l => by
    fin_cases l
    exacts [rfl, eq.1.symm, eq.2.symm.trans eq.1.symm]
  have W : ‖u‖ ^ 2 = ⟪x 0 - x 6, u⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [hu]
    rw [sum_inner]
    simp only [real_inner_smul_left, same]
    rw [← sum_mul, hs, one_mul]
  have u0 : u ≠ 0 := fun u0 => by
    have k : ⟪t 0, u⟫ = -c 0 := by
      rw [hu3, comb]
      have a : ⟪t 0, ![x 0, x 1, x 2] 0 - x 6⟫ = -1 := H.nt0
      have b : ⟪t 0, ![x 0, x 1, x 2] 1 - x 6⟫ = 0 := H.toCap.tip.1.1
      have d : ⟪t 0, ![x 0, x 1, x 2] 2 - x 6⟫ = 0 := H.toCap.tip.1.2
      rw [a, b, d]; ring
    rw [u0, inner_zero_right] at k
    linarith [cpos 0]
  exact ⟨fun l => (same l).trans W.symm, fun i j hij => by
    obtain ⟨k, hik, hjk⟩ := third hij
    exact no_acute_perm hij hjk hik H hn hN B, cpos, norm_pos_iff.2 u0⟩

theorem corner_solid : BaseCornerBoundForPiercingSumOne := by
  intro x q c D u Δ h hq B hc hs p hu hD hΔ hN i j k hij hjk hik
  obtain ⟨hh, hg, cpos, -⟩ := sum_one h hq B hc hs hu hN
  exact corner p c D u Δ hs hu hh hg hD hΔ i j k hij hjk hik (cpos j).le (cpos k).le

theorem altitude_in_face : LocallyForPiercingSumOneAndAltitudeInAFace := by
  intro x q R c u Δ h hq B hR hc hs p hu a b k hab hbk hak cbk hΔ hlt
  by_contra hN
  have hc' : ∀ i, c i = q i i / (∑ l, q i l - 1) := fun i => by rw [hc, hR]
  obtain ⟨hh, hg, cpos, -⟩ := sum_one h hq B hc' hs hu hN
  obtain ⟨g, hG, diag, below, face, pos, height⟩ := setup h hq
  have side := piercingNumberAndSideBelowOne x q R c h hq hR hc B hN
  have s1 : c a * ‖p a - p k‖ ^ 2 ≤ ⟪p k, p k - p a⟫ := by
    have := side a k hak
    rwa [show ![x 0, x 1, x 2] a - ![x 0, x 1, x 2] k = p a - p k from (sub_sub_sub_cancel_right _ _ _).symm,
      show ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] a = p k - p a from (sub_sub_sub_cancel_right _ _ _).symm] at this
  have s2 : c k * ‖p k - p a‖ ^ 2 ≤ ⟪p a, p a - p k⟫ := by
    have := side k a hak.symm
    rwa [show ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] a = p k - p a from (sub_sub_sub_cancel_right _ _ _).symm,
      show ![x 0, x 1, x 2] a - ![x 0, x 1, x 2] k = p a - p k from (sub_sub_sub_cancel_right _ _ _).symm] at this
  obtain ⟨α, hα⟩ : ∃ α, α = ⟪p k, p k - p a⟫ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ⟪p a, p a - p k⟫ := ⟨_, rfl⟩
  have nn : ‖p a - p k‖ ^ 2 = α + β := by
    rw [hα, hβ, ← real_inner_self_eq_norm_sq]; simp only [inner_sub_left, inner_sub_right, real_inner_comm (p a) (p k)]; ring
  have nn' : ‖p k - p a‖ ^ 2 = α + β := by rw [norm_sub_rev, nn]
  rw [← hα, nn] at s1
  rw [← hβ, nn'] at s2
  have ne : p a ≠ p k := fun e => by
    have d : ⟪g a, p a⟫ = 1 := diag a
    have l : ⟪g a, p k⟫ < 1 := below a k hak
    rw [← e, d] at l
    exact lt_irrefl _ l
  have ab0 : 0 < α + β := by rw [← nn]; exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ne)) 2
  have α0 : 0 < α := (mul_pos (cpos a) ab0).trans_le s1
  have β0 : 0 < β := (mul_pos (cpos k) ab0).trans_le s2
  obtain ⟨v, hv⟩ : ∃ v, v = α • p a + β • p k := ⟨_, rfl⟩
  have hs3 : c a + c b + c k = 1 := by rw [← sum3 c hab hbk hak]; exact hs
  have cb1 : c b < 1 := by linarith [cpos a, cpos k]
  -- the sign of the normal
  have guard : 0 < ⟪g k, v⟫ := by
    have f := face k b hbk.symm
    rw [sum3 _ hab hbk hak] at f
    have w : ⟪g k, ![x 0, x 1, x 2] k - x 6⟫ = 1 := diag k
    have t1 : ⟪g k, ![x 0, x 1, x 2] b - x 6⟫ < 1 := below k b hbk.symm
    rw [w] at f
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    change 0 < α * ⟪g k, ![x 0, x 1, x 2] a - x 6⟫ + β * ⟪g k, ![x 0, x 1, x 2] k - x 6⟫
    rw [w]
    generalize ⟪g k, ![x 0, x 1, x 2] a - x 6⟫ = s at *
    generalize ⟪g k, ![x 0, x 1, x 2] b - x 6⟫ = t at *
    rcases le_or_gt 0 s with s0 | s0
    · nlinarith [mul_nonneg α0.le s0]
    have qba := pos b a
    have k1 : 1 - q b b - q b k < q b a * s := by nlinarith [mul_lt_mul_of_pos_left t1 (pos b b)]
    have Rb := height b
    have e : c b * (∑ n, q b n - 1) = q b b := by rw [hc']; exact div_mul_cancel₀ _ Rb.ne'
    rw [sum3 _ hab.symm hak hbk] at e
    have Y : (1 - c b) * (q b b + q b k - 1) ≤ c b * q b a := by linarith [B b k hbk]
    have n : 0 < (1 - c b) * s + c b := by
      refine pos_of_mul_pos_right (a := q b a) ?_ qba.le
      nlinarith [mul_lt_mul_of_pos_left k1 (sub_pos.2 cb1)]
    have β1 : c b * (α + β) ≤ β := (mul_le_mul_of_nonneg_right cbk ab0.le).trans s2
    refine pos_of_mul_pos_right (a := 1 - c b) ?_ (sub_pos.2 cb1).le
    nlinarith [mul_pos α0 n]
  have key := altitudeBelowOneAtAnyMetric x q h hq B hN a k hak v (g k) (by rw [hv, hα, hβ]; simp only [p, sub_sub_sub_cancel_right]) (hG k) guard
  -- the heights in the direction of the view
  have hA : ![x 3, x 4, x 5] a - ![x 0, x 1, x 2] a = (q a a • p a + q a b • p b + q a k • p k) - p a := by
    rw [← sum3 (fun l => q a l • p l) hab hbk hak, ← hq a]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  rw [hA, inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at key
  have h1 : ∀ l, c a * ⟪p l, p a⟫ + c b * ⟪p l, p b⟫ + c k * ⟪p l, p k⟫ = ‖u‖ ^ 2 := fun l => by
    have e : ⟪p l, u⟫ = ‖u‖ ^ 2 := hh l
    rw [← e]; conv_rhs => rw [hu, sum3 _ hab hbk hak]
    simp only [inner_add_right, real_inner_smul_right]
  have ha := h1 a
  have hb := h1 b
  have hk := h1 k
  simp only [real_inner_comm (p a) (p b), real_inner_comm (p a) (p k), real_inner_comm (p b) (p k)] at ha hb hk
  have oa := off hs3 ha hb hk
  have ob := off (ci := c b) (cj := c a) (ck := c k) (gii := ⟪p b, p b⟫) (gjj := ⟪p a, p a⟫) (gkk := ⟪p k, p k⟫) (gij := ⟪p a, p b⟫) (gik := ⟪p b, p k⟫) (gjk := ⟪p a, p k⟫) (W := ‖u‖ ^ 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have ok := off (ci := c k) (cj := c a) (ck := c b) (gii := ⟪p k, p k⟫) (gjj := ⟪p a, p a⟫) (gkk := ⟪p b, p b⟫) (gij := ⟪p a, p k⟫) (gik := ⟪p b, p k⟫) (gjk := ⟪p a, p b⟫) (W := ‖u‖ ^ 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have va : ⟪p a, v⟫ = α * ⟪p a, p a⟫ + β * ⟪p a, p k⟫ := by rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have vb : ⟪p b, v⟫ = α * ⟪p a, p b⟫ + β * ⟪p b, p k⟫ := by rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (p a) (p b)]
  have vk : ⟪p k, v⟫ = α * ⟪p a, p k⟫ + β * ⟪p k, p k⟫ := by rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (p a) (p k)]
  have eα : α = ⟪p k, p k⟫ - ⟪p a, p k⟫ := by rw [hα, inner_sub_right, real_inner_comm (p a) (p k)]
  have eβ : β = ⟪p a, p a⟫ - ⟪p a, p k⟫ := by rw [hβ, inner_sub_right]
  have vak : ⟪p k, v⟫ = ⟪p a, v⟫ := by rw [va, vk, eα, eβ]; ring
  have cx : c b * ⟪p b, v⟫ = ‖u‖ ^ 2 * (α + β) - (c a + c k) * ⟪p a, v⟫ := by
    have t : c a * ⟪p a, v⟫ + c b * ⟪p b, v⟫ + c k * ⟪p k, v⟫ = ‖u‖ ^ 2 * (α + β) := by
      rw [va, vb, vk]; linear_combination α * ha + β * hk
    rw [vak] at t
    linear_combination t
  have diff : ⟪p a, v⟫ - ⟪p b, v⟫ = c b * Δ := by
    have Δe : Δ = (⟪p b, p b⟫ - 2 * ⟪p a, p b⟫ + ⟪p a, p a⟫) * (α + β) - (⟪p b, p k⟫ - ⟪p a, p b⟫ - ⟪p a, p k⟫ + ⟪p a, p a⟫) ^ 2 := by
      rw [hΔ, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, eα, eβ]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm (p a) (p b), real_inner_comm (p a) (p k)]
      ring
    rw [va, vb, Δe, eα, eβ]
    generalize ⟪p a, p a⟫ = gaa at *
    generalize ⟪p b, p b⟫ = gbb at *
    generalize ⟪p k, p k⟫ = gkk at *
    generalize ⟪p a, p b⟫ = gab at *
    generalize ⟪p a, p k⟫ = gak at *
    generalize ⟪p b, p k⟫ = gbk at *
    generalize ‖u‖ ^ 2 = W at *
    obtain ⟨Da, hDa⟩ : ∃ D, D = gbk - gab - gak + gaa := ⟨_, rfl⟩
    obtain ⟨Db, hDb⟩ : ∃ D, D = gak - gab - gbk + gbb := ⟨_, rfl⟩
    obtain ⟨Dk, hDk⟩ : ∃ D, D = gab - gak - gbk + gkk := ⟨_, rfl⟩
    have Aa : gbk = W + c a * Da - (c a * (1 - c a) * Da + c b * (1 - c b) * Db + c k * (1 - c k) * Dk) := by
      rw [hDa, hDb, hDk]; linear_combination oa
    have Ab : gak = W + c b * Db - (c a * (1 - c a) * Da + c b * (1 - c b) * Db + c k * (1 - c k) * Dk) := by
      rw [hDa, hDb, hDk]; linear_combination ob
    have Ak : gab = W + c k * Dk - (c a * (1 - c a) * Da + c b * (1 - c b) * Db + c k * (1 - c k) * Dk) := by
      rw [hDa, hDb, hDk]; linear_combination ok
    have eaa : gaa = Da - gbk + gab + gak := by linarith
    have ebb : gbb = Db - gak + gab + gbk := by linarith
    have ekk : gkk = Dk - gab + gak + gbk := by linarith
    have ec : c a = 1 - c b - c k := by linarith
    rw [eaa, ebb, ekk, Aa, Ab, Ak, ec]
    ring
  have Ra : R a = q a a + q a b + q a k - 1 := by rw [hR, sum3 _ hab hbk hak]
  have va0 : ⟪p a, v⟫ = ‖u‖ ^ 2 * (α + β) + c b ^ 2 * Δ := by
    have e : c a + c k = 1 - c b := by linarith
    rw [e] at cx
    linear_combination cx + c b * diff
  rw [vak] at key
  have k2 : q a b * (⟪p a, v⟫ - ⟪p b, v⟫) ≤ R a * ⟪p a, v⟫ := by rw [Ra]; linear_combination key
  rw [diff, va0] at k2
  rw [nn] at hlt
  exact absurd hlt (not_lt.2 (by linear_combination k2))

theorem long_altitude : LocallyForPiercingSumOneAndLongBaseAltitude := by
  intro x q c u Δ h hq B hc hs p hu a b k hab hbk hak cbk hΔ hle
  by_contra hN
  obtain ⟨-, -, cpos, u0⟩ := sum_one h hq B hc hs hu hN
  obtain ⟨g, -, diag, below, -, -, height⟩ := setup h hq
  refine hN (altitude_in_face x q (fun i => ∑ l, q i l - 1) c u Δ h hq B (fun _ => rfl) hc hs hu a b k hab hbk hak cbk hΔ ?_)
  have Ra := height a
  have ne : p a ≠ p k := fun e => by
    have d : ⟪g a, p a⟫ = 1 := diag a
    have l : ⟪g a, p k⟫ < 1 := below a k hak
    rw [← e, d] at l
    exact lt_irrefl _ l
  have D0 : 0 < ‖p a - p k‖ ^ 2 * ‖u‖ ^ 2 := mul_pos (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ne)) 2) (pow_pos u0 2)
  have Δ0 : 0 < Δ := pos_of_mul_pos_right (D0.trans_le hle) (mul_pos (cpos b) (cpos k)).le
  have e : c a * (∑ l, q a l - 1) = q a a := by rw [hc]; exact div_mul_cancel₀ _ Ra.ne'
  have hs3 : c a + c b + c k = 1 := by rw [← sum3 c hab hbk hak]; exact hs
  have key : c k * (∑ l, q a l - 1) < q a b - c b * (∑ l, q a l - 1) := by
    have s := sum3 (q a) hab hbk hak
    have ec : c k = 1 - c a - c b := by linarith
    rw [ec]
    linear_combination B a k hak - e + s
  have m := mul_lt_mul_of_pos_right key (mul_pos (cpos b) Δ0)
  have m' := mul_le_mul_of_nonneg_left hle Ra.le
  linear_combination m + m'

end MinimalityExtra.SimpleShape

namespace MinimalityExtra

theorem locallyForBaseNormalSumAboveOne : LocallyForBaseNormalSumAboveOne := SimpleShape.normal_sum
theorem locallyForPairBelowOneAndSecondRow : LocallyForPairBelowOneAndSecondRow := SimpleShape.two_rows
theorem locallyForPairBelowOneAndLargerPiercingNumber : LocallyForPairBelowOneAndLargerPiercingNumber := SimpleShape.larger_piercing
theorem baseCornerBoundForEdgesNotAcute : BaseCornerBoundForEdgesNotAcute := SimpleShape.corner
theorem baseCornerBoundForPiercingSumOne : BaseCornerBoundForPiercingSumOne := SimpleShape.corner_solid
theorem locallyForPiercingSumOneAndAltitudeInAFace : LocallyForPiercingSumOneAndAltitudeInAFace := SimpleShape.altitude_in_face
theorem locallyForPiercingSumOneAndLongBaseAltitude : LocallyForPiercingSumOneAndLongBaseAltitude := SimpleShape.long_altitude

/-- `BaseCornerBoundForEdgesNotAcute` can be applied, and the bound can be an equality: three perpendicular edges of length one. -/
example : ∃ (p : Fin 3 → EuclideanSpace ℝ (Fin 3)) (c D : Fin 3 → ℝ) (u : EuclideanSpace ℝ (Fin 3)),
    ∑ l, c l = 1 ∧ u = ∑ l, c l • p l ∧ (∀ l, ⟪p l, u⟫ = ‖u‖ ^ 2) ∧ (∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ 0) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i = ⟪p j - p i, p k - p i⟫) ∧ D 0 * ‖u‖ ^ 2 = c 1 * c 2 * (D 0 * D 1 + D 1 * D 2 + D 2 * D 0) := by
  have o : Orthonormal ℝ (EuclideanSpace.basisFun (Fin 3) ℝ) := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  set p : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun l => EuclideanSpace.basisFun (Fin 3) ℝ l with hp
  have ip : ∀ i j, ⟪p i, p j⟫ = if i = j then (1 : ℝ) else 0 := fun i j => orthonormal_iff_ite.1 o i j
  set u : EuclideanSpace ℝ (Fin 3) := ∑ l, (1 / 3 : ℝ) • p l with hu
  have pu : ∀ l, ⟪p l, u⟫ = 1 / 3 := fun l => by
    simp only [hu, inner_sum, real_inner_smul_right, ip, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have uu : ‖u‖ ^ 2 = 1 / 3 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [hu]
    rw [sum_inner]
    simp only [real_inner_smul_left, pu, Fin.sum_univ_three]
    norm_num
  refine ⟨p, fun _ => 1 / 3, fun _ => 1, u, by norm_num [Fin.sum_univ_three], rfl, fun l => by rw [pu, uu], fun i j h => by rw [ip, ite_eq_right h], ?_, by rw [uu]; norm_num⟩
  intro i j k hij hjk hik
  simp only [inner_sub_left, inner_sub_right, ip, ite_eq_right hij.symm, ite_eq_right hik, ite_eq_right hjk, ite_true]
  norm_num

end MinimalityExtra
