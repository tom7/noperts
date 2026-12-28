module

public import MinimalityExtra.OneWrongSignCorners

/-!
# Views at directed corners for the type of the Septopert

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`,
with `q i l < 1` for `i ≠ l`.

- `height_aux`: the inequality of the height lemma, for numbers.
- `heightAtADirectedCorner`: if the solid is not locally Rupert, then `p j` has a positive height in the direction `x (3 + k) - x i`.
- `locallyRupertForAViewAtADirectedCorner`: if the face behind the corner sees the view along `x (3 + m) - x o` from the front, the view needs only two
  comparisons of heights.
- `guard_of_signs`: the face behind the corner sees the view from the front, under conditions on signs.
- `exchange`: under some linear relations between the coordinates, the view at the corner `x (3 + i) - x j` follows from the heights in two other directions.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.DirectedCorners

open TipPiercing Below AcuteBase OneWrongSign

/-- **The height lemma for numbers.** Here `M`, `K` are the squared lengths of `p j`, `p k`, the numbers `-u`, `-w` are the products of `p j` with `p i`, `p k`,
and `l`, `s`, `t` are the coordinates of `x (3 + k)`. -/
theorem height_aux {M K u w l s t : ℝ} (M0 : 0 < M) (u0 : 0 ≤ u) (l1 : l < 1) (sig : 0 < l + s - 1) (t0 : 0 < t)
    (side : t * (K + M + 2 * w) ≤ (t + (l + s - 1)) * (M + w)) (cs : w ^ 2 ≤ M * K) : 0 < s * M + (1 - l) * u - t * w := by
  by_contra h
  have h1 : 0 < (1 - l) * (M + u) := mul_pos (sub_pos.2 l1) (by linarith only [M0, u0])
  have h2 : (l + s - 1) * M < t * w := by linarith only [h, h1]
  have w0 : 0 < w := pos_of_mul_pos_right (lt_trans (mul_pos sig M0) h2) t0.le
  have h3 : t * K < (l + s - 1) * w := by linarith only [side, h2]
  have h4 : t * w ^ 2 < M * ((l + s - 1) * w) := by
    linarith only [mul_le_mul_of_nonneg_left cs t0.le, mul_lt_mul_of_pos_left h3 M0]
  have h5 : t * w < (l + s - 1) * M := lt_of_mul_lt_mul_right (by linarith only [h4] : t * w * w < (l + s - 1) * M * w) w0.le
  exact lt_irrefl _ (h2.trans h5)

example : (0 : ℝ) < 1 * 1 + (1 - 1 / 2) * 0 - 1 / 2 * 0 :=
  height_aux (M := 1) (K := 1) (w := 0) one_pos le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The height of a vertex next to the tip at a directed corner. -/
theorem _root_.MinimalityExtra.heightAtADirectedCornerOfSolidThatIsNotLocallyRupert :
    HeightAtADirectedCornerOfSolidThatIsNotLocallyRupert := by
  intro x q faces hq B hN i j k hij hjk hik
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten faces) hq
  obtain ⟨h, hh⟩ := faces {3, 4, 5} (by decide)
  have sig : 0 < q k i + q k j - 1 :=
    sub_pos.2 (Cap.one (H.perm hik.symm hij hjk.symm).toCap (not_perm hik.symm hij hjk.symm hN))
  have u0 := no_acute_perm hij.symm hik hjk H hh hN B
  have w0 := no_acute_perm hjk hik.symm hij.symm H hh hN B
  have M0 : 0 < ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - x 6⟫ := by
    refine real_inner_self_pos.2 (sub_ne_zero.2 ?_)
    fin_cases j <;> exact H.injective.ne (by decide)
  have t0 : 0 < q k k := H.nums.pos k k
  have hR : ∑ l, q k l - 1 = q k k + (q k i + q k j - 1) := by rw [sum_three' _ hij hjk hik]; ring
  have R0 : 0 < ∑ l, q k l - 1 := by rw [hR]; exact add_pos t0 sig
  have side := piercingNumberAndSideForCoordinatesBelowOne x q (fun l => ∑ m, q l m - 1) (fun l => q l l / (∑ m, q l m - 1)) faces hq
    (fun _ => rfl) (fun _ => rfl) B hN k j hjk.symm
  rw [div_mul_eq_mul_div, div_le_iff₀ R0, hR, ← real_inner_self_eq_norm_sq, ← sub_sub_sub_cancel_right (![x 0, x 1, x 2] k) (![x 0, x 1, x 2] j) (x 6),
    ← sub_sub_sub_cancel_right (![x 0, x 1, x 2] j) (![x 0, x 1, x 2] k) (x 6)] at side
  have cs := real_inner_mul_inner_self_le (![x 0, x 1, x 2] j - x 6) (![x 0, x 1, x 2] k - x 6)
  rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] k) (![x 0, x 1, x 2] i) (x 6), hq k, sum_three' _ hij hjk hik]
  generalize ![x 0, x 1, x 2] i - x 6 = P at *
  generalize ![x 0, x 1, x 2] j - x 6 = Q at *
  generalize ![x 0, x 1, x 2] k - x 6 = S at *
  simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_comm Q S] at side u0 w0 ⊢
  have := height_aux (M := ⟪Q, Q⟫) (K := ⟪S, S⟫) (u := -⟪Q, P⟫) (w := -⟪Q, S⟫) (l := q k i) (s := q k j) (t := q k k) M0
    (by linarith only [u0]) (B k i hik.symm) sig t0 (by linarith only [side]) (by linarith only [cs, sq ⟪Q, S⟫, neg_sq ⟪Q, S⟫])
  linarith only [this]

/-- The view at a directed corner. -/
theorem _root_.MinimalityExtra.locallyRupertForAViewAtADirectedCorner : LocallyRupertForAViewAtADirectedCorner := by
  intro x q faces hq B m o r hmo hmr hor g hg v hv guard h1 h2
  by_contra hN
  have J := heightAtADirectedCornerOfSolidThatIsNotLocallyRupert x q faces hq B hN o r m hor hmr.symm hmo.symm
  rw [← hv] at J
  exact hN (second_corner x q faces hq r m o hmr.symm hmo hor.symm (B m o hmo) g hg v hv guard J h1 h2)

/-- **The face behind a directed corner is seen from the front** if the product of its normal `g` with `x o - x 6` is not positive, or if the product with `x r
- x 6` is not negative and
`1 ≤ q m m + q m o`. -/
theorem guard_of_signs (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (m o r : Fin 3) (hmo : m ≠ o) (hmr : m ≠ r) (hor : o ≠ r) (b : q m o < 1) (b' : q r m < 1)
    (g : ℝ³) (hg : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] m) g)
    (signs : ⟪g, ![x 0, x 1, x 2] o - x 6⟫ ≤ 0 ∨ (0 ≤ ⟪g, ![x 0, x 1, x 2] r - x 6⟫ ∧ 1 ≤ q m m + q m o)) :
    0 < ⟪g, ![x 3, x 4, x 5] m - ![x 0, x 1, x 2] o⟫ := by
  obtain ⟨t, f, g', H⟩ := exists_solid (nine_of_ten faces) hq
  have h0 : m = 0 → IsOuterNormal x {0, 4, 5} g := fun e => by subst e; exact hg
  have h1 : m = 1 → IsOuterNormal x {1, 3, 5} g := fun e => by subst e; exact hg
  have h2 : m = 2 → IsOuterNormal x {2, 3, 4} g := fun e => by subst e; exact hg
  have pos : 0 < ⟪g, ![x 0, x 1, x 2] m - x 6⟫ := by
    fin_cases m
    · simpa using less (h0 rfl) (i := 0) (j := 6) (by decide) (by decide)
    · simpa using less (h1 rfl) (i := 1) (j := 6) (by decide) (by decide)
    · simpa using less (h2 rfl) (i := 2) (j := 6) (by decide) (by decide)
  have no : ⟪g, ![x 0, x 1, x 2] o - x 6⟫ < ⟪g, ![x 0, x 1, x 2] m - x 6⟫ := by
    fin_cases m <;> fin_cases o <;> first
      | exact absurd rfl hmo
      | exact less (h0 rfl) (by decide) (by decide)
      | exact less (h1 rfl) (by decide) (by decide)
      | exact less (h2 rfl) (by decide) (by decide)
  have e : ⟪g, ![x 3, x 4, x 5] m - ![x 0, x 1, x 2] o⟫ = q m m * ⟪g, ![x 0, x 1, x 2] m - x 6⟫ + q m r * ⟪g, ![x 0, x 1, x 2] r - x 6⟫
      - (1 - q m o) * ⟪g, ![x 0, x 1, x 2] o - x 6⟫ := by
    rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] m) (![x 0, x 1, x 2] o) (x 6), inner_sub_right, hq m, sum_three' _ hmo hor hmr]
    simp only [inner_add_right, real_inner_smul_right]
    ring
  have on : ∀ (s : Finset (Fin 7)), IsOuterNormal x s g → ∀ a c : Fin 7, a ∈ s → c ∈ s → ⟪g, x a - x c⟫ = 0 := fun s h a c ha hc => by
    rw [inner_sub_right, (h c hc a).1 ha, sub_self]
  rw [e]
  rcases signs with no0 | ⟨nr, s1⟩
  · have inc : ⟪g, ![x 3, x 4, x 5] r - ![x 0, x 1, x 2] m⟫ = 0 := by
      fin_cases m <;> fin_cases r <;> first
        | exact absurd rfl hmr
        | exact on _ (h0 rfl) _ _ (by decide) (by decide)
        | exact on _ (h1 rfl) _ _ (by decide) (by decide)
        | exact on _ (h2 rfl) _ _ (by decide) (by decide)
    rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] r) (![x 0, x 1, x 2] m) (x 6), inner_sub_right, hq r, sum_three' _ hmo hor hmr] at inc
    simp only [inner_add_right, real_inner_smul_right] at inc
    have nr : 0 ≤ ⟪g, ![x 0, x 1, x 2] r - x 6⟫ := by
      refine (pos_of_mul_pos_right (a := q r r) ?_ (H.nums.pos r r).le).le
      linarith only [inc, mul_pos (sub_pos.2 b') pos, mul_nonpos_of_nonneg_of_nonpos (H.nums.pos r o).le no0]
    linarith only [mul_pos (H.nums.pos m m) pos, mul_nonneg (H.nums.pos m r).le nr, mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 b).le no0]
  · linarith only [mul_pos (sub_pos.2 b) (sub_pos.2 no), mul_nonneg (H.nums.pos m r).le nr, mul_le_mul_of_nonneg_right s1 pos.le]

/-- **The exchange.** Let `J = x (3 + i) - x j`, `W = x (3 + k) - x i`, `V = x (3 + j) - x k`. The first three relations say that `J = α V + β (x (3 + j) - x (3
+ k)) - κ p i`,
and the next three that `x (3 + i) - x (3 + k) = λ W - μ V + ν p k`.
The heights `D`, `E`, `S` in the directions `W` and `V` then give the two comparisons for the view along `J`.

Why: With `B = ⟨J, W⟩` the first identity gives `B > 0`, and the second one gives `⟨x (3 + i) - x (3 + k), J⟩ > 0` by the height lemma. -/
theorem exchange (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (B : ∀ i l, i ≠ l → q i l < 1) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (m : ℝ³) (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m)
    (corner : 0 < ⟪m, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫)
    (α β κ lam μ ν : ℝ) (α0 : 0 < α) (β0 : 0 ≤ β) (κ0 : 0 ≤ κ) (lam0 : 0 ≤ lam) (μ0 : 0 ≤ μ) (ν0 : 0 ≤ ν) (lamnu : 0 < lam + ν)
    (eα1 : q i i = α * q j i + β * (q j i - q k i) - κ) (eα2 : q i j - 1 = α * q j j + β * (q j j - q k j))
      (eα3 : q i k = α * (q j k - 1) + β * (q j k - q k k))
    (el1 : q i i - q k i = lam * (q k i - 1) - μ * q j i) (el2 : q i j - q k j = lam * q k j - μ * q j j)
      (el3 : q i k - q k k = lam * q k k - μ * (q j k - 1) + ν)
    (D : 0 < ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k⟫)
    (E : ⟪![x 3, x 4, x 5] k - ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ ≤ 0)
    (S : ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k⟫ ≤ 0) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have hR := heightAtADirectedCornerOfSolidThatIsNotLocallyRupert x q faces hq B hN j k i hjk hik.symm hij.symm
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten faces) hq
  obtain ⟨h, hh⟩ := faces {3, 4, 5} (by decide)
  have PQ := no_acute_perm hij hjk hik H hh hN B
  have PR := no_acute_perm hik hjk.symm hij H hh hN B
  have P0 : 0 < ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - x 6⟫ := by
    refine real_inner_self_pos.2 (sub_ne_zero.2 ?_)
    fin_cases i <;> exact H.injective.ne (by decide)
  have s0 : 0 < q k j := H.nums.pos k j
  have t0 : 0 < q k k := H.nums.pos k k
  have e : ∀ a b : Fin 3, ![x 3, x 4, x 5] a - ![x 0, x 1, x 2] b = (![x 3, x 4, x 5] a - x 6) - (![x 0, x 1, x 2] b - x 6) := fun _ _ => by abel
  have e' : ∀ a b : Fin 3, ![x 3, x 4, x 5] a - ![x 3, x 4, x 5] b = (![x 3, x 4, x 5] a - x 6) - (![x 3, x 4, x 5] b - x 6) := fun _ _ => by abel
  have PW : ⟪![x 0, x 1, x 2] i - x 6, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ < 0 := by
    rw [e, hq k, sum_three' _ hij hjk hik, inner_sub_right]
    simp only [inner_add_right, real_inner_smul_right]
    linarith only [mul_pos (sub_pos.2 (B k i hik.symm)) P0, mul_nonpos_of_nonneg_of_nonpos s0.le PQ, mul_nonpos_of_nonneg_of_nonpos t0.le PR]
  have J1 : ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j
      = α • (![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k) - β • (![x 3, x 4, x 5] k - ![x 3, x 4, x 5] j) - κ • (![x 0, x 1, x 2] i - x 6) := by
    have eb : q i j = α * q j j + β * (q j j - q k j) + 1 := by linarith only [eα2]
    rw [e, e, e', hq i, hq j, hq k, sum_three' _ hij hjk hik, sum_three' _ hij hjk hik, sum_three' _ hij hjk hik, eα1, eb, eα3]
    module
  have XZ : ![x 3, x 4, x 5] i - ![x 3, x 4, x 5] k
      = lam • (![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i) - μ • (![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k) + ν • (![x 0, x 1, x 2] k - x 6) := by
    have ea : q i i = q k i + lam * (q k i - 1) - μ * q j i := by linarith only [el1]
    have eb : q i j = q k j + lam * q k j - μ * q j j := by linarith only [el2]
    have ec : q i k = q k k + lam * q k k - μ * (q j k - 1) + ν := by linarith only [el3]
    rw [e', e, e, hq i, hq j, hq k, sum_three' _ hij hjk hik, sum_three' _ hij hjk hik, sum_three' _ hij hjk hik, ea, eb, ec]
    module
  have BW : 0 < ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ := by
    rw [J1]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i) (![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k)]
    linarith only [mul_pos α0 D, mul_nonpos_of_nonneg_of_nonpos β0 E, mul_nonpos_of_nonneg_of_nonpos κ0 PW.le]
  have CJ : 0 < ⟪![x 3, x 4, x 5] i - ![x 3, x 4, x 5] k, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ := by
    rw [XZ, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j) (![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i),
      real_inner_comm (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j) (![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k)]
    have hmS := mul_nonpos_of_nonneg_of_nonpos μ0 S
    rcases lt_or_eq_of_le lam0 with l | l
    · linarith only [mul_pos l BW, hmS, mul_nonneg ν0 hR.le]
    · rw [← l]; linarith only [hmS, mul_pos (show 0 < ν by linarith only [l, lamnu]) hR]
  refine hN (locallyRupertForAViewAtADirectedCorner x q faces hq B i j k hij hik hjk m hm _ rfl corner ?_ ?_)
  · rw [← sub_pos, ← inner_sub_left, ← e, real_inner_comm]; exact BW
  · rw [← sub_pos, ← inner_sub_left, ← e']; exact CJ

end MinimalityExtra.DirectedCorners
