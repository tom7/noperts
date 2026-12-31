module

public import MinimalityExtra.TieInAPair

/-!
# A tie in a pair and two more large entries

The notation is that of `MinimalityExtra/TieInAPair.lean`. The origin is the common point of the three planes; `I, J, K = P 0, P 1, P 2`, `X = J + u K`,
`Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c 0 • I + c 1 • J + c 2 • K`. In the numbers of the solid, `u = g 0`, `b = g 1`, `v = b 1`,
`p = b 2`, `q = g 2`.

`tie_two_large`: `1 < v` and `(p - 1) (v - 1) ≤ b q (1 - u)`. The three products with `K` are those of the view `(b (1 - u), v - 1, 0)`, of `Y - K`
and of `J - K`. `two_large_core` is the theorem in the coordinates.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TiePair

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices MinimalityExtra.ThreeLargeEntries
open MinimalityExtra.LeverPentagon (locallyRupert_of_outline)

variable {N : Nums} {P : Fin 3 → ℝ³}

/-! ## The view along the two tied heights of `J` and `X` -/

/-- The view in which the heights of `I` and `J` give the row for `tie_two_large`. -/
noncomputable def flatView (N : Nums) : Fin 3 → ℝ := ![N.b * (1 - N.u), N.v - 1, 0]

/-- **The outline `I`, `J`, `X`, `Y`.** If the solid is not locally Rupert, then `K` is not higher than the origin in the view `flatView`. -/
theorem flat_row (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 ≤ N.b) (u1 : N.u ≤ 1) (v1 : 1 < N.v) (q1 : N.q ≤ 1)
    (h : (N.p - 1) * (N.v - 1) ≤ N.b * N.q * (1 - N.u)) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) : ⟪P 2, vec P (flatView N)⟫ ≤ 0 := by
  by_contra! k0
  have G' := G
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G'
  have w := sub_nonneg.2 u1
  have v0 := sub_pos.2 v1
  have q0 := sub_nonneg.2 q1
  have b' := sub_nonneg.2 b1
  have bw := mul_nonneg b.le w
  have ne : ∃ i, flatView N i ≠ 0 := ⟨1, by simpa [flatView] using v0.ne'⟩
  have o := outline_ev (N := N) (P := P) (r := flatView N) (d := ![1, 0, -1]) (c := ![0, 1, 3, 4]) hD ne fun i => by
    have s01 : Side N (flatView N) ![1, 0, -1] 0 1 := by
      intro s s1 s2
      fin_cases s
      · exact absurd rfl s1
      · exact absurd rfl s2
      · left; simp [cdet, Nums.e, flatView]; linarith
      · left; simp [cdet, Nums.e, flatView, ha]; nlinarith [mul_pos u (show 0 < N.b * (1 - N.u) + (N.v - 1) by linarith)]
      · left; simp [cdet, Nums.e, flatView]; nlinarith [mul_pos v (show 0 < N.b * (1 - N.u) + (N.v - 1) by linarith)]
      · right; constructor <;> simp [cdet, Nums.e, flatView]; linarith
      · left; simp [cdet, Nums.e, flatView]; nlinarith [mul_pos c3 (show 0 < N.b * (1 - N.u) + (N.v - 1) by linarith)]
    have s13 : Side N (flatView N) ![1, 0, -1] 1 3 := by
      intro s s1 s2
      fin_cases s
      · left; simp [cdet, Nums.e, flatView, ha]; nlinarith [mul_pos u (show 0 < N.b * (1 - N.u) + (N.v - 1) by linarith)]
      · exact absurd rfl s1
      · rcases bw.lt_or_eq with h | h
        · left; simp [cdet, Nums.e, flatView, ha]; nlinarith [mul_pos u h]
        · right; constructor <;> simp [cdet, Nums.e, flatView, ha]
          · exact .inr (by simpa [b.ne'] using h.symm)
          · exact u
      · exact absurd rfl s2
      · left; simp [cdet, Nums.e, flatView, ha]; nlinarith [mul_pos (mul_pos u b) (show 0 < (1 - N.u) + (N.v - 1) by linarith)]
      · left; simp [cdet, Nums.e, flatView, ha]; nlinarith [mul_pos u (mul_pos p v0), mul_nonneg u.le (mul_nonneg bw q0)]
      · left; simp [cdet, Nums.e, flatView, ha]
        nlinarith [mul_pos u (mul_pos c1 v0), mul_nonneg u.le (mul_nonneg bw (show 0 ≤ 1 - N.c₂ by linarith))]
    have s34 : Side N (flatView N) ![1, 0, -1] 3 4 := by
      have vu : 0 < N.v - N.u := by linarith
      intro s s1 s2
      fin_cases s
      · left; simp [cdet, Nums.e, flatView, ha]; nlinarith [mul_pos vu (show 0 < N.b + (N.v - 1) by linarith)]
      · left; simp [cdet, Nums.e, flatView, ha]; nlinarith [mul_pos vu (mul_pos b u)]
      · right; constructor <;> simp [cdet, Nums.e, flatView, ha]
        · ring
        · nlinarith [mul_pos v0 v0, mul_nonneg bw v0.le, mul_pos b v0, mul_nonneg b.le w]
      · exact absurd rfl s1
      · exact absurd rfl s2
      · left; simp [cdet, Nums.e, flatView, ha]
        nlinarith [mul_pos vu (mul_pos p v0), mul_nonneg vu.le (mul_nonneg b.le (show 0 ≤ 1 - N.q * (1 - N.u) by nlinarith [mul_nonneg q0 u.le])), mul_pos vu (mul_pos b u)]
      · left; simp [cdet, Nums.e, flatView, ha]
        have t : 0 < 1 - N.c₃ - N.c₂ * (1 - N.u) := by nlinarith [mul_nonneg c2.le u.le]
        nlinarith [mul_pos vu (mul_pos c1 v0), mul_pos vu (mul_pos b t)]
    have s40 : Side N (flatView N) ![1, 0, -1] 4 0 := by
      intro s s1 s2
      fin_cases s
      · exact absurd rfl s2
      · left; simp [cdet, Nums.e, flatView]; nlinarith [mul_pos v0 v, mul_nonneg bw v.le]
      · left; simp [cdet, Nums.e, flatView]; nlinarith [mul_pos v0 (show 0 < N.v + N.b - 1 by linarith)]
      · left; simp [cdet, Nums.e, flatView, ha]; nlinarith [mul_pos v0 v, mul_nonneg bw v.le, mul_nonneg v0.le (mul_nonneg b' u.le)]
      · exact absurd rfl s1
      · have e : 0 ≤ N.v * (N.b * N.q * (1 - N.u) - (N.p - 1) * (N.v - 1)) := mul_nonneg v.le (by linarith)
        rcases e.lt_or_eq with e | e
        · left; simp [cdet, Nums.e, flatView]; nlinarith
        · right; constructor <;> simp [cdet, Nums.e, flatView]
          · linear_combination -e
          · have : 0 ≤ (N.b - 1) * N.q := mul_nonneg b' q.le
            have : 0 < N.v * N.q := mul_pos v q
            nlinarith
      · left; simp [cdet, Nums.e, flatView]
        nlinarith [mul_pos v0 (mul_pos v (show 0 < 1 - N.c₁ by linarith)), mul_nonneg v0.le (mul_nonneg b' c3.le), mul_nonneg bw (mul_nonneg v.le c2.le)]
    fin_cases i
    exacts [s01, s13, s34, s40]
  have L := diag_limit (x := pt N P) (a := 0) (b := 1) (c := 3) (d := 4) (V := vec P (flatView N)) (D := vec P ![1, 0, -1]) (o.mono fun τ o => diagonals hL (by decide) o)
  have vv := real_inner_self_pos.2 (vec_ne hD ne)
  rw [inner_vec] at vv
  unfold Diag at L
  simp only [pt0, pt1, pt3, pt4, ha] at L
  generalize vec P (flatView N) = W at vv L k0
  simp [flatView] at vv
  have uk := mul_pos u k0
  rcases L with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have vk := mul_pos v k0
    have i0 : ⟪P 0, W⟫ < 0 := by
      by_contra! i0
      linarith [mul_nonneg b' i0]
    have x1 := mul_nonpos_of_nonneg_of_nonpos bw i0.le
    have x2 := mul_neg_of_pos_of_neg v0 (h1.trans_lt i0)
    linarith
  · linarith

/-- **Two large entries, in the coordinates.** -/
theorem two_large_core (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 ≤ N.b) (u1 : N.u ≤ 1) (v1 : 1 < N.v) (q1 : N.q ≤ 1)
    (hZ : N.b * (1 - N.q) < N.p) (h : (N.p - 1) * (N.v - 1) ≤ N.b * N.q * (1 - N.u)) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) : False := by
  have K := self_pos hD
  have r := flat_row hD G ha b1 u1 v1 q1 h hL
  rw [inner_vec'] at r
  simp [flatView] at r
  have A : N.A < 0 := by
    have := mul_neg_of_pos_of_neg G.p (sub_neg.2 v1)
    have := mul_nonneg G.b.le (sub_nonneg.2 q1)
    rw [Nums.A]; linarith
  rcases front hD G ha b1 hZ hL with ⟨A', -⟩ | ⟨-, h1, h2, h3, h4⟩
  · exact lt_asymm A A'
  · simp only [pt1, pt2, pt4] at h2 h4
    -- `K` is not higher than `Y` and than `J`
    have x1 := mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 h2)
    have x2 := mul_nonneg (sub_pos.2 v1).le (sub_nonneg.2 h4)
    have x3 := mul_pos (mul_pos G.u (sub_pos.2 v1)) K
    rw [real_inner_comm (P 0) (P 2), real_inner_comm (P 1) (P 2)] at r
    linarith

/-! ## The statements for six points and a tip -/

/-- From the six points and the tip to the coordinates. -/
theorem coordinates_of (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l)
    (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2))
    (hc : ∀ l, 0 < c l) (hs : ∑ l, c l < 1) (e1 : b 0 = 1)
    (hL : ¬ IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l})) :
    let N : Nums := ⟨b 0, g 1, g 0, b 1, b 2, g 2, c 0, c 1, c 2⟩
    N.Good ∧ det3 (P 0) (P 1) (P 2) ≠ 0 ∧ ¬ IsLocallyRupert (univ.image (pt N P)) ∧ g 1 * (1 - g 2) < b 2 ∧ (1 < b 1 → g 2 ≤ 1) := by
  intro N
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := sixPoints_coef (b := b) (g := g) hs.ne
  have S := shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) hcl hc hs)
  have hp := independent hP hs.ne
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have en : nums (tipRows b g c) c 0 1 2 = N := by simp only [nums, r01, r02, r12, r10, r20, r21, N]
  have eP : three (fun l => P l - ∑ m, c m • P m) c 0 1 2 = P := by
    funext l
    fin_cases l <;> exact sixPoints_from hs.ne _
  have G := good S hs d01 d12 d02
  have D := three_det hp S.c_pos hs d01 d12 d02
  have hZ := behind S hs d01 d12 d02 (r01.trans e1)
  rw [en] at G
  rw [eP] at D
  rw [r10, r21, r20] at hZ
  refine ⟨G, D, fun h => hL (EdgeShadowRules.of_tip hs.ne ?_), hZ, fun v1 => ?_⟩
  · refine back S hs d01 d12 d02 ?_
    rwa [en, eP]
  · by_contra! q1
    exact hL (EdgeShadowRules.of_tip hs.ne (ReciprocalPair.pair hp S d12 (r12.symm ▸ v1) (r21.symm ▸ q1)))

/-- **The cases of a tie in a pair**, from `cases_of_tie`. Let `b 0 = 1 ≤ g 1` and suppose that the solid is not locally Rupert. Put
`A = b 2 (1 - b 1) - g 1 (1 - g 2)`. Then `1 < g 1`, `g 0 ≤ 1`, and `g 2 ≤ 1` and `0 < A`, or `1 < b 1`, `1 < b 2` and `g 2 < 1`, or `1 < b 2` and `0 < A`. -/
theorem pair_cases (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l)
    (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2))
    (hc : ∀ l, 0 < c l) (hs : ∑ l, c l < 1) (e1 : b 0 = 1) (e2 : 1 ≤ g 1)
    (hL : ¬ IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l})) :
    1 < g 1 ∧ g 0 ≤ 1 ∧ (g 2 ≤ 1 ∧ 0 < b 2 * (1 - b 1) - g 1 * (1 - g 2) ∨ (1 < b 1 ∧ 1 < b 2 ∧ g 2 < 1) ∨
      1 < b 2 ∧ 0 < b 2 * (1 - b 1) - g 1 * (1 - g 2)) := by
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := sixPoints_coef (b := b) (g := g) hs.ne
  have S := shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) hcl hc hs)
  obtain ⟨c1, c2, c3⟩ := cases_of_tie (i := 0) (j := 1) (k := 2) (independent hP hs.ne) S (by decide) (by decide) (by decide) (r01.trans e1)
    (r10.symm ▸ e2) fun h => hL (EdgeShadowRules.of_tip hs.ne h)
  rw [r10] at c1
  rw [r02] at c2
  refine ⟨c1, c2, ?_⟩
  rcases c3 with L | T | R
  · have a := L.front
    have q := L.small
    simp only [cross, r12, r10, r20, r21] at a q
    exact .inl ⟨q, a⟩
  · have p := T.large
    have v := T.large'
    have q := T.small
    rw [r20] at p
    rw [r12] at v
    rw [r21] at q
    exact .inr (.inl ⟨v, p, q⟩)
  · have p := R.large
    have a := R.front
    rw [r20] at p
    simp only [cross, r12, r10, r20, r21] at a
    exact .inr (.inr ⟨p, a⟩)

/-- **A tie in a pair and two more large entries.** The solid and the hypotheses are those of `MinimalityExtra.SixVerticesWithATieInAPairAreLocallyRupert`. If `1 < v` and
`(p - 1) (v - 1) ≤ b q (1 - u)`, where `u = g 0`, `b = g 1`, `v = b 1`, `p = b 2`, `q = g 2`, then the solid is locally Rupert. -/
theorem tie_two_large (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l)
    (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2))
    (hc : ∀ l, 0 < c l) (hs : ∑ l, c l < 1) (e1 : b 0 = 1) (e2 : 1 ≤ g 1) (v1 : 1 < b 1)
    (h : (b 2 - 1) * (b 1 - 1) ≤ g 1 * g 2 * (1 - g 0)) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l}) := by
  by_contra hL
  obtain ⟨G, D, hN, hZ, q1⟩ := coordinates_of P b g c hP h0 hcl hc hs e1 hL
  have u1 : g 0 ≤ 1 := (pair_cases P b g c hP h0 hcl hc hs e1 e2 hL).2.1
  exact two_large_core D G e1 e2 u1 v1 (q1 v1) hZ h hN

/-! ## Examples -/

/-- An example for `tie_two_large`: `u = q = 1 / 2`, `b = v = 2`, `p = 6 / 5`. -/
theorem tie_two_large_example {P : Fin 3 → ℝ³} (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 2, 6 / 5] : Fin 3 → ℝ) l • P (l + 1) + (![1 / 2, 2, 1 / 2] : Fin 3 → ℝ) l • P (l + 2))
      ∪ {∑ l, (1 / 4 : ℝ) • P l}) :=
  tie_two_large P ![1, 2, 6 / 5] ![1 / 2, 2, 1 / 2] (fun _ => 1 / 4) hP (fun l => by fin_cases l <;> norm_num)
    (fun l => by fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail]) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three])
    rfl (by norm_num) (by norm_num) (by norm_num)

end MinimalityExtra.TiePair
