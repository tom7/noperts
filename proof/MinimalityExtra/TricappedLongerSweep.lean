module

public import MinimalityExtra.TricappedSweepAtTheLevelOfTwoCorners
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

@[expose] public section

/-!
# The longer sweep for a tetrahedron with three caps

As in `TricappedViewsAtTheLevelOfTwoCorners` we turn through the views in which the corners `2` and `3` of the base have the same height. If the cap `6` is
lower than these two corners, and the cap `4` hides the edge `01`, then the view is unimodal after a small turn that lifts `2` over `3`. This holds whether the
cap `4` is higher or lower than the corner `2`: we only need it to be higher than the hub. So the condition on the cap `4` is not needed there, and the
sweep gives an inequality for the lengths and angles of the tetrahedron:

  `(e·e) (v·v + (α - g) v·w - g α w·w) ≥ (S + α β) (S - g β)`,

with `v = l - s m - (1 - s) w`, `e = m - w`, `S = -v·e`, `β = -w·e`, `g = s / d₂`, where `l`, `m`, `w` are the edges from the hub to `1`, `2`, `3`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval

open Minimality.HubW Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews

namespace Minimality.TricappedRows

/-! ### The outline `0 6 3 2 4` with the cap `4` above the hub -/

/-- The row for the outline `0 6 3 2 4`, with the peak at `2` or at `4`: the heights of `6`, `3`, `2` do not fall in this order while `4` is below the hub. -/
def RowB (L : Letters) : Prop := ∀ y z : ℝ, 0 < y → y + z < 1 → L.d1 * (1 - y - z) < 1 → L.d3 * (y + z - 1) < z → L.b21 * y < L.d2 →
  L.b31 * z < L.d3 → 0 < L.d3 * y + L.b32 * z →
  let h := L.h (-1) y z
  h 3 < h 6 → h 2 < h 3 → h 4 < 0 → False

variable {x : Fin 7 → ℝ³} {L : Letters} {Q A P T b β v : ℝ}

theorem rowB (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) : RowB L := by
  intro y z y0 c1 c2 c3 c4 c5 c6 h h1 h2 h3
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a1, -, -⟩ := numbers F.T M.k1
  obtain ⟨a4, a5, -⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, a8, a9⟩ := numbers F.T.rot M.k3
  rw [a1] at c2; rw [a7] at c3 c5 c6; rw [a5, a4] at c4; rw [a8] at c5; rw [a9] at c6
  have eu : ray x y z = U x (-1) y z := by simp only [ray, U]; module
  have lt : ∀ i j, h i < h j → ⟪x i, ray x y z⟫ < ⟪x j, ray x y z⟫ := fun i j k => by
    rw [eu, real_inner_comm, real_inner_comm (U x (-1) y z) (x j)]; exact (M.lt_iff _ _ _ _ _).2 k
  have h0 : h 0 = 0 := rfl
  refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) (outline06324 M.solid F y0 c1 c2 c3 c4 c5 c6) 0 fun l l1 l2 => ?_)
  fin_cases l
  exacts [absurd rfl l1, absurd rfl l2, Or.inl (lt 3 6 h1), Or.inl (lt 2 3 h2), Or.inr (lt 4 0 (h0 ▸ h3))]

/-! ### The views of the sweep -/

/-- The height of `1` over `2`, `3` stays positive up to `v = 1`. -/
theorem sweep_pos (A0 : 0 < A) {K : ℝ} (F0 : 0 < A + K * P) (v0 : 0 ≤ v) (vK : v ≤ K) : 0 < A + v * P := by
  rcases le_or_gt 0 P with p | p
  · linarith [mul_nonneg v0 p]
  · linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 vK) p.le]

example : (0 : ℝ) < 1 + 1 / 2 * -(1 / 2) := sweep_pos (K := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The pentagon.** If the cap `6` is lower than the corners `2`, `3` in the view `a + v n`, and `v` is small, then the solid is locally Rupert. -/
theorem no_pentagon (S : Shape L) (hB : RowB L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (v0 : 0 < v) (v1 : L.d1 * v < 1)
    (vη : v < 1 - (1 - L.η) * L.s) (X0 : 0 < A + v * P) (g1 : L.b21 * (A + v * P) < P + v * T) : False := by
  have P' := S.pos
  have T' := S.ratios
  have s1 : L.s < 1 := T'.sp.trans T'.p1
  have v2 : v < 1 := by
    have := mul_le_mul_of_nonneg_right S.d1 v0.le
    linarith
  have βv := mul_pos H.β0 v0
  have βv1 := mul_lt_mul_of_pos_left v2 H.β0
  obtain ⟨z, hz⟩ : ∃ z, z = b - β * v := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = z + v - 1 := ⟨_, rfl⟩
  have z0 : 0 < z := by linarith [H.βb]
  have zs : z < L.s := by linarith [H.bs]
  have yt : 0 < y + L.t := by
    have := mul_pos v0 (show 0 < 1 - β by linarith [H.βb, H.bs])
    linarith [H.tb]
  have yh : y < L.η * z := by
    have := mul_lt_mul_of_pos_left zs (show 0 < 1 - L.η from sub_pos.2 (T'.hr.trans T'.r1))
    linarith
  have Y0 : 0 < P + v * T := (mul_pos P'.b21 X0).trans g1
  have Q0 := F.Q0
  have hm : ∀ θ : ℝ, L.dot (0, 1, 0) (1, -(z - θ), y - θ) = Q * (P + v * T + θ * (1 - β)) := fun θ => by
    simp only [hy, hz, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have hw : ∀ θ : ℝ, L.dot vw (1, -(z - θ), y - θ) = Q * (P + v * T - θ * β) := fun θ => by
    simp only [hy, hz, vw, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have hM : ∀ θ : ℝ, L.dot L.uM (1, -(z - θ), y - θ) = L.c * (Q * (P + v * T - θ * β)) + Q * (A + v * P - θ * (L.s - b)) := fun θ => by
    simp only [hy, hz, Letters.uM, Letters.c, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have hW : ∀ θ : ℝ, L.dot L.uW (1, -(z - θ), y - θ) = L.K * (Q * (P + v * T + θ * (1 - β))) + Q * (A + v * P + θ * (b - 1 + L.t)) := fun θ => by
    simp only [hy, hz, Letters.uW, Letters.K, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have eη : L.b32 * L.η = L.d3 := mul_div_cancel₀ _ P'.b32.ne'
  have es : L.b21 * L.s = L.d2 := mul_div_cancel₀ _ P'.b21.ne'
  have et : L.b31 * L.t = L.d3 := mul_div_cancel₀ _ P'.b31.ne'
  have dv : v ≤ L.d3 * v := le_mul_of_one_le_left v0.le S.d3.le
  have small := (eventually_pos (-1) z0).and ((eventually_pos (-1) yt).and (eventually_pos (L.b21 * (L.s - b) - β) (sub_pos.2 g1)))
  obtain ⟨θ, ⟨k1, k2, k3⟩, θ0⟩ := (small.and self_mem_nhdsWithin).exists
  replace θ0 : 0 < θ := θ0
  have neg : ∀ w : ℝ × ℝ × ℝ, L.dot w (-1, z - θ, -(y - θ)) = -L.dot w (1, -(z - θ), y - θ) := fun w => by simp only [Letters.dot]; ring
  refine hB (z - θ) (-(y - θ)) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have e : 1 - (z - θ) - -(y - θ) = v := by rw [hy]; ring
    rw [e]; exact v1
  · have e : z - θ + -(y - θ) - 1 = -v := by rw [hy]; ring
    rw [e]; linarith
  · rw [← es]; exact mul_lt_mul_of_pos_left (by linarith) P'.b21
  · rw [← et]; exact mul_lt_mul_of_pos_left (by linarith) P'.b31
  · have := mul_pos P'.b32 (show 0 < L.η * (z - θ) - (y - θ) by
      have := mul_nonneg θ0.le (sub_nonneg.2 (T'.hr.trans T'.r1).le)
      linarith)
    rw [← eη]; linarith
  · have k : L.dot L.uM (1, -(z - θ), y - θ) / L.mu < L.dot vw (1, -(z - θ), y - θ) := by
      rw [div_lt_iff₀ P'.mu, hM, hw, mu_eq' P']
      have := mul_lt_mul_of_pos_left ((lt_div_iff₀' P'.b21).2 (show L.b21 * (A + v * P - θ * (L.s - b)) < P + v * T - θ * β by linarith)) Q0
      linear_combination this
    rw [h_three, h_six P', neg, neg, neg_div]
    exact neg_lt_neg k
  · rw [h_two, h_three, neg, neg, hm, hw]
    have := mul_pos Q0 θ0
    linarith
  · have tb : 0 ≤ b - 1 + L.t := by linarith [H.tb]
    have K0 : 0 ≤ L.K := by unfold Letters.K; linarith [T'.tk]
    have Y1 : 0 ≤ P + v * T + θ * (1 - β) := add_nonneg Y0.le (mul_nonneg θ0.le (by linarith [H.βb, H.bs]))
    have k : 0 < L.dot L.uW (1, -(z - θ), y - θ) / L.om := by
      refine div_pos ?_ P'.om
      rw [hW]
      exact add_pos_of_nonneg_of_pos (mul_nonneg K0 (mul_nonneg Q0.le Y1)) (mul_pos Q0 (add_pos_of_pos_of_nonneg X0 (mul_nonneg θ0.le tb)))
    rw [h_four P', neg, neg_div]
    exact neg_lt_zero.2 k

/-- What the rows say about the height of `1` over `2`, `3`: it is positive for `0 ≤ v ≤ 1`. -/
theorem sweep_height_pos (S : Shape L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (v0 : 0 ≤ v) (v1 : v ≤ 1) : 0 < A + v * P := by
  have T' := S.ratios
  have K1 : 1 < L.K := by unfold Letters.K; linarith [T'.tk]
  have β1 : β < 1 := by linarith [H.βb, H.bs, T'.sp, T'.p1]
  have U0 : 0 < b + L.k - L.K * β := by
    have h1 := mul_pos (sub_pos.2 T'.tk) (sub_pos.2 β1)
    unfold Letters.K; linarith [H.βb, T'.t0]
  have F0 : 0 < A + L.K * P := (mul_pos (show 0 < L.p - b by linarith [H.bs, T'.sp]) U0).trans_le H.W
  exact sweep_pos F.A0 F0 v0 (v1.trans K1.le)

/-- **The longer sweep.** At the end `α` of the sweep the cap `6` is not lower than the corners `2`, `3`. -/
theorem longer_level (S : Shape L) (hB : RowB L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) {α : ℝ} (α0 : 0 < α) (α1 : L.d1 * α ≤ 1)
    (αη : α ≤ 1 - (1 - L.η) * L.s) : P + α * T ≤ L.b21 * (A + α * P) := by
  have P' := S.pos
  by_contra hc
  obtain ⟨ε, ⟨k1, k2⟩, ε0⟩ := (((eventually_pos (-1) α0).and (eventually_pos (L.b21 * P - T)
    (show 0 < P + α * T - L.b21 * (A + α * P) by linarith))).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have v0 : 0 < α - ε := by linarith
  have vα : α - ε < α := by linarith
  have v1 := (mul_lt_mul_of_pos_left vα P'.d1).trans_le α1
  have v2 : α - ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_right S.d1 v0.le
    linarith
  exact no_pentagon S hB F H v0 v1 (vα.trans_le αη) (sweep_height_pos S F H v0.le v2) (by linarith)

/-- **Past the wall.** If `b₂₁ < b₃₁`, the sweep goes on to `α ≤ c`. -/
theorem longer_level_past (S : Shape L) (R : Rows30 L) (hA : RowA L) (hB : RowB L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (bb : L.b21 < L.b31)
    {α : ℝ} (α0 : 0 < α) (α1 : L.d1 * α ≤ 1) (αc : α ≤ L.c) : P + α * T ≤ L.b21 * (A + α * P) := by
  have P' := S.pos
  have T' := S.ratios
  by_contra hc
  have f1 : 0 < P + α * T - L.b21 * (A + α * P) := by linarith
  have le1 : ∀ v, 0 ≤ v → v < α → L.d1 * v < 1 ∧ v ≤ 1 := fun v v0 vα => by
    have h1 := (mul_lt_mul_of_pos_left vα P'.d1).trans_le α1
    refine ⟨h1, ?_⟩
    have := mul_le_mul_of_nonneg_right S.d1 v0
    linarith
  have η0 : 0 < 1 - (1 - L.η) * L.s := by
    have h1 := mul_le_mul_of_nonneg_left (T'.sp.trans T'.p1).le (show 0 ≤ 1 - L.η from sub_nonneg.2 (T'.hr.trans T'.r1).le)
    linarith [T'.h0]
  rcases lt_or_ge 0 (P - L.b21 * A) with q | q
  · obtain ⟨ε, ⟨⟨k1, k2⟩, k3⟩, ε0⟩ := ((((eventually_pos (-1) α0).and (eventually_pos (-1) η0)).and (eventually_pos (T - L.b21 * P) q)).and
      self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    obtain ⟨d, v2⟩ := le1 ε ε0.le (by linarith)
    exact no_pentagon S hB F H ε0 d (by linarith) (sweep_height_pos S F H ε0.le v2) (by linarith)
  · obtain ⟨r, hr⟩ : ∃ r, r = (L.b21 * A - P) / ((P + α * T - L.b21 * (A + α * P)) + (L.b21 * A - P)) := ⟨_, rfl⟩
    have D0 : 0 < (P + α * T - L.b21 * (A + α * P)) + (L.b21 * A - P) := by linarith
    have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) D0.le
    have r1 : r < 1 := by rw [hr, div_lt_one D0]; linarith
    have e : r * ((P + α * T - L.b21 * (A + α * P)) + (L.b21 * A - P)) = L.b21 * A - P := by rw [hr, div_mul_cancel₀ _ D0.ne']
    have z : P + r * α * T - L.b21 * (A + r * α * P) = 0 := by linear_combination e
    have rα : r * α < α := mul_lt_of_lt_one_left α0 r1
    have rα0 : 0 ≤ r * α := mul_nonneg r0 α0.le
    have X := sweep_height_pos S F H rα0 (le1 _ rα0 rα).2
    have gap : 0 < L.b31 * (A + r * α * P) - (P + r * α * T) := by
      have := mul_pos (sub_pos.2 bb) X
      linarith
    obtain ⟨ε, ⟨k1, k2⟩, ε0⟩ := (((eventually_pos (-1) one_pos).and (eventually_pos ((α - r * α) * (L.b31 * P - T)) gap)).and self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    have ev := mul_pos ε0 (sub_pos.2 rα)
    have ev' := mul_pos (show 0 < 1 - ε by linarith) (sub_pos.2 rα)
    have v0 : 0 < r * α + ε * (α - r * α) := by linarith
    have vα : r * α + ε * (α - r * α) < α := by linarith
    obtain ⟨d, v2⟩ := le1 _ v0.le vα
    refine no_level S R hA F H v0 d (vα.trans_le αc) (sweep_height_pos S F H v0.le v2) ?_ (by linarith)
    have := mul_pos ε0 f1
    have z' : (1 - ε) * (P + r * α * T - L.b21 * (A + r * α * P)) = 0 := by rw [z, mul_zero]
    linarith

/-! ### The inequality for the solid -/

/-- The letters of a solid that is not locally Rupert, in the coordinates of the sweep. -/
theorem sweep_setup {d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ α g : ℝ} (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃) (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂)
    (c1 : 1 ≤ d₁) (c2 : 1 ≤ d₂) (c3 : 1 < d₃) (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < d₂) (hN : ¬ IsLocallyRupert (univ.image x))
    (step : ∀ (L : Letters), L = lettersOf x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ → Shape L → Rows30 L → RowA L → RowB L → ∀ Q A P T b β,
      Flat L Q A P T b β → FlatRows L A P T b β → P + α * T ≤ b₂₁ * (A + α * P))
    {s : ℝ} (es : b₂₁ * s = d₂) (eg : g = s / d₂) :
    let v := (x 1 - x 0) - s • (x 2 - x 0) - (1 - s) • (x 3 - x 0)
    let e := (x 2 - x 0) - (x 3 - x 0)
    let w := x 3 - x 0
    (-⟪v, e⟫ + α * -⟪w, e⟫) * (-⟪v, e⟫ - g * -⟪w, e⟫) ≤ ⟪e, e⟫ * (⟪v, v⟫ + (α - g) * ⟪v, w⟫ - g * α * ⟪w, w⟫) := by
  intro v e w
  obtain ⟨L, hL⟩ : ∃ L, L = lettersOf x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ := ⟨_, rfl⟩
  have M : Model x L := by
    subst hL; exact ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have key : (Shape L → Gram L → Rows30 L → False) → False := fun k => by
    refine hN (isLocallyRupert_of_shape k M ?_ ?_ ?_ ?_ ?_ ?_) <;> subst hL <;> assumption
  by_contra bad
  refine key fun S G R => ?_
  obtain ⟨Q, A, P, T, b, β, F, H⟩ := exists_flatRows S G R
  have k := step L hL S R (rowA M hN) (rowB M hN) Q A P T b β F H
  have b21 : 0 < b₂₁ := by have := S.pos.b21; rw [hL] at this; exact this
  have d20 : 0 < d₂ := zero_lt_one.trans_le c2
  have s0 : s ≠ 0 := fun h => by rw [h, mul_zero] at es; linarith
  have eg' : g = 1 / b₂₁ := by rw [eg, ← es]; field_simp
  obtain ⟨l, hl⟩ : ∃ l, l = x 1 - x 0 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = x 2 - x 0 := ⟨_, rfl⟩
  obtain ⟨k₃, hk⟩ : ∃ k₃, k₃ = x 3 - x 0 := ⟨_, rfl⟩
  have i11 : ⟪l, l⟫ = L.g11 := by rw [hl]; exact M.g11.symm
  have i22 : ⟪m, m⟫ = L.g22 := by rw [hm]; exact M.g22.symm
  have i33 : ⟪k₃, k₃⟫ = L.g33 := by rw [hk]; exact M.g33.symm
  have i12 : ⟪l, m⟫ = L.g12 := by rw [hl, hm]; exact M.g12.symm
  have i13 : ⟪l, k₃⟫ = L.g13 := by rw [hl, hk]; exact M.g13.symm
  have i23 : ⟪m, k₃⟫ = L.g23 := by rw [hm, hk]; exact M.g23.symm
  have i21 := (real_inner_comm l m).trans i12
  have i31 := (real_inner_comm l k₃).trans i13
  have i32 := (real_inner_comm m k₃).trans i23
  have ev : v = l - s • m - (1 - s) • k₃ := by rw [hl, hm, hk]
  have eE : e = m - k₃ := by rw [hm, hk]
  have ew : w = k₃ := hk.symm
  have ee : ⟪e, e⟫ = Q := by
    simp only [eE, inner_sub_left, inner_sub_right, i22, i23, i32, i33, F.g22, F.g23, F.g33]; ring
  have ve : ⟪v, e⟫ = Q * (b - s) := by
    simp only [ev, eE, inner_sub_left, inner_sub_right, real_inner_smul_left, i12, i13, i22, i23, i32, i33, F.g12, F.g13, F.g22, F.g23, F.g33]; ring
  have we : ⟪w, e⟫ = -(Q * β) := by
    simp only [ew, eE, inner_sub_right, i32, i33, F.g23, F.g33]; ring
  have vv : ⟪v, v⟫ = Q * (A + (b - s) ^ 2) := by
    simp only [ev, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, i11, i12, i13, i21, i22, i23, i31, i32, i33, F.g11,
      F.g12, F.g13, F.g22, F.g23, F.g33]; ring
  have vw' : ⟪v, w⟫ = Q * (P - (b - s) * β) := by
    simp only [ev, ew, inner_sub_left, real_inner_smul_left, i13, i23, i33, F.g13, F.g23, F.g33]; ring
  have ww : ⟪w, w⟫ = Q * (T + β ^ 2) := by simp only [ew, i33, F.g33]
  apply bad
  rw [ee, ve, we, vv, vw', ww, eg']
  have h : 0 ≤ Q ^ 2 * ((A + α * P) - (P + α * T) / b₂₁) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 ((div_le_iff₀' b21).2 k))
  refine sub_nonneg.1 (le_of_le_of_eq h ?_)
  field_simp
  ring

end Minimality.TricappedRows

namespace MinimalityExtra

open Minimality.TricappedRows

/-- The first of the two statements. -/
theorem tricappedLongerLevelSweepLocally : TricappedLongerLevelSweepLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ s h hS n1 n2 n3 c1 c2 c3 h12 h13 h23 es eh v e w α g bad
  by_contra hN
  refine absurd (sweep_setup (α := α) (g := g) hS n1 n2 n3 c1 c2 c3 h12 h13 h23 hN (fun L hL S _ _ hB Q A P T b β F H => ?_) es rfl) (not_le.2 bad)
  have P' := S.pos
  have T' := S.ratios
  have d10 : 0 < d₁ := zero_lt_one.trans_le c1
  have eb : L.b21 = b₂₁ := by rw [hL]; rfl
  have ed : L.d1 = d₁ := by rw [hL]; rfl
  have fs : L.s = s := by
    refine (div_eq_iff P'.b21.ne').2 ?_
    rw [hL, mul_comm]; exact es.symm
  have fh : L.η = h := by
    refine (div_eq_iff P'.b32.ne').2 ?_
    rw [hL, mul_comm]; exact eh.symm
  have α0 : 0 < α := by
    refine lt_min (one_div_pos.2 d10) ?_
    have h1 := mul_le_mul_of_nonneg_left (T'.sp.trans T'.p1).le (show 0 ≤ 1 - L.η from sub_nonneg.2 (T'.hr.trans T'.r1).le)
    rw [← fs, ← fh]; linarith [T'.h0]
  rw [← eb]
  refine longer_level S hB F H α0 ?_ ?_
  · rw [ed, ← le_div_iff₀' d10]; exact min_le_left _ _
  · rw [fs, fh]; exact min_le_right _ _

/-- The same past the wall. -/
theorem tricappedWithLongerSweepPastWallLocally : TricappedWithLongerSweepPastWallLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ r s hS n1 n2 n3 c1 c2 c3 h12 h13 h23 er es bb v e w α g bad
  by_contra hN
  refine absurd (sweep_setup (α := α) (g := g) hS n1 n2 n3 c1 c2 c3 h12 h13 h23 hN (fun L hL S R hA hB Q A P T b β F H => ?_) es rfl) (not_le.2 bad)
  have P' := S.pos
  have T' := S.ratios
  have d10 : 0 < d₁ := zero_lt_one.trans_le c1
  have eb : L.b21 = b₂₁ := by rw [hL]; rfl
  have eb' : L.b31 = b₃₁ := by rw [hL]; rfl
  have ed : L.d1 = d₁ := by rw [hL]; rfl
  have fs : L.s = s := by
    refine (div_eq_iff P'.b21.ne').2 ?_
    rw [hL, mul_comm]; exact es.symm
  have fr : L.r = r := by
    refine (div_eq_iff P'.d2.ne').2 ?_
    rw [hL, mul_comm]; exact er.symm
  have fc : L.c = 1 - s + s * r := by rw [Letters.c, fs, fr]
  have α0 : 0 < α := lt_min (one_div_pos.2 d10) (fc ▸ T'.c_bounds.1)
  rw [← eb]
  refine longer_level_past S R hA hB F H (by rw [eb, eb']; exact bb) α0 ?_ ?_
  · rw [ed, ← le_div_iff₀' d10]; exact min_le_left _ _
  · rw [fc]; exact min_le_right _ _

end MinimalityExtra

namespace Minimality.TricappedRows

/-! ### An example -/

/-- The linear map that makes the edges from the hub `(s, 1, 2)`, `(1, 0, 2)`, `(0, 0, 2)` with `s = 553 / 625`. -/
noncomputable def longerSweepMap : ℝ³ ≃ₗ[ℝ] ℝ³ where
  toFun y := !₂[553 / 625 * y 0 + y 1, y 0, 2 * y 0 + 2 * y 1 + 2 * y 2]
  invFun z := !₂[z 1, z 0 - 553 / 625 * z 1, z 2 / 2 - z 1 - (z 0 - 553 / 625 * z 1)]
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring_nf
  map_smul' a b := by ext i; fin_cases i <;> simp <;> ring_nf
  left_inv y := by ext i; fin_cases i <;> simp; ring_nf
  right_inv y := by ext i; fin_cases i <;> simp; ring_nf

/-- The hypotheses of both theorems can be satisfied together. -/
example : IsLocallyRupert (univ.image fun i => longerSweepMap (exE i)) ∧ IsLocallyRupert (univ.image fun i => longerSweepMap (exE i)) := by
  obtain ⟨n1, n2, n3⟩ := exE_numbers
  have S := image_solid exE_solid longerSweepMap
  have m1 := image_numbers n1 longerSweepMap
  have m2 := image_numbers n2 longerSweepMap
  have m3 := image_numbers n3 longerSweepMap
  constructor
  · refine MinimalityExtra.tricappedLongerLevelSweepLocally _ _ _ _ _ _ _ _ _ _ (553 / 625) (2101 / 2500) S m1 m2 m3 (by
      norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    have m : min (1 / 1 : ℝ) (1 - (1 - 2101 / 2500) * (553 / 625)) = 1 - (1 - 2101 / 2500) * (553 / 625) := by rw [min_eq_right]; norm_num
    simp only [m]
    simp [longerSweepMap, exE, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  · refine MinimalityExtra.tricappedWithLongerSweepPastWallLocally _ _ _ _ _ _ _ _ _ _ (19993 / 20000) (553 / 625) S m1 m2 m3 (by norm_num) (by
      norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    have m : min (1 / 1 : ℝ) (1 - 553 / 625 + 553 / 625 * (19993 / 20000)) = 1 - 553 / 625 + 553 / 625 * (19993 / 20000) := by rw [min_eq_right]; norm_num
    simp only [m]
    simp [longerSweepMap, exE, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num

end Minimality.TricappedRows
