module

public import MinimalityExtra.TricappedInwardMotion

@[expose] public section

/-!
# Hexagonal outlines with two contacts on one side, and two more

The outline is `l M w L m W`; the path `r` lists it as `m L w M l W`, and a side is taken from its end to its beginning. Heights are
measured in the view `u` from `m`. The solid turns so that both ends `L`, `m` of the side `Lm` move along it.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace MinimalityExtra

theorem hexagonalOutlinesWithTwoContactsOnOneSideAreLocallyRupert :
    HexagonalOutlinesWithTwoContactsOnOneSideAreLocallyRupert := by
  intro n x r u l M w L m W α β s hr hO hx row t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  have p : ∀ i, x (r i) = ![m, L, w, M, l, W] i := fun i => congrFun hx i
  have D : det3 (L - m) (W - m) u ≠ 0 := by
    have h := ThreeCapMotion.sides_independent (k := 5) (by norm_num) hr hO 0 5 (by decide) (by decide)
    rw [p, p, p] at h
    exact h
  obtain ⟨h, hg, -, hu⟩ := ThreeCapMotion.exists_screen D (-1) 0
  have nk : ∀ S : ℝ³, ⟪Minimality.cross u (L - m), S⟫ = det3 u (L - m) S := fun S => by
    simp only [det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have ku : ⟪Minimality.cross u (L - m), u⟫ = 0 := by rw [nk]; simp only [det3]; ring
  have kg : ⟪Minimality.cross u (L - m), L - m⟫ = 0 := by rw [nk]; simp only [det3]; ring
  let c : ℝ³ := s • (L - m) - β • Minimality.cross u (L - m)
  let f : ℝ → ℝ³ := fun ε => α • Minimality.cross u (L - m) + ε • h
  have cS : ∀ S : ℝ³, ⟪c, S⟫ = s * ⟪S, L - m⟫ - β * det3 u (L - m) S := fun S => by
    rw [show c = s • (L - m) - β • Minimality.cross u (L - m) from rfl, inner_sub_left, real_inner_smul_left, real_inner_smul_left, nk,
      real_inner_comm S (L - m)]
  have cu : ⟪c, u⟫ = s * ⟪u, L - m⟫ := by
    rw [show c = s • (L - m) - β • Minimality.cross u (L - m) from rfl, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ku,
      mul_zero, sub_zero, real_inner_comm u (L - m)]
  have fu : ∀ ε, ⟪f ε, u⟫ = 0 := fun ε => by
    simp only [f, inner_add_left, real_inner_smul_left, ku, hu, mul_zero, add_zero]
  have comp : ∀ ε (S v : ℝ³), ThreeCapMotion.comparison u c (f ε) m S v (s * ⟪u, L - m⟫) = row S v + ε * ⟪h, S⟫ := fun ε S v => by
    simp only [ThreeCapMotion.comparison, cS, f, inner_add_left, real_inner_smul_left, nk, row]; ring
  have keep : ∀ S v, 0 < row S v → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < row S v + ε * ⟪h, S⟫ := fun S v k => by
    have t : Tendsto (fun ε : ℝ => row S v + ε * ⟪h, S⟫) (𝓝 0) (𝓝 (row S v + 0 * ⟪h, S⟫)) :=
      tendsto_const_nhds.add (tendsto_id.mul_const _)
    rw [zero_mul, add_zero] at t
    exact nhdsWithin_le_nhds (t.eventually (lt_mem_nhds k))
  obtain ⟨ε, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, ε0⟩⟩ :=
    (((((((((((keep _ _ t1).and (keep _ _ t2)).and (keep _ _ t3)).and (keep _ _ t4)).and (keep _ _ t5)).and (keep _ _ t6)).and
      (keep _ _ t7)).and (keep _ _ t8)).and (keep _ _ t9)).and (keep _ _ t10)).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have hg' : ⟪h, m - L⟫ = 1 := by
    rw [show m - L = -(L - m) by abel, inner_neg_right, hg, neg_neg]
  have contact : ∀ v, v = m ∨ v = L → row (m - L) v = 0 := by
    have e : det3 u (L - m) (m - L) = 0 := by simp only [det3, PiLp.sub_apply]; ring
    have i : ⟪m - L, L - m⟫ = -⟪L - m, L - m⟫ := by rw [← inner_neg_left, neg_sub]
    rintro v (rfl | rfl)
    · simp only [row, e, sub_self, inner_zero_right, zero_mul, mul_zero, add_zero]
    · simp only [row, e, i]; ring
  have mB : 0 < row (m - L) m + ε * ⟪h, m - L⟫ := by rw [contact m (Or.inl rfl), hg']; linarith
  have LB : 0 < row (m - L) L + ε * ⟪h, m - L⟫ := by rw [contact L (Or.inr rfl), hg']; linarith
  refine (ThreeCapMotion.inwardMotion_of_covectors (k := 5) (by norm_num) hr (p := m) (c := c) (f := f ε) (lam := s * ⟪u, L - m⟫) hO cu
    (fu ε) fun i v hv => ?_).isLocallyRupert
  rw [comp]
  fin_cases i <;> rcases hv with rfl | rfl <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, p,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exacts [mB, LB, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10]

theorem hexagonalOutlinesWithContactsAtOneSideAndTwoMoreCornersAreLocallyRupert :
    HexagonalOutlinesWithContactsAtOneSideAndTwoMoreCornersAreLocallyRupert := by
  intro n x r u l M w L m W s hr hO hx nS B D Q test t1 t2 t3 t4 t5 t6 t7 t8
  have D0 : D ≠ 0 := fun e => by simp only [test, e, zero_mul, lt_self_iff_false] at t1
  have n1 : nS (M - l) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul D0)
  have n2 : nS (L - w) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul D0)
  have δ0 : ⟪u, w - m⟫ - ⟪u, M - m⟫ ≠ 0 := right_ne_zero_of_mul D0
  let a₁ : ℝ → ℝ := fun ε => (ε - s * B M (M - l)) / nS (M - l)
  let a₂ : ℝ → ℝ := fun ε => (ε - s * B w (L - w)) / nS (L - w)
  let β : ℝ → ℝ := fun ε => (a₂ ε - a₁ ε) / (⟪u, w - m⟫ - ⟪u, M - m⟫)
  let α : ℝ → ℝ := fun ε => a₁ ε - β ε * ⟪u, M - m⟫
  let row : ℝ → ℝ³ → ℝ³ → ℝ := fun ε S v => nS S * (α ε + β ε * ⟪u, v - m⟫) + s * B v S
  have atM : ∀ ε, row ε (M - l) M = ε := fun ε => by
    have e : α ε + β ε * ⟪u, M - m⟫ = a₁ ε := by simp only [α]; ring
    simp only [row, e, a₁]; rw [mul_div_cancel₀ _ n1]; ring
  have atw : ∀ ε, row ε (L - w) w = ε := fun ε => by
    have e : α ε + β ε * ⟪u, w - m⟫ = a₂ ε := by
      have h : β ε * (⟪u, w - m⟫ - ⟪u, M - m⟫) = a₂ ε - a₁ ε := div_mul_cancel₀ _ δ0
      simp only [α]; linear_combination h
    simp only [row, e, a₂]; rw [mul_div_cancel₀ _ n2]; ring
  have keep : ∀ S v, 0 < test S v → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < row ε S v := fun S v k => by
    have e : row 0 S v = test S v / D ^ 2 := by
      have h : row 0 S v * D = s * (nS S * Q v + D * B v S) := by
        simp only [row, α, β, a₁, a₂, Q, D]
        field_simp
        ring
      rw [eq_div_iff (pow_ne_zero 2 D0)]
      simp only [test]; linear_combination D * h
    have h0 : 0 < row 0 S v := by rw [e]; exact div_pos k (pow_two_pos_of_ne_zero D0)
    have cont : Continuous fun ε => row ε S v := by simp only [row, α, β, a₁, a₂]; fun_prop
    exact nhdsWithin_le_nhds ((cont.tendsto 0).eventually (lt_mem_nhds h0))
  obtain ⟨ε, ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, ε0⟩⟩ :=
    (((((((((keep _ _ t1).and (keep _ _ t2)).and (keep _ _ t3)).and (keep _ _ t4)).and (keep _ _ t5)).and (keep _ _ t6)).and
      (keep _ _ t7)).and (keep _ _ t8)).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  exact hexagonalOutlinesWithTwoContactsOnOneSideAreLocallyRupert n x r u l M w L m W (α ε) (β ε) s hr hO hx k1 (by
    change 0 < row ε (L - w) w; rw [atw]; exact ε0) k2 k3 (by change 0 < row ε (M - l) M; rw [atM]; exact ε0) k4 k5 k6 k7 k8

end MinimalityExtra

/-! ### The tetrahedron with three caps -/

namespace Minimality.TricappedRows

open MinimalityExtra.ShearAndRotation Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews

variable {x : Fin 7 → ℝ³} {L : Letters}

/-- **The outline `2 5 3 6 1 4` in a whole cell of views** `a l + b m + c w`, where `l`, `m`, `w` are the edges from the hub `0` to the corners
`1`, `2`, `3`: The nine inequalities say which side of nine faces the view is on. (The base `123` does not meet this outline.) -/
theorem outline_cell (M : Model x L) {a b c : ℝ} (h1 : 0 < L.d1 * b + L.b12 * a) (h2 : 0 < L.d1 * c + L.b13 * a)
    (h3 : 0 < L.d2 * a + L.b21 * b) (h4 : 0 < L.d2 * c + L.b23 * b) (h5 : 0 < L.d3 * a + L.b31 * c) (h6 : 0 < L.d3 * b + L.b32 * c)
    (o1 : a < L.d1 * (a + b + c)) (o2 : b < L.d2 * (a + b + c)) (o3 : c < L.d3 * (a + b + c)) :
    HasOutline x (U x a b c) ![2, 5, 3, 6, 1, 4] := by
  have hS := M.solid
  obtain ⟨d, β, e, f, g, F⟩ := exists_frame hS
  have q1 := numbers F.T M.k1
  have q2 := numbers F.T.rot.swap M.k2
  have q3 := numbers F.T.rot M.k3
  obtain ⟨a1, a2, a3⟩ := q1
  obtain ⟨a4, a5, a6⟩ := q2
  obtain ⟨a7, a8, a9⟩ := q3
  rw [a1, a2] at h1
  rw [a1, a3] at h2
  rw [a4, a5] at h3
  rw [a4, a6] at h4
  rw [a7, a8] at h5
  rw [a7, a9] at h6
  rw [a1] at o1
  rw [a4] at o2
  rw [a7] at o3
  have ip : ∀ m : ℝ³, ⟪m, U x a b c⟫ = a * ⟪m, x 1 - x 0⟫ + b * ⟪m, x 2 - x 0⟫ + c * ⟪m, x 3 - x 0⟫ := fun m => by
    rw [U, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  have ue : ⟪e, U x a b c⟫ = a := by rw [ip, F.e1, F.e2, F.e3]; ring
  have uf : ⟪f, U x a b c⟫ = b := by rw [ip, F.f1, F.f2, F.f3]; ring
  have ug : ⟪g, U x a b c⟫ = c := by rw [ip, F.g1, F.g2, F.g3]; ring
  obtain ⟨-, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  obtain ⟨m2, n2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, n3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m4, n4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m5, n5⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨m6, n6⟩ := hS {0, 2, 4} (by decide)
  obtain ⟨m7, n7⟩ := hS {0, 1, 4} (by decide)
  obtain ⟨m8, n8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, n9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨m10, n10⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨K2, K20, k2⟩ := s2 _ n2
  obtain ⟨K3, K30, k3⟩ := s3 _ n3
  obtain ⟨K4, K40, k4⟩ := s4 _ n4
  obtain ⟨K5, K50, k5⟩ := s5 _ n5
  obtain ⟨K6, K60, k6⟩ := s6 _ n6
  obtain ⟨K7, K70, k7⟩ := s7 _ n7
  obtain ⟨K8, K80, k8⟩ := s8 _ n8
  obtain ⟨K9, K90, k9⟩ := s9 _ n9
  obtain ⟨K10', K100, k10⟩ := s10 _ n10
  have p2 : ⟪m2, U x a b c⟫ < 0 := by rw [k2, ue, uf]; linarith [mul_pos K20 h1]
  have p3 : ⟪m3, U x a b c⟫ < 0 := by rw [k3, ue, ug]; linarith [mul_pos K30 h2]
  have p4 : ⟪m4, U x a b c⟫ < 0 := by rw [k4, ue, uf]; linarith [mul_pos K40 h3]
  have p5 : ⟪m5, U x a b c⟫ < 0 := by rw [k5, uf, ug]; linarith [mul_pos K50 h4]
  have p6 : ⟪m6, U x a b c⟫ < 0 := by rw [k6, ue, ug]; linarith [mul_pos K60 h5]
  have p7 : ⟪m7, U x a b c⟫ < 0 := by rw [k7, uf, ug]; linarith [mul_pos K70 h6]
  have p8 : 0 < ⟪m8, U x a b c⟫ := by rw [k8, ue, uf, ug]; linarith [mul_pos K80 (sub_pos.2 o1)]
  have p9 : 0 < ⟪m9, U x a b c⟫ := by rw [k9, E2, ue, uf, ug]; linarith [mul_pos K90 (sub_pos.2 o2)]
  have p10 : 0 < ⟪m10, U x a b c⟫ := by rw [k10, ue, uf, ug]; linarith [mul_pos K100 (sub_pos.2 o3)]
  refine ⟨fun h => by rw [h, inner_zero_right] at p8; exact lt_irrefl _ p8, fun l => ?_⟩
  fin_cases l
  exacts [side n8 n3 p8 p3 2 5, side n8 n2 p8 p2 5 3, side n9 n4 p9 p4 3 6, side n9 n5 p9 p5 6 1, side n10 n7 p10 p7 1 4, side n10 n6 p10 p6 4 2]

/-- **Contacts at both ends of the side `52` and at two more corners, in the whole cell.** The vertices are `l = x 1`, `M = x 6`, `w = x 3`,
`L = x 5`, `m = x 2`, `W = x 4`; the tests are those of `HexagonalOutlinesWithContactsAtOneSideAndTwoMoreCornersAreLocallyRupert`. -/
theorem isLocallyRupert_of_contacts_cell (M : Model x L) {a b c s : ℝ} (h1 : 0 < L.d1 * b + L.b12 * a) (h2 : 0 < L.d1 * c + L.b13 * a)
    (h3 : 0 < L.d2 * a + L.b21 * b) (h4 : 0 < L.d2 * c + L.b23 * b) (h5 : 0 < L.d3 * a + L.b31 * c) (h6 : 0 < L.d3 * b + L.b32 * c)
    (o1 : a < L.d1 * (a + b + c)) (o2 : b < L.d2 * (a + b + c)) (o3 : c < L.d3 * (a + b + c)) {u : ℝ³} (hu : u = U x a b c) :
    let nS : ℝ³ → ℝ := fun S => MinimalityExtra.det3 u (x 5 - x 2) S
    let B : ℝ³ → ℝ³ → ℝ := fun v S => ⟪u, x 5 - x 2⟫ * ⟪S, v - x 2⟫ - ⟪u, v - x 2⟫ * ⟪S, x 5 - x 2⟫
    let D : ℝ := nS (x 6 - x 1) * nS (x 5 - x 3) * (⟪u, x 3 - x 2⟫ - ⟪u, x 6 - x 2⟫)
    let Q : ℝ³ → ℝ := fun v => -(B (x 6) (x 6 - x 1) * nS (x 5 - x 3) * (⟪u, x 3 - x 2⟫ - ⟪u, v - x 2⟫) +
      B (x 3) (x 5 - x 3) * nS (x 6 - x 1) * (⟪u, v - x 2⟫ - ⟪u, x 6 - x 2⟫))
    let test : ℝ³ → ℝ³ → ℝ := fun S v => D * (s * (nS S * Q v + D * B v S))
    0 < test (x 5 - x 3) (x 5) → 0 < test (x 3 - x 6) (x 3) → 0 < test (x 3 - x 6) (x 6) → 0 < test (x 6 - x 1) (x 1) →
    0 < test (x 1 - x 4) (x 1) → 0 < test (x 1 - x 4) (x 4) → 0 < test (x 4 - x 2) (x 4) → 0 < test (x 4 - x 2) (x 2) →
    IsLocallyRupert (univ.image x) := by
  intro nS B D Q test t1 t2 t3 t4 t5 t6 t7 t8
  have O := outline_cell M h1 h2 h3 h4 h5 h6 o1 o2 o3
  rw [← hu] at O
  exact MinimalityExtra.hexagonalOutlinesWithContactsAtOneSideAndTwoMoreCornersAreLocallyRupert 7 x ![2, 5, 3, 6, 1, 4] u (x 1) (x 6) (x 3)
    (x 5) (x 2) (x 4) s (by decide) O (by ext i : 1; fin_cases i <;> rfl) t1 t2 t3 t4 t5 t6 t7 t8

/-! ### Example: the hypotheses can be satisfied -/

section examples
open Minimality.LevelCornerViews (exSolid)

example : IsLocallyRupert (univ.image (exSolid !₂[0, 1, 0] !₂[-1, 0, -3] !₂[-1, 0, 0])) := by
  have M := exSolid_model (l := !₂[0, 1, 0]) (m := !₂[-1, 0, -3]) (w := !₂[-1, 0, 0]) (E := !₂[0, 1, 0]) (F := !₂[0, 0, -1 / 3])
      (G := !₂[-1, 0, 1 / 3])
    (g₁₁ := 1) (g₂₂ := 10) (g₃₃ := 1) (g₁₂ := 0) (g₁₃ := 0) (g₂₃ := 1)
    (by simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)
        (by simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)
  refine isLocallyRupert_of_contacts_cell M (a := 1) (b := 3 / 10) (c := 0) (s := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [U, exSolid, MinimalityExtra.det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)

end examples

end Minimality.TricappedRows
