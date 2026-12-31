module

public import MinimalityExtra.PentagonalBipyramid.TwoHiddenFacesAndAVisibleOne
public import MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces
public import MinimalityExtra.BipyramidWithAPlaneQuadrilateralOutline

@[expose] public section

/-!
# Only the face `046` hidden: the facts, and the mirrored numbering

In the view from `3` to `2` the face `046` is hidden and `045` is not (`Y4 < 0 ≤ X4`), and the face `125` is visible in the view from `3` to `6`
(`K > 0`). Here `X4 = 1 - b + m F` with `F k = 1 - J - c`, and `Y4 = I - b + m` with `I J = 1 - c - k`. This file has the facts that hold for every
such solid without a passage near the trivial position, and the numbering `3 2 1 0 4` with the apexes exchanged.
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

namespace LoneHiddenFace

/-- An outer normal of a face, after a new numbering of the vertices. -/
theorem normal_comp {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) {s t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x s n)
    (e : t.image σ = s) : IsOuterNormal (fun j => x (σ j)) t n := by
  subst e
  intro p hp q
  have H := h (σ p) (mem_image_of_mem σ hp) (σ q)
  refine ⟨fun hq => H.1 (mem_image_of_mem σ hq), fun hq => H.2 fun c => ?_⟩
  obtain ⟨l, hl, el⟩ := mem_image.1 c
  exact hq (hσ el ▸ hl)

/-! ## Facts -/

/-- The face `015` seen from the vertex `2` says that `1 < a`. -/
private theorem one_lt_a (R : N.Ring x U V) (L : N.Label) : 1 < N.a := by
  have F := face015_of R L
  have h := face_lt R.a0 2 5
  have h2 : ⟪U 0, x 2 - x 3⟫ < ⟪U 0, x 5 - x 3⟫ := by
    simp only [inner_sub_right] at h ⊢
    linarith
  have e : N.a * ⟪U 0, x 2 - x 3⟫ = ⟪U 0, x 5 - x 3⟫ - N.b * ⟪U 0, x 4 - x 3⟫ + N.m * ⟪U 0, x 6 - x 3⟫ := by
    have := congrArg (fun v => ⟪U 0, v⟫) R.hm
    simp only [inner_sub_right (𝕜 := ℝ) (U 0) (N.a • (x 2 - x 3) + N.b • (x 4 - x 3)), inner_add_right, real_inner_smul_right] at this
    linarith
  have P : 0 < ⟪U 0, x 5 - x 3⟫ := by
    refine pos_of_mul_pos_right (a := 1 - N.J) ?_ (sub_pos.2 L.J1).le
    rw [F.p]; exact mul_pos (add_pos (mul_pos L.c0 L.s10) L.k0) F.g
  have q : ⟪U 0, x 5 - x 3⟫ < N.a * ⟪U 0, x 5 - x 3⟫ := by
    have h1 := mul_lt_mul_of_pos_left h2 L.a0
    have h3 : 0 < (N.m - N.b * N.s1) * ⟪U 0, x 6 - x 3⟫ := mul_pos (sub_pos.2 L.mb) F.g
    rw [F.e] at e
    linarith
  exact lt_of_mul_lt_mul_right (by rwa [one_mul]) P.le

/-- What holds in the region `K > 0`, `X4 ≥ 0`, `Y4 < 0` without a passage near the trivial position. -/
structure Facts (N : Nums) : Prop where
  a1 : 1 < N.a
  mb : N.m ≤ N.b
  b1 : N.b ≤ 1
  Jc : 1 ≤ N.J + N.c
  ck : 1 ≤ N.c + N.k
  fk : N.k < N.f
  s01 : N.s0 < 1

theorem facts (R : N.Ring x U V) (L : N.Label) (h : ¬ Loc x) (K : 0 < N.K)
    (X : 0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c)) : Facts N := by
  have a1 := one_lt_a R L
  have mb := (noOne R L h).1
  have Jc : 1 ≤ N.J + N.c := not_lt.1 fun q => h (J_narrow R L (by linarith) K q)
  have s01 := s0_lt_one_of_faces R L
  have ck := (noThree R L h).bothApexEdges K s01
  have b1 : N.b ≤ 1 := by
    have : 0 ≤ (1 - N.b) * N.k := by linarith [mul_nonneg L.m0.le (show 0 ≤ N.J + N.c - 1 by linarith)]
    linarith [nonneg_of_mul_nonneg_left this L.k0]
  have fk : N.k < N.f := by
    have h1 : (1 - N.i) * N.k < (1 - N.J) * N.f := by
      have D : 0 < N.c * (1 - N.i) + N.d * (1 - N.J) := add_pos (mul_pos L.c0 (by linarith [L.iJ, L.J1])) (mul_pos L.d0 (sub_pos.2 L.J1))
      linarith [mul_pos L.s10 D, L.es]
    have h2 : (1 - N.J) * N.k < (1 - N.i) * N.k := mul_lt_mul_of_pos_right (by linarith [L.iJ]) L.k0
    exact lt_of_mul_lt_mul_left (h2.trans h1) (sub_pos.2 L.J1).le
  exact ⟨a1, mb, b1, Jc, ck, fk, s01⟩

/-- With `b J + c > 1`: `b < 1` and `k > J m`. -/
theorem k_gt (L : N.Label) (F : Facts N) (X : 0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c)) (g : 1 < N.b * N.J + N.c) :
    N.b < 1 ∧ N.J * N.m < N.k := by
  have b1 : N.b < 1 := by
    rcases F.b1.lt_or_eq with h | h
    · exact h
    rw [h] at X g
    have : 0 < N.m * (N.J + N.c - 1) := mul_pos L.m0 (by linarith)
    linarith
  refine ⟨b1, ?_⟩
  have h1 : N.m * (N.J * (1 - N.b)) < N.m * (N.J + N.c - 1) := mul_lt_mul_of_pos_left (by linarith) L.m0
  have h2 : (1 - N.b) * (N.J * N.m) < (1 - N.b) * N.k := by linarith
  exact lt_of_mul_lt_mul_left h2 (sub_pos.2 b1).le

/-- `e > 0` for `b < 1`. -/
theorem e_pos (R : N.Ring x U V) (L : N.Label) (h : ¬ Loc x) (F : Facts N) (b1 : N.b < 1) : 1 + N.d < N.i + N.f := by
  have H := (noTwo R L h).edge45 b1
  have di : N.d < N.i := L.di.trans (by simpa using mul_lt_mul_of_pos_left b1 L.i0)
  have h1 := mul_le_mul_of_nonneg_left H L.i0.le
  have h2 := mul_pos (sub_pos.2 di) (sub_pos.2 F.s01)
  linarith [L.e2]

/-- `u ≥ 0`: otherwise `v < 0` as well, against `J_ringEdge`. -/
theorem u_nonneg (R : N.Ring x U V) (L : N.Label) (h : ¬ Loc x) (F : Facts N) (e : 1 + N.d < N.i + N.f) (km : N.J * N.m < N.k) :
    N.f * (N.a - 1) ≤ (1 - N.i) * N.m := by
  by_contra! u
  have v := (noOne R L h).2.1 e.le u
  have fj : 0 < N.f - (1 - N.i) := by linarith [L.d0]
  have im : N.i * N.m < N.f := (mul_lt_mul_of_pos_right L.iJ L.m0).trans (km.trans F.fk)
  have h1 : N.f - (1 - N.i) + N.i * (N.a - 1) ≤ N.i * N.m := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 L.f0.le
  have h3 := mul_le_mul_of_nonneg_left u.le L.i0.le
  have h4 : (N.f - (1 - N.i)) * N.f ≤ (N.f - (1 - N.i)) * (N.i * N.m) := by linarith
  exact absurd (le_of_mul_le_mul_left h4 fj) (not_le.2 im)

/-! ## The numbering `3 2 1 0 4` with the apexes exchanged -/

/-- The numbers of the mirrored numbering: `S = J+c+k-1`, `W = a+b-m-1`, `D = (J+c-1) f + k (1-i+d)`, `e = i+f-1-d`. -/
structure Mirror (N : Nums) (y : Fin 7 → ℝ³) (a b m i d f J c k : ℝ) : Prop where
  hm : y 5 - y 3 = a • (y 2 - y 3) + b • (y 4 - y 3) - m • (y 6 - y 3)
  hA : y 0 - y 3 = J • (y 5 - y 3) + c • (y 4 - y 3) + k • (y 6 - y 3)
  hB : y 1 - y 3 = i • (y 5 - y 3) - d • (y 4 - y 3) + f • (y 6 - y 3)
  a0 : 0 < a
  m0 : 0 < m
  J0 : 0 < J
  k0 : 0 < k
  i0 : 0 < i
  i1 : i < 1
  d0 : 0 < d
  c0 : 0 < c
  iJ : i ≤ J
  J1 : J < 1
  e : 1 - i + d < f
  s1p : (1 - i) * k < f * (1 - J)
  s0p : (1 - f) * J < i * (1 - k)
  v : 1 - f < i * (a - m)

theorem mirror (R : N.Ring x U V) (L : N.Label) (F : Facts N) (X : 0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c))
    (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (g : 1 < N.b * N.J + N.c) (A3 : N.c * (N.a - 1 - N.m) < N.b * (N.J + N.k - 1))
    (u : N.f * (N.a - 1) ≤ (1 - N.i) * N.m) (e : 1 + N.d < N.i + N.f) :
    Mirror N (fun j => x (![3, 2, 1, 0, 4, 6, 5] j))
      ((N.J + N.c + N.k - 1) / ((N.J + N.c - 1) * N.f + N.k * (1 - N.i + N.d)))
      (((N.J + N.c + N.k - 1) * N.d + N.c * (N.i + N.f - 1 - N.d)) / ((N.J + N.c - 1) * N.f + N.k * (1 - N.i + N.d)))
      (((N.J + N.c + N.k - 1) * N.i - N.J * (N.i + N.f - 1 - N.d)) / ((N.J + N.c - 1) * N.f + N.k * (1 - N.i + N.d)))
      ((N.m * (N.J + N.c + N.k - 1) + N.k * (N.a + N.b - N.m - 1)) / (N.a * (N.J + N.c + N.k - 1)))
      ((N.b * (N.J + N.c + N.k - 1) - N.c * (N.a + N.b - N.m - 1)) / (N.a * (N.J + N.c + N.k - 1)))
      ((N.J + N.c + N.k - 1 + N.J * (N.a + N.b - N.m - 1)) / (N.a * (N.J + N.c + N.k - 1)))
      (N.k / (N.J + N.c + N.k - 1)) (N.c / (N.J + N.c + N.k - 1)) (N.J / (N.J + N.c + N.k - 1)) := by
  obtain ⟨a1, mb, b1, Jc, ck, fk, s01⟩ := F
  have J0 : 0 < N.J := L.i0.trans L.iJ
  set S := N.J + N.c + N.k - 1 with hS
  set D := (N.J + N.c - 1) * N.f + N.k * (1 - N.i + N.d) with hD
  set W := N.a + N.b - N.m - 1 with hW
  have S0 : 0 < S := by linarith
  have j0 : 0 < 1 - N.i := by linarith [L.iJ, L.J1]
  have D0 : 0 < D := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) L.f0.le) (mul_pos L.k0 (by linarith [L.d0]))
  have W0 : 0 < W := by linarith
  have aS : 0 < N.a * S := mul_pos L.a0 S0
  have A0 : N.a ≠ 0 := L.a0.ne'
  have S' : S ≠ 0 := S0.ne'
  have D' : D ≠ 0 := D0.ne'
  have C : x 2 - x 3 = (1 / N.a) • (x 5 - x 3) + (-(N.b / N.a)) • (x 4 - x 3) + (N.m / N.a) • (x 6 - x 3) := by
    have h : N.a • (x 2 - x 3) = (x 5 - x 3) - N.b • (x 4 - x 3) + N.m • (x 6 - x 3) := by rw [R.hm]; module
    have := congrArg (fun v => (1 / N.a) • v) h
    simp only [smul_smul, one_div, inv_mul_cancel₀ A0, one_smul] at this
    rw [this]
    module
  have s6 : ∀ j, x j - x 0 = (x j - x 3) - (x 0 - x 3) := fun j => (sub_sub_sub_cancel_right _ _ _).symm
  have s43 : x 4 - x 3 - (x 0 - x 3) = x 4 - x 0 := sub_sub_sub_cancel_right _ _ _
  have Si : 0 < S * N.i - N.J * (N.i + N.f - 1 - N.d) := by
    have e3 : S * N.i - N.J * (N.i + N.f - 1 - N.d) = (1 - N.s0) * (N.i * N.c + N.J * N.d) := by
      rw [hS]; linear_combination N.i * L.e1 - N.J * L.e2
    rw [e3]; exact mul_pos (sub_pos.2 s01) (add_pos (mul_pos L.i0 L.c0) (mul_pos J0 L.d0))
  have iS : N.m * S + N.k * W ≤ N.a * N.k := by rw [hS, hW]; linarith
  have kS : N.k < S ∨ N.k = S := by
    rcases (show N.k ≤ S by linarith).lt_or_eq with h | h
    exacts [.inl h, .inr h]
  have kS' : N.k < S := by
    rcases kS with h | h
    · exact h
    have h1 : N.J + N.c - 1 = 0 := by linarith
    have h2 : 0 < N.J * (1 - N.b) := by
      have : N.b < 1 := by
        rcases b1.lt_or_eq with q | q
        · exact q
        rw [q] at g; linarith
      exact mul_pos J0 (by linarith)
    linarith
  have iJ' : (N.m * S + N.k * W) / (N.a * S) ≤ N.k / S := by
    rw [div_le_div_iff₀ aS S0]; linarith [mul_le_mul_of_nonneg_right iS S0.le]
  have J1' : N.k / S < 1 := (div_lt_one S0).2 kS'
  have nk : 0 < S + N.J * (N.b - N.m - 1) := by
    have : S + N.J * (N.b - N.m - 1) = -(1 - N.c - N.k + N.J * (N.m - N.b)) := by rw [hS]; ring
    linarith
  have fk' : N.J / S < (S + N.J * W) / (N.a * S) := by
    rw [div_lt_div_iff₀ S0 aS]
    have e4 : (S + N.J * W) * S - N.J * (N.a * S) = (S + N.J * (N.b - N.m - 1)) * S := by rw [hW]; ring
    linarith [mul_pos nk S0]
  have km' : N.k / S * ((S * N.i - N.J * (N.i + N.f - 1 - N.d)) / D) < N.J / S := by
    rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos S0 D0) S0]
    have e5 : N.J * (S * D) - N.k * (S * N.i - N.J * (N.i + N.f - 1 - N.d)) * S = S * S * (N.J * N.f - N.k * N.i) := by rw [hS, hD]; ring
    have h1 : N.k * N.i < N.J * N.f := by
      have := mul_lt_mul fk L.iJ.le L.i0 L.f0.le
      linarith
    linarith [mul_pos (mul_pos S0 S0) (sub_pos.2 h1)]
  refine ⟨?_, ?_, ?_, div_pos S0 D0, div_pos Si D0, div_pos L.k0 S0, div_pos J0 S0, div_pos ?_ aS, ?_, div_pos ?_ aS, div_pos L.c0 S0, iJ', J1', ?_, ?_, ?_, ?_⟩
  · change x 6 - x 0 = _ • (x 1 - x 0) + _ • (x 4 - x 0) - _ • (x 5 - x 0)
    rw [s6 6, s6 1, s6 4, s6 5, R.hA, R.hB]
    match_scalars <;> (field_simp; rw [hS, hD]; ring)
  · change x 3 - x 0 = _ • (x 6 - x 0) + _ • (x 4 - x 0) + _ • (x 5 - x 0)
    rw [show x 3 - x 0 = -(x 0 - x 3) from (neg_sub _ _).symm, s6 6, s6 4, s6 5, R.hA]
    match_scalars <;> (field_simp; rw [hS]; ring)
  · change x 2 - x 0 = _ • (x 6 - x 0) - _ • (x 4 - x 0) + _ • (x 5 - x 0)
    rw [s6 2, s6 6, s6 4, s6 5, R.hA, C]
    match_scalars <;> (field_simp; rw [hS, hW]; ring)
  · exact add_pos (mul_pos L.m0 S0) (mul_pos L.k0 W0)
  · exact iJ'.trans_lt J1'
  · have : N.b * S - N.c * W = -(N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1)) := by rw [hS, hW]; ring
    linarith
  · have e6 : (S + N.J * W) / (N.a * S) - (1 - (N.m * S + N.k * W) / (N.a * S) + (N.b * S - N.c * W) / (N.a * S)) = W / (N.a * S) := by
      field_simp; rw [hS, hW]; ring
    linarith [div_pos W0 aS]
  · have e7 : (S + N.J * W) / (N.a * S) * (1 - N.k / S) - (1 - (N.m * S + N.k * W) / (N.a * S)) * (N.J / S) = (N.b * N.J + N.c - 1) / (N.a * S) := by
      field_simp; rw [hS, hW]; ring
    linarith [div_pos (show 0 < N.b * N.J + N.c - 1 by linarith) aS]
  · have e8 : (N.m * S + N.k * W) / (N.a * S) * (1 - N.J / S) - (1 - (S + N.J * W) / (N.a * S)) * (N.k / S) =
        (N.k * (N.b - N.m) + N.m * (N.c + N.k - 1)) / (N.a * S) := by
      field_simp; rw [hS, hW]; ring
    have h1 : 0 < N.k * (N.b - N.m) + N.m * (N.c + N.k - 1) := by
      rcases mb.lt_or_eq with q | q
      · exact add_pos_of_pos_of_nonneg (mul_pos L.k0 (sub_pos.2 q)) (mul_nonneg L.m0.le (by linarith))
      · rw [q] at Y ⊢
        exact add_pos_of_nonneg_of_pos (by simp) (mul_pos L.b0 (by linarith))
    linarith [div_pos h1 aS]
  · have e9 : (N.m * S + N.k * W) / (N.a * S) * (S / D - (S * N.i - N.J * (N.i + N.f - 1 - N.d)) / D) - (1 - (S + N.J * W) / (N.a * S)) =
        ((N.c - 1) * ((1 - N.i) * N.m - N.f * (N.a - 1)) + N.J * (N.b * N.f - N.d * N.m) + N.k * N.K) / (N.a * D) := by
      unfold Nums.K; field_simp; rw [hS, hD, hW]; ring
    have h1 : 0 < (N.c - 1) * ((1 - N.i) * N.m - N.f * (N.a - 1)) + N.J * (N.b * N.f - N.d * N.m) + N.k * N.K := by
      have fd : 0 < N.f - N.d := by linarith [L.iJ, L.J1]
      have KU : 0 ≤ N.K - ((1 - N.i) * N.m - N.f * (N.a - 1)) := by
        have e10 : N.K - ((1 - N.i) * N.m - N.f * (N.a - 1)) = (1 - N.i) * (N.b - N.m) + (N.a - 1) * (N.f - N.d) := by unfold Nums.K; ring
        rw [e10]
        exact add_nonneg (mul_nonneg j0.le (by linarith)) (mul_nonneg (by linarith) fd.le)
      have h2 := mul_nonneg L.k0.le KU
      have h3 := mul_le_mul_of_nonneg_right (show 1 - N.c ≤ N.k by linarith) (show 0 ≤ (1 - N.i) * N.m - N.f * (N.a - 1) by linarith)
      have h4 := mul_pos J0 (sub_pos.2 L.L0)
      linarith
    linarith [div_pos h1 (mul_pos L.a0 D0)]

/-! ## The closers -/

/-- `LA > 0`: the quadrilateral at a ring edge, in the mirrored numbering. -/
theorem side (R : N.Ring x U V) {a b m i d f J c k : ℝ} (M : Mirror N (fun j => x (![3, 2, 1, 0, 4, 6, 5] j)) a b m i d f J c k)
    (u : (1 - i) * m < f * (a - 1)) (S0 : 0 < N.J + N.c + N.k - 1) : Loc x := by
  have hσ : Function.Injective (![3, 2, 1, 0, 4, 6, 5] : Fin 7 → Fin 7) := by decide
  refine Loc.of_comp hσ (bipyramidWithAQuadrilateralAtARingEdgeIsLocallyRupert _ a b m i d f J c k M.hm M.hA M.hB ?_
    M.a0 M.m0 M.J0 M.k0 M.i0 M.i1 M.d0 M.e.le M.s1p M.s0p u M.v)
  change det3 (x 6 - x 0) (x 4 - x 0) (x 5 - x 0) ≠ 0
  have s6 : ∀ j, x j - x 0 = (x j - x 3) - (x 0 - x 3) := fun j => (sub_sub_sub_cancel_right _ _ _).symm
  have key : ∀ p e g : ℝ³, det3 (g - (N.J • p + N.c • e + N.k • g)) (e - (N.J • p + N.c • e + N.k • g)) (p - (N.J • p + N.c • e + N.k • g)) =
      (N.J + N.c + N.k - 1) * det3 p e g := fun p e g => by
    simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [s6 6, s6 4, s6 5, R.hA, key]
  exact mul_ne_zero S0.ne' (TwoSeenApexFaces.det_ne R)

/-- `V > 0` and `LA ≤ 0`: a label here and in the mirrored numbering. -/
theorem labels (R : N.Ring x U V) (L : N.Label) {a b m i d f J c k s1 : ℝ} (M : Mirror N (fun j => x (![3, 2, 1, 0, 4, 6, 5] j)) a b m i d f J c k)
    (u : N.f * (N.a - 1) ≤ (1 - N.i) * N.m) (v : 1 - N.f ≤ N.i * (N.a - N.m)) (e : 1 + N.d < N.i + N.f) (iJ : i < J)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s0 : 0 < s1) (mb : b * s1 < m) (u' : (a - 1) * f ≤ (1 - i) * m) : Loc x :=
  bipyramidWithTwoMirrorLabelsIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 a b m i d f J c k s1
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4
    ⟨R.hm, R.hA, R.hB, L.c0, L.d0, L.iJ, L.J1, L.es, L.s10, L.mb, by linarith, by linarith, by linarith⟩
    ⟨M.hm, M.hA, M.hB, M.c0, M.d0, iJ, M.J1, es, s0, mb, u', by linarith [M.v], by linarith [M.e]⟩

end LoneHiddenFace

end MinimalityExtra.PentagonalBipyramid
