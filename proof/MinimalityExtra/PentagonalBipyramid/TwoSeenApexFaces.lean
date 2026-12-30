module

public import MinimalityExtra.PentagonalBipyramid.NarrowVertexNumbers
public import MinimalityExtra.PentagonalBipyramid.Theorem
public import MinimalityExtra.ViewAlongAnEdgeToTheOtherApex
public import MinimalityExtra.TwoParallelFacesSeenAlongAWall
public import MinimalityExtra.PentagonalBipyramid.ViewNextToTheApexVertex
public import MinimalityExtra.TwoViewsAtAVertex

/-!
# Pentagonal bipyramids whose faces `045` and `046` are not hidden in the view from `3` to `2`

`locallyRupert_below`: if `m < b` and `K > 0`, then the solid is locally Rupert. `locallyRupert_level`: the same if `m = b` and `c + k < 1`.
`locallyRupert_level_edge`: the same if `m = b` and `c + k = 1`, unless `K > 0`, `b = 1` and `J + c = 1`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces

open MinimalityExtra MinimalityExtra.PentagonalBipyramid
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.EdgeViewOfABipyramid (rename)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-- The values of `235`. -/
theorem vals235 (R : N.Ring x U V) : ⟪U 2, x 4 - x 3⟫ < 0 ∧ ⟪U 2, x 5 - x 3⟫ = 0 ∧ N.b * ⟪U 2, x 4 - x 3⟫ = N.m * ⟪U 2, x 6 - x 3⟫ := by
  have p0 : ⟪U 2, x 5 - x 3⟫ = 0 := by simpa using face_eq R.a2 5 3
  have e0 : ⟪U 2, x 4 - x 3⟫ < 0 := by simpa using face_lt R.a2 4 3
  have C0 : ⟪U 2, x 2 - x 3⟫ = 0 := by simpa using face_eq R.a2 2 3
  have e := (R.ev (U 2)).1
  rw [p0, C0] at e
  exact ⟨e0, p0, by linarith⟩

/-- The values of `345`. -/
theorem vals345 (R : N.Ring x U V) (L : N.Label) : ⟪U 3, x 5 - x 3⟫ = 0 ∧ ⟪U 3, x 4 - x 3⟫ = 0 ∧ ⟪U 3, x 6 - x 3⟫ < 0 := by
  have p0 : ⟪U 3, x 5 - x 3⟫ = 0 := by simpa using face_eq R.a3 5 3
  have e0 : ⟪U 3, x 4 - x 3⟫ = 0 := by simpa using face_eq R.a3 4 3
  have A0 : ⟪U 3, x 0 - x 3⟫ < 0 := by simpa using face_lt R.a3 0 3
  have e := (R.ev (U 3)).2.1
  rw [p0, e0, mul_zero, mul_zero, zero_add, zero_add] at e
  exact ⟨p0, e0, neg_of_mul_neg_right (e ▸ A0) L.k0.le⟩

/-- The values of `346`. -/
theorem vals346 (R : N.Ring x U V) (L : N.Label) : ⟪V 3, x 5 - x 3⟫ < 0 ∧ ⟪V 3, x 4 - x 3⟫ = 0 ∧ ⟪V 3, x 6 - x 3⟫ = 0 := by
  have g0 : ⟪V 3, x 6 - x 3⟫ = 0 := by simpa using face_eq R.b3 6 3
  have e0 : ⟪V 3, x 4 - x 3⟫ = 0 := by simpa using face_eq R.b3 4 3
  have A0 : ⟪V 3, x 0 - x 3⟫ < 0 := by simpa using face_lt R.b3 0 3
  have e := (R.ev (V 3)).2.1
  rw [g0, e0, mul_zero, mul_zero, add_zero, add_zero] at e
  exact ⟨neg_of_mul_neg_right (e ▸ A0) (L.i0.trans L.iJ).le, e0, g0⟩

/-- The determinant of the three edges at `3` does not vanish. -/
theorem det_ne (R : N.Ring x U V) : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := R.pos.2.2.2.2.2.2.2

/-- The value at the vertex `2`. -/
theorem valC (R : N.Ring x U V) (L : N.Label) (n : ℝ³) :
    ⟪n, x 2 - x 3⟫ = N.a⁻¹ * (⟪n, x 5 - x 3⟫ - N.b * ⟪n, x 4 - x 3⟫ + N.m * ⟪n, x 6 - x 3⟫) := by
  rw [eq_inv_mul_iff_mul_eq₀ L.a0.ne']
  linear_combination -(R.ev n).1

/-- The faces and the letters. -/
theorem faceLetters (R : N.Ring x U V) (L : N.Label) {r G n u v F I : ℝ} (hr : r * (1 - N.J) = N.c * N.s1 + N.k)
    (hG : G * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1)) (hu : u * N.b = N.m * G + 1 - N.a)
    (hn : n * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a)) (hv : v * N.b = n + N.m - N.a) (hF : F * N.k = 1 - N.J - N.c) (hI : I * N.J = 1 - N.c - N.k) :
    HasBipyramidFaceLetters x N.a N.b N.m N.i N.d N.f N.J N.c N.k r N.H N.s0 N.s1 G n u v F I :=
  ⟨fun j => by
      fin_cases j
      exacts [⟨⟨_, R.a0⟩, _, R.b0⟩, ⟨⟨_, R.a1⟩, _, R.b1⟩, ⟨⟨_, R.a2⟩, _, R.b2⟩, ⟨⟨_, R.a3⟩, _, R.b3⟩,
        ⟨⟨_, (show ({0, 4, 5} : Finset (Fin 7)) = {4, 0, 5} by decide) ▸ R.a4⟩, _, (show ({0, 4, 6} : Finset (Fin 7)) = {4, 0, 6} by decide) ▸ R.b4⟩],
    R.hm, R.hA, R.hB, L.c0, L.d0, L.iJ, L.J1, L.es, hr, L.e1, L.e2, hG, hu, hn, hv, hF, hI⟩

/-- The view `b s0 ≤ m`: a visible face at the vertex `5`. -/
theorem of_low (R : N.Ring x U V) (L : N.Label) (mb : N.m < N.b) (Jc : 1 ≤ N.J + N.c) (ck : N.c + N.k < 1) (z : N.b * N.s0 ≤ N.m) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  obtain ⟨r, hr⟩ : ∃ r, r * (1 - N.J) = N.c * N.s1 + N.k := ⟨_, div_mul_cancel₀ _ (sub_pos.2 L.J1).ne'⟩
  obtain ⟨G, hG⟩ : ∃ G, G * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 L.L0).ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u * N.b = N.m * G + 1 - N.a := ⟨_, div_mul_cancel₀ _ L.b0.ne'⟩
  obtain ⟨n, hn⟩ : ∃ n, n * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 L.di).ne'⟩
  obtain ⟨v, hv⟩ : ∃ v, v * N.b = n + N.m - N.a := ⟨_, div_mul_cancel₀ _ L.b0.ne'⟩
  obtain ⟨F, hF⟩ : ∃ F, F * N.k = 1 - N.J - N.c := ⟨_, div_mul_cancel₀ _ L.k0.ne'⟩
  obtain ⟨I, hI⟩ : ∃ I, I * N.J = 1 - N.c - N.k := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  have I0 : 0 < I := pos_of_mul_pos_left (by rw [hI]; linarith) J0.le
  have F0 : F ≤ 0 := nonpos_of_mul_nonpos_left (by rw [hF]; linarith) L.k0
  have mF : N.m * F < N.b := lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos L.m0.le F0) L.b0
  have s01 : N.s0 < 1 := s0_lt_one_of_faces R L
  exact bipyramidWithAVisibleFaceAtTheApexVertexIsLocallyRupert x N.a N.b N.m N.i N.d N.f N.J N.c N.k r N.H N.s0 N.s1 G n u v F I
    (faceLetters R L hr hG hu hn hv hF hI) I0 mb mF L.mb z (.inl (apexHeight_pos J0 L.c0 s01 L.e1 ck))

/-- Two views at the vertex `0`: `b s0 > m` and `H + m - b s0 > H (1 - b + m F)`. -/
theorem of_twoViews (R : N.Ring x U V) (L : N.Label) (K : 0 < N.b * (1 - N.i) - N.d * (N.a - 1)) (H0 : 0 < N.H) (z : N.m < N.b * N.s0) {F : ℝ}
    (hF : F * N.k = 1 - N.J - N.c) (X0 : 0 ≤ 1 - N.b + N.m * F) (I0 : 0 < 1 - N.c - N.k)
    (S : N.H * (1 - N.b + N.m * F) < N.H + N.m - N.b * N.s0) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have s01 : N.s0 < 1 := s0_lt_one_of_faces R L
  have S0 : 0 < N.H + N.m - N.b * N.s0 := lt_of_le_of_lt (mul_nonneg H0.le X0) S
  intro A
  let σ : Fin 7 → Fin 7 := ![3, 4, 0, 1, 2, 5, 6]
  have hσ : Function.Injective σ := by decide
  revert A
  refine Loc.of_comp hσ ?_
  obtain ⟨g015, e015, p015⟩ := vals015 R L
  obtain ⟨g016, e016, p016⟩ := vals016 R L
  obtain ⟨p125, C125, e125, f125⟩ := vals125 R
  obtain ⟨g126, C126, e126, f126⟩ := vals126 R
  obtain ⟨e235, p235, m235⟩ := vals235 R
  obtain ⟨p346, e346, g346⟩ := vals346 R L
  obtain ⟨p045, e045, g045⟩ := vals045 R
  obtain ⟨g046, e046, p046⟩ := vals046 R
  obtain ⟨R015, hR⟩ : ∃ r : ℝ, ⟪U 0, x 5 - x 3⟫ = r * ⟪U 0, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ g015.ne').symm⟩
  have R0 : 0 < R015 := pos_of_mul_pos_left (hR ▸ p015) g015.le
  have g125 : 0 < ⟪U 1, x 6 - x 3⟫ := by
    have h : 0 < (N.b * N.f - N.d * N.m) * ⟪U 1, x 6 - x 3⟫ := f125 ▸ mul_pos K p125
    exact pos_of_mul_pos_right h (sub_pos.2 L.L0).le
  have g235 : ⟪U 2, x 6 - x 3⟫ < 0 := by
    have h : N.m * ⟪U 2, x 6 - x 3⟫ < 0 := m235 ▸ mul_neg_of_pos_of_neg L.b0 e235
    exact neg_of_mul_neg_right h L.m0.le
  have t0 : 0 < (N.H + N.m - N.b * N.s0) / (N.a * N.H) := div_pos S0 (mul_pos L.a0 H0)
  refine bipyramidWithTwoViewsAtAVertexIsLocallyRupert (fun i => x (σ i)) ![U 3, U 4, U 0, U 1, U 2] ![V 3, V 4, V 0, V 1, V 2] N.s1
    ((N.H + N.m - N.b * N.s0) / (N.a * N.H))
    (rename R.a3 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a0 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a2 σ (by decide))
    (rename R.b3 σ (by decide)) (rename R.b4 σ (by decide)) (rename R.b0 σ (by decide)) (rename R.b1 σ (by decide)) (rename R.b2 σ (by decide))
    ?_ ?_ L.s10 ?_ ?_ ?_ ?_ ?_ ?_ t0 ?_ ?_ ?_ ?_ ?_ ?_
  · change 0 < det3 (x 5 - x 3) (x 6 - x 3) (x 4 - x 3) * det3 (x 5 - x 3) (x 6 - x 3) (x 0 - x 3)
    have h : det3 (x 5 - x 3) (x 6 - x 3) (x 0 - x 3) = N.c * det3 (x 5 - x 3) (x 6 - x 3) (x 4 - x 3) := by
      rw [R.hA]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have d0 : det3 (x 5 - x 3) (x 6 - x 3) (x 4 - x 3) ≠ 0 := by
      have h' : det3 (x 5 - x 3) (x 6 - x 3) (x 4 - x 3) = -det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
        simp only [det3]; ring
      rw [h']; exact neg_ne_zero.2 (det_ne R)
    rw [h, mul_left_comm]
    exact mul_pos L.c0 (mul_self_pos.2 d0)
  · change 0 < det3 (x 5 - x 3) (x 6 - x 3) (x 2 - x 3) * det3 (x 5 - x 3) (x 6 - x 3) (x 1 - x 3)
    have hC : x 2 - x 3 = N.a⁻¹ • (x 5 - x 3 - N.b • (x 4 - x 3) + N.m • (x 6 - x 3)) := by
      rw [eq_inv_smul_iff₀ L.a0.ne', R.hm]; module
    have h1 : det3 (x 5 - x 3) (x 6 - x 3) (x 2 - x 3) = -(N.b / N.a) * det3 (x 5 - x 3) (x 6 - x 3) (x 4 - x 3) := by
      rw [hC]; simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : det3 (x 5 - x 3) (x 6 - x 3) (x 1 - x 3) = -N.d * det3 (x 5 - x 3) (x 6 - x 3) (x 4 - x 3) := by
      rw [R.hB]; simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have d0 : det3 (x 5 - x 3) (x 6 - x 3) (x 4 - x 3) ≠ 0 := by
      have h' : det3 (x 5 - x 3) (x 6 - x 3) (x 4 - x 3) = -det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
        simp only [det3]; ring
      rw [h']; exact neg_ne_zero.2 (det_ne R)
    rw [h1, h2, mul_mul_mul_comm, neg_mul_neg]
    exact mul_pos (mul_pos (div_pos L.b0 L.a0) L.d0) (mul_self_pos.2 d0)
  · change ⟪U 0, N.s1 • (x 6 - x 3) - (x 4 - x 3)⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, e015, sub_self]
  · change ⟪V 0, N.s1 • (x 6 - x 3) - (x 4 - x 3)⟫ < 0
    rw [inner_sub_right, real_inner_smul_right, e016, ← sub_mul]
    exact mul_neg_of_neg_of_pos (sub_neg.2 L.s01) g016
  · change 0 < ⟪V 1, N.s1 • (x 6 - x 3) - (x 4 - x 3)⟫
    rw [inner_sub_right, real_inner_smul_right]
    have d1 : 0 < N.i * N.b - N.d := sub_pos.2 L.di
    have h : 0 < (N.i * N.b - N.d) * N.b * (N.s1 * ⟪V 1, x 6 - x 3⟫ - ⟪V 1, x 4 - x 3⟫) := by
      have e : (N.i * N.b - N.d) * N.b * (N.s1 * ⟪V 1, x 6 - x 3⟫ - ⟪V 1, x 4 - x 3⟫)
          = N.b * (((N.i * N.b - N.d) * N.s1 - (1 - N.f - N.i * (N.a - N.m))) * ⟪V 1, x 6 - x 3⟫) := by
        linear_combination (-(N.i * N.b - N.d)) * e126 - f126
      rw [e]; exact mul_pos L.b0 (mul_pos (sub_pos.2 L.v1) g126)
    exact pos_of_mul_pos_right h (mul_pos d1 L.b0).le
  · change 0 < ⟪U 2, N.s1 • (x 6 - x 3) - (x 4 - x 3)⟫
    rw [inner_sub_right, real_inner_smul_right]
    have h : 0 < N.b * (N.s1 * ⟪U 2, x 6 - x 3⟫ - ⟪U 2, x 4 - x 3⟫) := by
      have e : N.b * (N.s1 * ⟪U 2, x 6 - x 3⟫ - ⟪U 2, x 4 - x 3⟫) = (N.m - N.b * N.s1) * -⟪U 2, x 6 - x 3⟫ := by
        linear_combination -m235
      rw [e]; exact mul_pos (sub_pos.2 L.mb) (neg_pos.2 g235)
    exact pos_of_mul_pos_right h L.b0.le
  · change 0 < ⟪U 0, x 6 - x 3⟫
    exact g015
  · change 0 < ⟪U 1, x 6 - x 3⟫
    exact g125
  all_goals
    have a0 := L.a0.ne'
    have H0' := H0.ne'
  · change ⟪V 0, ((N.H + N.m - N.b * N.s0) / (N.a * N.H)) • (x 5 - x 3) - (x 2 - x 3)⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, valC R L, p016, e016]
    field_simp; ring
  · change ⟪U 0, ((N.H + N.m - N.b * N.s0) / (N.a * N.H)) • (x 5 - x 3) - (x 2 - x 3)⟫ < 0
    rw [inner_sub_right, real_inner_smul_right, valC R L, e015, hR]
    have e : (N.H + N.m - N.b * N.s0) / (N.a * N.H) * (R015 * ⟪U 0, x 6 - x 3⟫) -
          N.a⁻¹ * (R015 * ⟪U 0, x 6 - x 3⟫ - N.b * (N.s1 * ⟪U 0, x 6 - x 3⟫) + N.m * ⟪U 0, x 6 - x 3⟫)
        = -((R015 * ((N.b * N.s0 - N.m) / N.H) + (N.m - N.b * N.s1)) / N.a * ⟪U 0, x 6 - x 3⟫) := by
      field_simp; ring
    rw [e]
    exact neg_neg_of_pos (mul_pos (div_pos (add_pos (mul_pos R0 (div_pos (sub_pos.2 z) H0)) (sub_pos.2 L.mb)) L.a0) g015)
  · change 0 < ⟪U 4, ((N.H + N.m - N.b * N.s0) / (N.a * N.H)) • (x 5 - x 3) - (x 2 - x 3)⟫
    have g4 : ⟪U 4, x 6 - x 3⟫ = F * ⟪U 4, x 5 - x 3⟫ := mul_left_cancel₀ L.k0.ne' (by linear_combination g045 - ⟪U 4, x 5 - x 3⟫ * hF)
    rw [inner_sub_right, real_inner_smul_right, valC R L, e045, g4]
    have e : (N.H + N.m - N.b * N.s0) / (N.a * N.H) * ⟪U 4, x 5 - x 3⟫ -
          N.a⁻¹ * (⟪U 4, x 5 - x 3⟫ - N.b * ⟪U 4, x 5 - x 3⟫ + N.m * (F * ⟪U 4, x 5 - x 3⟫))
        = (N.H + N.m - N.b * N.s0 - N.H * (1 - N.b + N.m * F)) / (N.a * N.H) * ⟪U 4, x 5 - x 3⟫ := by
      field_simp
    rw [e]
    exact mul_pos (div_pos (sub_pos.2 S) (mul_pos L.a0 H0)) p045
  · change 0 < ⟪V 3, ((N.H + N.m - N.b * N.s0) / (N.a * N.H)) • (x 5 - x 3) - (x 2 - x 3)⟫
    rw [inner_sub_right, real_inner_smul_right, valC R L, e346, g346]
    have e : (N.H + N.m - N.b * N.s0) / (N.a * N.H) * ⟪V 3, x 5 - x 3⟫ - N.a⁻¹ * (⟪V 3, x 5 - x 3⟫ - N.b * 0 + N.m * 0)
        = (N.b * N.s0 - N.m) / (N.a * N.H) * -⟪V 3, x 5 - x 3⟫ := by
      field_simp; ring
    rw [e]
    exact mul_pos (div_pos (sub_pos.2 z) (mul_pos L.a0 H0)) (neg_pos.2 p346)
  · change 0 < ⟪V 0, x 5 - x 3⟫
    rw [p016]; exact mul_pos H0 g016
  · change 0 < ⟪V 4, x 5 - x 3⟫
    have h : 0 < N.J * ⟪V 4, x 5 - x 3⟫ := p046 ▸ mul_pos I0 g046
    exact pos_of_mul_pos_right h J0.le

/-- A quadrilateral at the side `34`. -/
theorem of_ringEdge (R : N.Ring x U V) (L : N.Label) (l : 1 - N.i + N.d ≤ N.f) (u : (1 - N.i) * N.m < N.f * (N.a - 1))
    (v : 1 - N.f < N.i * (N.a - N.m)) : Loc x := by
  intro A
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have h1 : (1 - N.i) * N.k < N.f * (1 - N.J) := by
    have : 0 < N.s1 * (N.c * (1 - N.i) + N.d * (1 - N.J)) :=
      mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 (L.iJ.trans L.J1))) (mul_pos L.d0 (sub_pos.2 L.J1)))
    linarith [L.es]
  have h2 : (1 - N.f) * N.J < N.i * (1 - N.k) := by
    have e : N.i * (1 - N.k) - (1 - N.f) * N.J = N.s0 * (N.i * N.c + N.J * N.d) := by
      linear_combination N.J * L.e2 - N.i * L.e1
    have : 0 < N.s0 * (N.i * N.c + N.J * N.d) := mul_pos (L.s10.trans L.s01) (add_pos (mul_pos L.i0 L.c0) (mul_pos J0 L.d0))
    linarith
  exact bipyramidWithAQuadrilateralAtARingEdgeIsLocallyRupert x N.a N.b N.m N.i N.d N.f N.J N.c N.k R.hm R.hA R.hB (det_ne R)
    L.a0 L.m0 J0 L.k0 L.i0 (L.iJ.trans L.J1) L.d0 l h1 h2 u v A

/-- The test of the short edge. -/
theorem of_shortEdge (R : N.Ring x U V) (L : N.Label) (K : 0 < N.b * (1 - N.i) - N.d * (N.a - 1)) (mb : N.m ≤ N.b) (e : 0 < N.i + N.f - 1 - N.d)
    (Jc : 1 ≤ N.J + N.c) (b1 : N.b ≤ 1) (X : 0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c)) (Y : 0 ≤ 1 - N.c - N.k + N.J * (N.m - N.b))
    (u : N.f * (N.a - 1) ≤ (1 - N.i) * N.m) {r : ℝ} (hr : (1 - N.J) * r = N.c * N.s1 + N.k) (le : r ≤ N.a - N.m + N.b * N.s1)
    (strict : N.b < 1 ∨ 1 < N.J + N.c ∨ r < N.a - N.m + N.b * N.s1) : Loc x := by
  intro A
  have j0 : 0 < 1 - N.J := sub_pos.2 L.J1
  have i1 : N.i < 1 := L.iJ.trans L.J1
  have r1 : 1 < r := lt_of_mul_lt_mul_left (by rw [mul_one, hr]; exact L.R1) j0.le
  have hr' : (1 - N.i) * r = N.f - N.d * N.s1 := by
    refine mul_left_cancel₀ j0.ne' ?_
    linear_combination (1 - N.i) * hr + L.es
  have D : N.d * (N.m - N.b * N.s1) < N.b * (N.b * N.s1) * (1 - N.i) :=
    short_test L.b0 L.d0 L.f0 i1 mb L.m0 e (y := N.b * N.s1) (by rw [mul_div_cancel_left₀ _ L.b0.ne']; exact hr') le u
  exact bipyramidWithASharperShortEdgeTestIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 r
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.es L.s10 L.mb
    (by linarith) hr' (short_bound b1 L.J1 Jc r1 le strict) (.inr ⟨by linarith, by linarith⟩) (by linarith) A

/-- Two parallel faces: `b = 1` and `J + c = 1`. -/
theorem of_parallel (R : N.Ring x U V) (L : N.Label) (b1 : N.b = 1) (Jc : N.J + N.c = 1) (am : N.m < N.a) (Jm : N.J * N.m < N.k)
    (u : N.f * (N.a - 1) ≤ (1 - N.i) * N.m) : Loc x := by
  have hJ : N.J = 1 - N.c := by linarith
  have hm : x 5 - x 3 = N.a • (x 2 - x 3) + (x 4 - x 3) - N.m • (x 6 - x 3) := by rw [R.hm, b1, one_smul]
  have hA : x 0 - x 3 = (1 - N.c) • (x 5 - x 3) + N.c • (x 4 - x 3) + N.k • (x 6 - x 3) := by rw [R.hA, hJ]
  obtain ⟨g015, e015, -⟩ := vals015 R L
  have s1m : N.s1 < N.m := by simpa [b1] using L.mb
  have v1 : 1 - N.f - N.i * (N.a - N.m) < (N.i - N.d) * N.s1 := by simpa [b1] using L.v1
  exact bipyramidWithOppositeParallelFacesAndAWallViewIsLocallyRupert x U V N.a N.m N.i N.d N.f N.c N.k N.s1
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 hm hA R.hB L.c0 L.d0 (hJ ▸ L.iJ) am (hJ ▸ Jm) (by linarith)
    (by rw [inner_sub_right, real_inner_smul_right, e015, sub_self]) L.s10 s1m v1

/-- A view along the edge from a base vertex to the other apex. -/
theorem of_edgeToTheApex (R : N.Ring x U V) (L : N.Label) (K : 0 < N.b * (1 - N.i) - N.d * (N.a - 1)) (M : N.b * N.J + N.c ≤ 1)
    (Jc : 1 ≤ N.J + N.c) (b1 : N.b ≤ 1) (mb : N.m < N.b) (am : N.a - 1 < N.m) {r : ℝ} (hr : (1 - N.J) * r = N.c * N.s1 + N.k)
    (hi : N.a - N.m + N.b * N.s1 < r) (Jm : N.J * N.m < N.k)
    (side : 1 - N.c - N.k ≤ N.J * (N.b - N.m) ∨ N.J * (N.b - N.m) < 1 - N.c - N.k ∧ N.b * N.J + N.c < 1 ∧ N.m * (1 - N.c) < N.b * N.k) : Loc x := by
  intro A
  have h : (1 - N.J) * (N.a - N.m + N.b * N.s1) < N.k + N.c * N.s1 := by
    have := mul_lt_mul_of_pos_left hi (sub_pos.2 L.J1)
    linarith
  have W := R.map A
  obtain ⟨-, -, -, -, -, -, -, -⟩ := W.pos
  exact EdgeToTheOtherApex.isLocallyRupert_of_shape W
    { a0 := L.a0, b0 := L.b0, m0 := L.m0, i0 := L.i0, d0 := L.d0, c0 := L.c0, k0 := L.k0, iJ := L.iJ, J1 := L.J1, e1 := L.e1, e2 := L.e2, es := L.es,
      s10 := L.s10, s01 := L.s01, s11 := L.s11, R1 := L.R1, mb := L.mb, v1 := L.v1, di := L.di, M1 := M, F0 := by linarith, G0 := K, b1 := b1,
      mb' := mb, am := am, u0Q := h, K0 := Jm, side := side }

/-- Below the level `m < b` with `K > 0`. -/
theorem locallyRupert_below (R : N.Ring x U V) (L : N.Label) (B : N.AltB) (mb : N.m < N.b) (K : 0 < N.K) : Loc x := by
  have K' : 0 < N.b * (1 - N.i) - N.d * (N.a - 1) := K
  obtain ⟨X, Y, W⟩ := B
  rcases lt_or_ge (N.J + N.c) 1 with Jc | Jc
  · exact J_narrow R L W.le K Jc
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have ck : N.c + N.k < 1 := by
    have : N.J * (N.m - N.b) < 0 := mul_neg_of_pos_of_neg J0 (sub_neg.2 mb)
    linarith
  rcases le_or_gt (N.b * N.s0) N.m with z | z
  · exact of_low R L mb Jc ck z
  have s01 : N.s0 < 1 := s0_lt_one_of_faces R L
  have H0 : 0 < N.H := apexHeight_pos J0 L.c0 s01 L.e1 ck
  have b1 : N.b ≤ 1 := by
    have : N.m * (1 - N.J - N.c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos L.m0.le (by linarith)
    have : 0 ≤ (1 - N.b) * N.k := by linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this L.k0)
  obtain ⟨F, hF⟩ : ∃ F, F * N.k = 1 - N.J - N.c := ⟨_, div_mul_cancel₀ _ L.k0.ne'⟩
  have X0 : 0 ≤ 1 - N.b + N.m * F := by
    have e : (1 - N.b + N.m * F) * N.k = (1 - N.b) * N.k + N.m * (1 - N.J - N.c) := by linear_combination N.m * hF
    exact nonneg_of_mul_nonneg_left (e ▸ X) L.k0
  rcases lt_or_ge (N.H * (1 - N.b + N.m * F)) (N.H + N.m - N.b * N.s0) with S | S
  · exact of_twoViews R L K' H0 z hF X0 (by linarith) S
  obtain ⟨Hb, Hk⟩ := excess L.k0 H0 L.m0 Jc F hF S
  have M : N.b * N.J + N.c ≤ 1 := label_bound J0 L.k0 Jc X Y
  obtain ⟨Jm, mk⟩ := Jm_lt L.b0 J0 L.k0 H0 L.m0 Jc s01 L.e1 M Hb Hk
  have Hs : N.H < N.s0 := by
    have h : N.H * N.b < N.s0 * N.b := by linarith [L.m0]
    exact lt_of_mul_lt_mul_right h L.b0.le
  have e : 0 < N.i + N.f - 1 - N.d := e_pos L.i0 L.d0 L.di b1 s01 Hs L.e2
  rcases lt_or_ge ((1 - N.i) * N.m) (N.f * (N.a - 1)) with u | u
  · have a1 : 1 < N.a := by
      have : 0 < N.f * (N.a - 1) := lt_trans (mul_pos (sub_pos.2 (L.iJ.trans L.J1)) L.m0) u
      exact sub_pos.1 (pos_of_mul_pos_right this L.f0.le)
    exact of_ringEdge R L (by linarith) u (v_neg a1 L.b0 b1 L.m0 L.i0 L.d0 (L.s10.trans L.s01) s01 Hb L.e2)
  obtain ⟨r, hr⟩ : ∃ r, (1 - N.J) * r = N.c * N.s1 + N.k := ⟨_, mul_div_cancel₀ _ (sub_pos.2 L.J1).ne'⟩
  rcases le_or_gt r (N.a - N.m + N.b * N.s1) with le | hi
  · by_cases strict : N.b < 1 ∨ 1 < N.J + N.c ∨ r < N.a - N.m + N.b * N.s1
    · exact of_shortEdge R L K' mb.le e Jc b1 X Y u hr le strict
    simp only [not_or, not_lt] at strict
    have hb : N.b = 1 := le_antisymm b1 strict.1
    exact of_parallel R L hb (le_antisymm strict.2.1 Jc) (by linarith) Jm u
  have am : N.a - 1 < N.m := by
    by_contra h
    have h1 : N.f * N.m ≤ N.f * (N.a - 1) := mul_le_mul_of_nonneg_left (not_lt.1 h) L.f0.le
    have h2 : (1 - N.i) * N.m < N.f * N.m := mul_lt_mul_of_pos_right (by linarith [L.d0]) L.m0
    linarith
  refine of_edgeToTheApex R L K' M Jc b1 mb am hr hi Jm ?_
  have Y' : N.J * (N.b - N.m) ≤ 1 - N.c - N.k := by linarith
  rcases Y'.lt_or_eq with h | h
  · exact .inr ⟨h, by linarith, mk ck⟩
  · exact .inl h.ge

/-- At the level `m = b` with `c + k < 1`, for every `K`. -/
theorem locallyRupert_level (R : N.Ring x U V) (L : N.Label) (mb : N.m = N.b) (ck : N.c + N.k < 1) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  let σ : Fin 7 → Fin 7 := ![4, 3, 2, 1, 0, 6, 5]
  have hσ : Function.Injective σ := by decide
  refine Loc.of_comp hσ ?_
  obtain ⟨g015, e015, -⟩ := vals015 R L
  obtain ⟨g126, -, -, -⟩ := vals126 R
  obtain ⟨e235, -, m235⟩ := vals235 R
  obtain ⟨g046, -, p046⟩ := vals046 R
  refine bipyramidWithViewsFromNeighborsToTheApexesIsLocallyRupert (fun i => x (σ i)) ![V 3, V 2, V 1, V 0, V 4] ![U 3, U 2, U 1, U 0, U 4]
    (rename R.b3 σ (by decide)) (rename R.b2 σ (by decide)) (rename R.b1 σ (by decide)) (rename R.b0 σ (by decide)) (rename R.b4 σ (by decide))
    (rename R.a3 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a0 σ (by decide)) (rename R.a4 σ (by decide)) ?_ ?_ ?_ ?_ (.inr (.inr ?_))
  · change 0 ≤ det3 (x 6 - x 3) (x 5 - x 3) (x 4 - x 3) * det3 (x 6 - x 3) (x 5 - x 3) (x 0 - x 3)
    have h : det3 (x 6 - x 3) (x 5 - x 3) (x 0 - x 3) = N.c * det3 (x 6 - x 3) (x 5 - x 3) (x 4 - x 3) := by
      rw [R.hA]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h, mul_left_comm]
    exact mul_nonneg L.c0.le (mul_self_nonneg _)
  · change 0 ≤ ⟪U 2, x 6 - x 4⟫
    have h : ⟪U 2, x 6 - x 3⟫ = ⟪U 2, x 4 - x 3⟫ := by
      rw [mb] at m235; exact (mul_left_cancel₀ L.b0.ne' m235).symm
    rw [← sub_sub_sub_cancel_right (x 6) (x 4) (x 3), inner_sub_right, h, sub_self]
  · change 0 ≤ ⟪U 0, x 6 - x 4⟫
    rw [← sub_sub_sub_cancel_right (x 6) (x 4) (x 3), inner_sub_right, e015]
    linarith [mul_le_mul_of_nonneg_right L.s11.le g015.le]
  · change 0 < ⟪V 4, x 5 - x 3⟫
    have h : 0 < N.J * ⟪V 4, x 5 - x 3⟫ := p046 ▸ mul_pos (by linarith) g046
    exact pos_of_mul_pos_right h J0.le
  · change det3 (x 2 - x 3) (x 1 - x 2) (x 5 - x 3) * det3 (x 2 - x 3) (x 1 - x 2) (x 6 - x 4) ≤ 0
    have hC : x 2 - x 3 = N.a⁻¹ • (x 5 - x 3 - N.b • (x 4 - x 3) + N.b • (x 6 - x 3)) := by
      rw [eq_inv_smul_iff₀ L.a0.ne', R.hm, mb]; module
    have key : ∀ p e g : ℝ³, det3 (N.a⁻¹ • (p - N.b • e + N.b • g)) (N.i • p - N.d • e + N.f • g - N.a⁻¹ • (p - N.b • e + N.b • g)) p
          = -(N.b * (N.f - N.d) / N.a) * det3 p e g ∧
        det3 (N.a⁻¹ • (p - N.b • e + N.b • g)) (N.i • p - N.d • e + N.f • g - N.a⁻¹ • (p - N.b • e + N.b • g)) (g - e)
          = (N.f - N.d) / N.a * det3 p e g := fun p e g => by
      constructor <;> · simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← sub_sub_sub_cancel_right (x 1) (x 2) (x 3), ← sub_sub_sub_cancel_right (x 6) (x 4) (x 3), hC, R.hB,
      (key _ _ _).1, (key _ _ _).2]
    have h : 0 ≤ N.b / (N.a * N.a) * (((N.f - N.d) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)) * ((N.f - N.d) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3))) :=
      mul_nonneg (div_nonneg L.b0.le (mul_self_nonneg _)) (mul_self_nonneg _)
    refine le_trans (le_of_eq ?_) (neg_nonpos.2 h)
    ring

/-- The view along the edge of the ring, `J + c = 1`, `b < 1`. -/
theorem of_neighbors (R : N.Ring x U V) (L : N.Label) (K : 0 ≤ N.b * (1 - N.i) - N.d * (N.a - 1)) (a1 : 1 < N.a) (mb : N.m = N.b)
    (b1 : N.b < 1) (Jc : N.J + N.c = 1) (ck : N.c + N.k = 1) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have hk : N.k = N.J := by linarith
  have hc : N.c = 1 - N.J := by linarith
  let σ : Fin 7 → Fin 7 := ![3, 4, 0, 1, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  refine Loc.of_comp hσ ?_
  obtain ⟨p125, -, -, f125⟩ := vals125 R
  obtain ⟨g016, e016, p016⟩ := vals016 R L
  obtain ⟨p045, -, g045⟩ := vals045 R
  refine bipyramidWithViewsFromNeighborsToTheApexesIsLocallyRupert (fun i => x (σ i)) ![V 3, V 4, V 0, V 1, V 2] ![U 3, U 4, U 0, U 1, U 2]
    (rename R.b3 σ (by decide)) (rename R.b4 σ (by decide)) (rename R.b0 σ (by decide)) (rename R.b1 σ (by decide)) (rename R.b2 σ (by decide))
    (rename R.a3 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a0 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a2 σ (by decide)) ?_ ?_ ?_ ?_ (.inr (.inr ?_))
  · change 0 ≤ det3 (x 6 - x 4) (x 5 - x 4) (x 3 - x 4) * det3 (x 6 - x 4) (x 5 - x 4) (x 2 - x 4)
    have hC : x 2 - x 3 = N.a⁻¹ • (x 5 - x 3 - N.b • (x 4 - x 3) + N.b • (x 6 - x 3)) := by
      rw [eq_inv_smul_iff₀ L.a0.ne', R.hm, mb]; module
    have key : ∀ p e g : ℝ³, det3 (g - e) (p - e) (N.a⁻¹ • (p - N.b • e + N.b • g) - e) = (N.a - 1) / N.a * det3 (g - e) (p - e) (0 - e) := fun p e g => by
      have a0 := L.a0.ne'
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; field_simp; ring
    have h3 : x 3 - x 4 = 0 - (x 4 - x 3) := by abel
    rw [← sub_sub_sub_cancel_right (x 6) (x 4) (x 3), ← sub_sub_sub_cancel_right (x 5) (x 4) (x 3), h3,
      ← sub_sub_sub_cancel_right (x 2) (x 4) (x 3), hC, key, mul_left_comm]
    exact mul_nonneg (div_nonneg (by linarith) L.a0.le) (mul_self_nonneg _)
  · change 0 ≤ ⟪U 4, x 6 - x 3⟫
    have h : N.k * ⟪U 4, x 6 - x 3⟫ = 0 := by rw [g045, show 1 - N.J - N.c = 0 by linarith, zero_mul]
    exact ((mul_eq_zero.1 h).resolve_left L.k0.ne').ge
  · change 0 ≤ ⟪U 1, x 6 - x 3⟫
    have h : 0 ≤ (N.b * N.f - N.d * N.m) * ⟪U 1, x 6 - x 3⟫ := f125 ▸ mul_nonneg K p125.le
    exact nonneg_of_mul_nonneg_right h (sub_pos.2 L.L0)
  · change 0 < ⟪V 2, x 5 - x 4⟫
    have p2 : ⟪V 2, x 6 - x 3⟫ = 0 := by simpa using face_eq R.b2 6 3
    have C2 : ⟪V 2, x 2 - x 3⟫ = 0 := by simpa using face_eq R.b2 2 3
    have e2 : ⟪V 2, x 4 - x 3⟫ < 0 := by simpa using face_lt R.b2 4 3
    have P2 : ⟪V 2, x 5 - x 3⟫ = N.b * ⟪V 2, x 4 - x 3⟫ := by
      have h := (R.ev (V 2)).1
      rw [p2, C2] at h; linear_combination h
    rw [← sub_sub_sub_cancel_right (x 5) (x 4) (x 3), inner_sub_right, P2]
    linarith [mul_neg_of_neg_of_pos e2 (sub_pos.2 b1)]
  · change det3 (x 0 - x 4) (x 1 - x 0) (x 5 - x 4) * det3 (x 0 - x 4) (x 1 - x 0) (x 6 - x 3) ≤ 0
    have key : ∀ p e g : ℝ³, det3 (N.J • p + (1 - N.J) • e + N.J • g - e) (N.i • p - N.d • e + N.f • g - (N.J • p + (1 - N.J) • e + N.J • g)) (p - e)
          = N.J * (1 + N.d - N.i) * det3 p e g ∧
        det3 (N.J • p + (1 - N.J) • e + N.J • g - e) (N.i • p - N.d • e + N.f • g - (N.J • p + (1 - N.J) • e + N.J • g)) g
          = -(N.J * (1 + N.d - N.i)) * det3 p e g := fun p e g => by
      constructor <;> · simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← sub_sub_sub_cancel_right (x 0) (x 4) (x 3), ← sub_sub_sub_cancel_right (x 1) (x 0) (x 3),
      ← sub_sub_sub_cancel_right (x 5) (x 4) (x 3), R.hA, R.hB, hk, hc, (key _ _ _).1, (key _ _ _).2]
    refine le_trans (le_of_eq ?_) (neg_nonpos.2 (mul_self_nonneg (N.J * (1 + N.d - N.i) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3))))
    ring

/-- The ring against the quadrilateral. -/
theorem of_ringAndQuadrilateral (R : N.Ring x U V) (L : N.Label) (K : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0) (v : 1 - N.f < N.i * (N.a - N.m))
    (Jc : N.J + N.c ≤ 1) (ck : N.c + N.k = 1) (df : N.d < N.f) (e : N.i + N.f - 1 - N.d < 0) : Loc x := by
  intro A
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have S : Sol x U V :=
    ⟨fun i => by
      fin_cases i
      exacts [R.a0, R.a1, R.a2, R.a3, (show ({0, 4, 5} : Finset (Fin 7)) = {4, 0, 5} by decide) ▸ R.a4],
    fun i => by
      fin_cases i
      exacts [R.b0, R.b1, R.b2, R.b3, (show ({0, 4, 6} : Finset (Fin 7)) = {4, 0, 6} by decide) ▸ R.b4]⟩
  obtain ⟨σ, F⟩ := bipyramidFaces_of S
  have D : 0 < N.c * (1 - N.i) + N.d * (1 - N.J) := add_pos (mul_pos L.c0 (sub_pos.2 (L.iJ.trans L.J1))) (mul_pos L.d0 (sub_pos.2 L.J1))
  have E : 0 < N.J * N.d + N.c * N.i := add_pos (mul_pos J0 L.d0) (mul_pos L.c0 L.i0)
  have h1 : (1 - N.i) * N.k ≤ (1 - N.J) * N.f := by linarith [L.es, mul_pos L.s10 D]
  have h2 : ((1 - N.J) * N.f - (1 - N.i) * N.k) * (N.J * N.d + N.c * N.i)
      < (N.i * (1 - N.k) - N.J * (1 - N.f)) * (N.c * (1 - N.i) + N.d * (1 - N.J)) := by
    have e0 : N.i * (1 - N.k) - N.J * (1 - N.f) = N.s0 * (N.J * N.d + N.c * N.i) := by
      linear_combination N.J * L.e2 - N.i * L.e1
    rw [← L.es, e0]
    have := mul_lt_mul_of_pos_right L.s01 (mul_pos D E)
    linarith
  have h3 : (N.J + N.c - 1) * (N.a * N.i + N.f - N.i * N.m - 1) ≤ N.k * (N.b * N.i - N.d) := by
    have p : 0 ≤ N.a * N.i + N.f - N.i * N.m - 1 := by linarith
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) p) (mul_nonneg L.k0.le (by linarith [L.di]))
  exact bipyramidWithTheRingAndAQuadrilateralIsLocallyRupert x σ N.a N.b N.m N.i N.d N.f N.J N.c N.k R.hm R.hA R.hB (det_ne R) F
    L.a0 L.b0 L.i0 L.d0 L.f0 J0 L.c0 L.k0 (L.iJ.trans L.J1) L.J1 h1 h2 (by linarith) (by linarith)
    (by rw [show 1 - N.c - N.k = 0 by linarith, mul_zero]; exact mul_pos J0 (sub_pos.2 df)) (by linarith) h3 A

/-- The outline next to the edge `35` in another numbering: `F v < 1`. -/
theorem of_outline (R : N.Ring x U V) (L : N.Label) (K : 0 < N.b * (1 - N.i) - N.d * (N.a - 1)) (a1 : 1 < N.a) (mb : N.m = N.b) (b1 : N.b < 1)
    (kJ : N.k < N.J) (ck : N.c + N.k = 1) (e : 0 < N.i + N.f - 1 - N.d) (u : N.f * (N.a - 1) ≤ (1 - N.i) * N.b) (H0 : 0 < N.H)
    (Fv : (N.J - N.k) * (N.i * (N.a - N.b) + N.f - 1) < N.k * (N.i * N.b - N.d)) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have J0' := J0.ne'
  have a0 := L.a0.ne'
  let σ : Fin 7 → Fin 7 := ![2, 1, 0, 4, 3, 5, 6]
  have hσ : Function.Injective σ := by decide
  refine Loc.of_comp hσ ?_
  have hc : N.c = 1 - N.k := by linarith
  have h5 : x 5 - x 4 = (1 / N.J) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) - (N.k / N.J) • (x 6 - x 4) := by
    rw [← sub_sub_sub_cancel_right (x 5) (x 4) (x 3), ← sub_sub_sub_cancel_right (x 0) (x 4) (x 3),
      ← sub_sub_sub_cancel_right (x 6) (x 4) (x 3), show x 3 - x 4 = -(x 4 - x 3) by abel, R.hA, hc]
    match_scalars <;> field_simp <;> ring
  have hC : x 2 - x 3 = N.a⁻¹ • (x 5 - x 3 - N.b • (x 4 - x 3) + N.b • (x 6 - x 3)) := by
    rw [eq_inv_smul_iff₀ a0, R.hm, mb]; module
  have h0 : x 2 - x 4 = (1 / N.a) • (x 5 - x 4) + ((N.a - 1) / N.a) • (x 3 - x 4) + (N.b / N.a) • (x 6 - x 4) := by
    rw [← sub_sub_sub_cancel_right (x 2) (x 4) (x 3), ← sub_sub_sub_cancel_right (x 5) (x 4) (x 3),
      ← sub_sub_sub_cancel_right (x 6) (x 4) (x 3), show x 3 - x 4 = -(x 4 - x 3) by abel, hC]
    match_scalars <;> field_simp <;> ring
  have h1 : x 1 - x 4 = N.i • (x 5 - x 4) - (N.i + N.f - 1 - N.d) • (x 3 - x 4) + N.f • (x 6 - x 4) := by
    rw [← sub_sub_sub_cancel_right (x 1) (x 4) (x 3), ← sub_sub_sub_cancel_right (x 5) (x 4) (x 3),
      ← sub_sub_sub_cancel_right (x 6) (x 4) (x 3), show x 3 - x 4 = -(x 4 - x 3) by abel, R.hB]
    module
  have det0 : det3 (x 5 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0 := by
    have h : det3 (x 5 - x 4) (x 3 - x 4) (x 6 - x 4) = -det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
      rw [← sub_sub_sub_cancel_right (x 5) (x 4) (x 3), ← sub_sub_sub_cancel_right (x 6) (x 4) (x 3),
        show x 3 - x 4 = -(x 4 - x 3) by abel]
      simp only [det3, PiLp.neg_apply, PiLp.sub_apply]; ring
    rw [h]; exact neg_ne_zero.2 (det_ne R)
  have kJ1 : N.k / N.J < 1 := (div_lt_one J0).2 kJ
  have i1 : N.i < 1 := L.iJ.trans L.J1
  have P1 : (N.a - 1) * (N.J - N.k) < N.b * N.J := by
    have h2 : N.a - 1 < N.b := by
      have : (1 - N.i) * N.b < N.f * N.b := mul_lt_mul_of_pos_right (by linarith [L.d0]) L.b0
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt u this) L.f0.le
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h2 (sub_pos.2 kJ)) (mul_le_mul_of_nonneg_left (by linarith [L.k0]) L.b0.le)
  have P2 : (N.a - 1) * (N.f * (N.J - N.k) + N.d * N.k) < (1 - N.i) * N.b * N.J := by
    have h2 := mul_le_mul_of_nonneg_right u (sub_pos.2 kJ).le
    have h3 := mul_lt_mul_of_pos_right (sub_pos.1 K) L.k0
    linarith
  have P3 : N.i * ((N.a - 1) * (N.J - N.k) + N.J - N.b * N.J) < N.J * (1 - N.f) + (N.i + N.f - 1 - N.d) * N.k := by
    linarith
  refine bipyramidWithAnOutlineNextToTheApexEdge35IsLocallyRupert (fun i => x (σ i)) (1 / N.J) 1 (N.k / N.J) N.i (N.i + N.f - 1 - N.d) N.f (1 / N.a)
    ((N.a - 1) / N.a) (N.b / N.a) h5 h0 h1 det0 ((one_lt_div J0).2 L.J1) (one_div_pos.2 L.a0) (div_pos (by linarith) L.a0) e
    (div_pos L.b0 L.a0) (div_pos L.k0 J0) kJ1 ?_ (by linarith [mul_pos L.i0 H0, mul_pos L.d0 (sub_pos.2 (s0_lt_one_of_faces R L)), L.e2]) ?_ ?_ ?_ ?_
  · rw [← add_div, div_lt_one L.a0]; linarith
  · rw [one_mul]
    have : (N.i + N.f - 1 - N.d) * (N.k / N.J) ≤ N.i + N.f - 1 - N.d := mul_le_of_le_one_right e.le kJ1.le
    linarith [L.d0]
  · have h : (N.a - 1) / N.a * (N.k / N.J) - 1 * (1 - 1 / N.a - N.b / N.a) = (N.b * N.J - (N.a - 1) * (N.J - N.k)) / (N.a * N.J) := by
      field_simp; ring
    have : 0 ≤ (N.b * N.J - (N.a - 1) * (N.J - N.k)) / (N.a * N.J) := div_nonneg (by linarith) (mul_pos L.a0 J0).le
    linarith
  · have h : (1 - N.i) * (1 * (N.b / N.a) + (N.a - 1) / N.a * (N.k / N.J)) - (1 - 1 / N.a) * (1 * N.f - (N.i + N.f - 1 - N.d) * (N.k / N.J))
        = ((1 - N.i) * N.b * N.J - (N.a - 1) * (N.f * (N.J - N.k) + N.d * N.k)) / (N.a * N.J) := by
      field_simp; ring
    have : 0 < ((1 - N.i) * N.b * N.J - (N.a - 1) * (N.f * (N.J - N.k) + N.d * N.k)) / (N.a * N.J) := div_pos (by linarith) (mul_pos L.a0 J0)
    linarith
  · have h : 1 / N.a * (1 - 1 * N.f + (N.i + N.f - 1 - N.d) * (N.k / N.J)) - N.i * (1 - 1 * (N.b / N.a) - (N.a - 1) / N.a * (N.k / N.J))
        = (N.J * (1 - N.f) + (N.i + N.f - 1 - N.d) * N.k - N.i * ((N.a - 1) * (N.J - N.k) + N.J - N.b * N.J)) / (N.a * N.J) := by
      field_simp; ring
    have : 0 < (N.J * (1 - N.f) + (N.i + N.f - 1 - N.d) * N.k - N.i * ((N.a - 1) * (N.J - N.k) + N.J - N.b * N.J)) / (N.a * N.J) :=
      div_pos (by linarith) (mul_pos L.a0 J0)
    linarith

/-- A pentagon outline along the edge `34` in another numbering: `F v ≥ 1` and `046` is visible. -/
theorem of_pentagon (R : N.Ring x U V) (L : N.Label) (K : 0 < N.b * (1 - N.i) - N.d * (N.a - 1)) (a1 : 1 < N.a) (mb : N.m = N.b) (b1 : N.b < 1)
    (kJ : N.k < N.J) (ck : N.c + N.k = 1) (bJ : N.b * N.J ≤ N.k) (H0 : 0 < N.H) (e : 0 < N.i + N.f - 1 - N.d) (fib : N.i * N.b < N.f)
    (ia : N.i * N.a < 1) (v : 1 - N.f < N.i * (N.a - N.b)) (Fv : N.k * (N.i * N.b - N.d) ≤ (N.J - N.k) * (N.i * (N.a - N.b) + N.f - 1))
    {r : ℝ} (hr : (1 - N.J) * r = N.c * N.s1 + N.k) (hi : N.a - N.b + N.b * N.s1 < r) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have J0' := J0.ne'
  have a0 := L.a0.ne'
  have k0 := L.k0.ne'
  have b0 := L.b0.ne'
  have s01 : N.s0 < 1 := s0_lt_one_of_faces R L
  let σ : Fin 7 → Fin 7 := ![1, 2, 3, 4, 0, 6, 5]
  have hσ : Function.Injective σ := by decide
  refine Loc.of_comp hσ ?_
  obtain ⟨g015, e015, p015⟩ := vals015 R L
  obtain ⟨g016, e016, -⟩ := vals016 R L
  obtain ⟨p125, -, e125, f125⟩ := vals125 R
  obtain ⟨g126, -, e126, f126⟩ := vals126 R
  obtain ⟨e235, p235, m235⟩ := vals235 R
  obtain ⟨p345, e345, g345⟩ := vals345 R L
  obtain ⟨g046, e046, p046⟩ := vals046 R
  have hc : N.c = 1 - N.k := by linarith
  have e046' : ⟪V 4, x 5 - x 3⟫ = 0 := by
    have h : N.J * ⟪V 4, x 5 - x 3⟫ = 0 := by rw [p046, show 1 - N.c - N.k = 0 by linarith, zero_mul]
    exact (mul_eq_zero.1 h).resolve_left J0'
  have g235 : ⟪U 2, x 6 - x 3⟫ = ⟪U 2, x 4 - x 3⟫ := by
    rw [mb] at m235; exact (mul_left_cancel₀ b0 m235).symm
  have eC : x 0 - x 4 = N.J • (x 5 - x 3) - N.k • (x 4 - x 3) + N.k • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 0) (x 4) (x 3), R.hA, hc]; module
  have eg : x 6 - x 4 = (x 6 - x 3) - (x 4 - x 3) := by rw [sub_sub_sub_cancel_right]
  have ep : x 5 - x 4 = (x 5 - x 3) - (x 4 - x 3) := by rw [sub_sub_sub_cancel_right]
  have h5 : x 6 - x 4 = (N.J / N.k) • (x 3 - x 4) + (1 / N.k) • (x 0 - x 4) - (N.J / N.k) • (x 5 - x 4) := by
    rw [eC, eg, ep, show x 3 - x 4 = -(x 4 - x 3) by abel]
    match_scalars <;> field_simp <;> ring
  have h0 : x 1 - x 4 = (N.f - (N.i + N.f - 1 - N.d) / N.J * N.k) • (x 6 - x 4) + ((N.i + N.f - 1 - N.d) / N.J) • (x 0 - x 4)
      + (1 + N.d - N.f) • (x 5 - x 4) := by
    rw [eC, eg, ep, ← sub_sub_sub_cancel_right (x 1) (x 4) (x 3), R.hB]
    match_scalars <;> field_simp <;> ring
  have hC : x 2 - x 3 = N.a⁻¹ • (x 5 - x 3 - N.b • (x 4 - x 3) + N.b • (x 6 - x 3)) := by
    rw [eq_inv_smul_iff₀ a0, R.hm, mb]; module
  have h1 : x 2 - x 4 = (N.b / N.a + (N.a - 1) / (N.a * N.J) * N.k) • (x 6 - x 4) - ((N.a - 1) / (N.a * N.J)) • (x 0 - x 4)
      + (1 : ℝ) • (x 5 - x 4) := by
    rw [eC, eg, ep, ← sub_sub_sub_cancel_right (x 2) (x 4) (x 3), hC]
    match_scalars <;> field_simp <;> ring
  have c0' : 0 < (N.i + N.f - 1 - N.d) / N.J := div_pos e J0
  have d0' : 0 < (N.a - 1) / (N.a * N.J) := div_pos (by linarith) (mul_pos L.a0 J0)
  have le' : N.b / N.a + (N.a - 1) / (N.a * N.J) * N.k ≤ N.f - (N.i + N.f - 1 - N.d) / N.J * N.k := by
    have h := shadow_le b1 a1 L.d0 L.i0 L.k0 L.di fib ia e v Fv
    have q : N.f - (N.i + N.f - 1 - N.d) / N.J * N.k - (N.b / N.a + (N.a - 1) / (N.a * N.J) * N.k)
        = (N.J * (N.a * N.f - N.b) - N.k * (N.a - 1 + N.a * (N.i + N.f - 1 - N.d))) / (N.a * N.J) := by
      field_simp; ring
    have : 0 ≤ (N.J * (N.a * N.f - N.b) - N.k * (N.a - 1 + N.a * (N.i + N.f - 1 - N.d))) / (N.a * N.J) :=
      div_nonneg (by linarith) (mul_pos L.a0 J0).le
    linarith
  have J1' : N.f - (N.i + N.f - 1 - N.d) / N.J * N.k < 1 := by
    have h := shadow_lt b1 L.i0 L.d0 L.k0 kJ L.di bJ s01 H0 L.e2
    have q : 1 - (N.f - (N.i + N.f - 1 - N.d) / N.J * N.k) = ((N.i + N.f - 1 - N.d) * N.k - (N.f - 1) * N.J) / N.J := by
      field_simp; ring
    have : 0 < ((N.i + N.f - 1 - N.d) * N.k - (N.f - 1) * N.J) / N.J := div_pos (by linarith) J0
    linarith
  have km' : 1 + N.d - N.f ≤ (N.f - (N.i + N.f - 1 - N.d) / N.J * N.k) * (N.J / N.k) := by
    have ik : N.i * N.k ≤ N.f * N.J := by
      have i1 : N.i < 1 := L.iJ.trans L.J1
      have h : 0 < N.s1 * (N.c * (1 - N.i) + N.d * (1 - N.J)) :=
        mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 i1)) (mul_pos L.d0 (sub_pos.2 L.J1)))
      have h2 : (1 - N.J) * N.k ≤ (1 - N.i) * N.k := mul_le_mul_of_nonneg_right (by linarith [L.iJ]) L.k0.le
      have h3 : N.k < N.f := lt_of_mul_lt_mul_left (by linarith [L.es]) (sub_pos.2 L.J1).le
      exact le_trans (mul_le_mul_of_nonneg_right (L.iJ.le) L.k0.le) (by
        rw [mul_comm N.f]; exact mul_le_mul_of_nonneg_left h3.le J0.le)
    have q : (N.f - (N.i + N.f - 1 - N.d) / N.J * N.k) * (N.J / N.k) - (1 + N.d - N.f) = (N.f * N.J - N.i * N.k) / N.k := by
      field_simp; ring
    have : 0 ≤ (N.f * N.J - N.i * N.k) / N.k := div_nonneg (by linarith) L.k0.le
    linarith
  obtain ⟨u125, hu⟩ : ∃ t : ℝ, ⟪U 1, x 4 - x 3⟫ = t * ⟪U 1, x 5 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ p125.ne').symm⟩
  obtain ⟨T, hT⟩ : ∃ t : ℝ, ⟪U 1, x 6 - x 3⟫ = t * ⟪U 1, x 5 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ p125.ne').symm⟩
  obtain ⟨w, hw⟩ : ∃ t : ℝ, ⟪V 1, x 4 - x 3⟫ = t * ⟪V 1, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ g126.ne').symm⟩
  obtain ⟨n, hn⟩ : ∃ t : ℝ, ⟪V 1, x 5 - x 3⟫ = t * ⟪V 1, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ g126.ne').symm⟩
  have bu : N.b * u125 = N.b * T - (N.a - 1) := by
    refine mul_right_cancel₀ p125.ne' ?_
    rw [hu, hT, mb] at e125; linear_combination e125
  have bw : N.b * w = n - (N.a - N.b) := by
    refine mul_right_cancel₀ g126.ne' ?_
    rw [hw, hn, mb] at e126; linear_combination e126
  have T0 : 0 < T := by
    have h : (N.b * N.f - N.d * N.m) * T = N.b * (1 - N.i) - N.d * (N.a - 1) := by
      refine mul_right_cancel₀ p125.ne' ?_
      rw [hT] at f125; simp only [Nums.K] at f125; linear_combination -f125
    exact pos_of_mul_pos_right (h ▸ K) (sub_pos.2 L.L0).le
  obtain ⟨t0, ht0⟩ : ∃ t : ℝ, t = N.b * N.J / N.k := ⟨_, rfl⟩
  have t00 : 0 < t0 := ht0 ▸ div_pos (mul_pos L.b0 J0) L.k0
  have t01 : t0 ≤ 1 := ht0 ▸ (div_le_one L.k0).2 bJ
  have A0 : N.J / N.k * n + t0 * (1 - w) = N.J * N.a / N.k := by
    have : n = N.b * w + (N.a - N.b) := by linarith
    rw [ht0, this]; field_simp; ring
  have B0 : N.J / N.k + t0 * (T - u125) = N.J * N.a / N.k := by
    have : N.b * (T - u125) = N.a - 1 := by linarith
    rw [ht0]; linear_combination (N.J / N.k) * this
  have P0 : 0 < N.J * N.a / N.k := div_pos (mul_pos J0 L.a0) L.k0
  obtain ⟨δ, δ0, hA, hB, ht⟩ : ∃ δ : ℝ, 0 < δ ∧ 0 < N.J * N.a / N.k + δ * -(1 - w) ∧ 0 < N.J * N.a / N.k + δ * -(T - u125) ∧ 0 < t0 + δ * -1 := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ 0 < N.J * N.a / N.k + δ * -(1 - w) ∧ 0 < N.J * N.a / N.k + δ * -(T - u125) ∧ 0 < t0 + δ * -1 :=
      (eventually_mem_nhdsWithin.mono fun _ h => h).and ((small_pos P0 _).and ((small_pos P0 _).and (small_pos t00 _)))
    exact h.exists
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = t0 - δ := ⟨_, rfl⟩
  have tpos : 0 < t := by rw [htd]; linarith
  have At : 0 < N.J / N.k * n + t * (1 - w) := by
    have : N.J / N.k * n + t * (1 - w) = N.J * N.a / N.k + δ * -(1 - w) := by rw [htd]; linear_combination A0
    rw [this]; exact hA
  have Bt : 0 < N.J / N.k + t * (T - u125) := by
    have : N.J / N.k + t * (T - u125) = N.J * N.a / N.k + δ * -(T - u125) := by rw [htd]; linear_combination B0
    rw [this]; exact hB
  refine bipyramidWithAPentagonShadowAlongAnApexEdgeIsLocallyRupert (fun i => x (σ i)) ![V 1, V 2, V 3, V 4, V 0] ![U 1, U 2, U 3, U 4, U 0]
    (N.J / N.k) (1 / N.k) (N.J / N.k) (N.b / N.a + (N.a - 1) / (N.a * N.J) * N.k) ((N.a - 1) / (N.a * N.J)) 1
    (N.f - (N.i + N.f - 1 - N.d) / N.J * N.k) ((N.i + N.f - 1 - N.d) / N.J) (1 + N.d - N.f) (1 - t)
    (rename R.b1 σ (by decide)) (rename R.b2 σ (by decide)) (rename R.b3 σ (by decide)) (rename R.b4 σ (by decide)) (rename R.b0 σ (by decide))
    (rename R.a1 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a3 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a0 σ (by decide))
    h5 h0 (by rw [one_smul] at h1 ⊢; exact h1) c0' d0' le' J1' km' ?_ ?_ (.inr ?_) (by linarith) (by linarith) ?_
  · change ⟪V 0, x 3 - x 4⟫ < 0
    rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, e016]
    exact neg_neg_of_pos (mul_pos (L.s10.trans L.s01) g016)
  · change 0 < ⟪U 0, x 2 - x 6⟫
    obtain ⟨q, hq⟩ : ∃ q : ℝ, ⟪U 0, x 5 - x 3⟫ = q * ⟪U 0, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ g015.ne').symm⟩
    have qr : q = r := by
      have h : (1 - N.J) * q = N.c * N.s1 + N.k := by
        refine mul_right_cancel₀ g015.ne' ?_
        have h := (R.ev (U 0)).2.1
        rw [face_eq R.a0 0 5, e015, hq] at h
        linear_combination h
      exact mul_left_cancel₀ (sub_pos.2 L.J1).ne' (h.trans hr.symm)
    rw [← sub_sub_sub_cancel_right (x 2) (x 6) (x 3), inner_sub_right, valC R L, mb, e015, hq, qr]
    have q' : N.a⁻¹ * (r * ⟪U 0, x 6 - x 3⟫ - N.b * (N.s1 * ⟪U 0, x 6 - x 3⟫) + N.b * ⟪U 0, x 6 - x 3⟫) - ⟪U 0, x 6 - x 3⟫
        = (r - (N.a - N.b + N.b * N.s1)) / N.a * ⟪U 0, x 6 - x 3⟫ := by
      field_simp; ring
    rw [q']
    exact mul_pos (div_pos (sub_pos.2 hi) L.a0) g015
  · change ⟪V 1, (1 / N.k) • (x 0 - x 4) - (N.J / N.k) • (x 5 - x 4)⟫ ≤ 0
    have q : (1 / N.k) • (x 0 - x 4) - (N.J / N.k) • (x 5 - x 4) = (x 6 - x 3) + ((N.J - N.k) / N.k) • (x 4 - x 3) := by
      rw [eC, ep]; match_scalars <;> field_simp <;> ring
    rw [q, inner_add_right, real_inner_smul_right, hw]
    have h : (N.J - N.k) * w ≤ -N.k := by
      have d1 : 0 < N.i * N.b - N.d := sub_pos.2 L.di
      have nn : (N.i * N.b - N.d) * n = N.b * (1 - N.f) + N.d * (N.b - N.a) := by
        refine mul_right_cancel₀ g126.ne' ?_
        rw [hn, mb] at f126; linear_combination f126
      have wv : (N.i * N.b - N.d) * w = -(N.i * (N.a - N.b) + N.f - 1) := by
        refine mul_left_cancel₀ b0 ?_
        linear_combination (N.i * N.b - N.d) * bw + nn
      have : (N.i * N.b - N.d) * ((N.J - N.k) * w) ≤ (N.i * N.b - N.d) * -N.k := by
        have q2 : (N.i * N.b - N.d) * ((N.J - N.k) * w) = -((N.J - N.k) * (N.i * (N.a - N.b) + N.f - 1)) := by
          linear_combination (N.J - N.k) * wv
        linarith
      exact le_of_mul_le_mul_left this d1
    have q2 : ⟪V 1, x 6 - x 3⟫ + (N.J - N.k) / N.k * (w * ⟪V 1, x 6 - x 3⟫) = (N.k + (N.J - N.k) * w) / N.k * ⟪V 1, x 6 - x 3⟫ := by
      field_simp
    rw [q2]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) L.k0.le) g126.le
  · change (1 / N.k) • (x 0 - x 4) - (1 - t) • (x 6 - x 4) ∈
      closure {y | 0 < ⟪V 1, y⟫ ∧ ⟪V 2, y⟫ < 0 ∧ 0 < ⟪V 4, y⟫ ∧ 0 < ⟪U 1, y⟫ ∧ ⟪U 2, y⟫ < 0 ∧ ⟪U 3, y⟫ < 0}
    have q : (1 / N.k) • (x 0 - x 4) - (1 - t) • (x 6 - x 4) = (N.J / N.k) • (x 5 - x 3) - t • (x 4 - x 3) + t • (x 6 - x 3) := by
      rw [eC, eg]; match_scalars <;> field_simp <;> ring
    rw [q]
    obtain ⟨W, hW⟩ : ∃ W : ℝ³, W = (N.J / N.k) • (x 5 - x 3) - t • (x 4 - x 3) + t • (x 6 - x 3) := ⟨_, rfl⟩
    rw [← hW]
    have val : ∀ m : ℝ³, ⟪m, W⟫ = N.J / N.k * ⟪m, x 5 - x 3⟫ - t * ⟪m, x 4 - x 3⟫ + t * ⟪m, x 6 - x 3⟫ := fun m => by
      rw [hW]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
    have W1 : 0 < ⟪V 1, W⟫ := by
      have h : ⟪V 1, W⟫ = (N.J / N.k * n + t * (1 - w)) * ⟪V 1, x 6 - x 3⟫ := by rw [val, hn, hw]; ring
      rw [h]; exact mul_pos At g126
    have W2 : ⟪V 2, W⟫ < 0 := by
      have p2 : ⟪V 2, x 6 - x 3⟫ = 0 := by simpa using face_eq R.b2 6 3
      have C2 : ⟪V 2, x 2 - x 3⟫ = 0 := by simpa using face_eq R.b2 2 3
      have e2 : ⟪V 2, x 4 - x 3⟫ < 0 := by simpa using face_lt R.b2 4 3
      have P2 : ⟪V 2, x 5 - x 3⟫ = N.b * ⟪V 2, x 4 - x 3⟫ := by
        have h := (R.ev (V 2)).1
        rw [p2, C2] at h; linear_combination h
      have h : ⟪V 2, W⟫ = (t0 - t) * ⟪V 2, x 4 - x 3⟫ := by rw [val, P2, p2, ht0]; ring
      rw [h]; exact mul_neg_of_pos_of_neg (by rw [htd]; linarith) e2
    have W4 : ⟪V 4, W⟫ = 0 := by rw [val, e046', e046]; ring
    have W5 : 0 < ⟪U 1, W⟫ := by
      have h : ⟪U 1, W⟫ = (N.J / N.k + t * (T - u125)) * ⟪U 1, x 5 - x 3⟫ := by rw [val, hu, hT]; ring
      rw [h]; exact mul_pos Bt p125
    have W6 : ⟪U 2, W⟫ = 0 := by rw [val, p235, g235]; ring
    have W7 : ⟪U 3, W⟫ < 0 := by
      rw [val, p345, e345, mul_zero, mul_zero, sub_zero, zero_add]
      exact mul_neg_of_pos_of_neg tpos g345
    have lim : Tendsto (fun ε : ℝ => W + ε • (x 6 - x 3)) (𝓝[>] 0) (𝓝 W) := by
      have h : Continuous fun ε : ℝ => W + ε • (x 6 - x 3) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto lim ?_
    have ev : ∀ (m : ℝ³), 0 < ⟪m, W⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪m, W + ε • (x 6 - x 3)⟫ := fun m h =>
      (small_pos h ⟪m, x 6 - x 3⟫).mono fun ε hε => by rwa [inner_add_right, real_inner_smul_right]
    have ev' : ∀ (m : ℝ³), ⟪m, W⟫ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪m, W + ε • (x 6 - x 3)⟫ < 0 := fun m h =>
      (small_pos (neg_pos.2 h) (-⟪m, x 6 - x 3⟫)).mono fun ε hε => by rw [inner_add_right, real_inner_smul_right]; linarith
    have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin.mono fun _ h => h
    filter_upwards [ev _ W1, ev' _ W2, ev _ W5, ev' _ W7, pos] with ε h1 h2 h5 h7 h0
    refine ⟨h1, h2, ?_, h5, ?_, h7⟩
    · rw [inner_add_right, real_inner_smul_right, W4, zero_add]; exact mul_pos h0 g046
    · rw [inner_add_right, real_inner_smul_right, W6, zero_add, g235]; exact mul_neg_of_pos_of_neg h0 e235

/-- At the level `m = b` with `c + k = 1`, except `K > 0`, `b = 1`, `J + c = 1`. -/
theorem locallyRupert_level_edge (R : N.Ring x U V) (L : N.Label) (B : N.AltB) (mb : N.m = N.b) (ck : N.c + N.k = 1)
    (tie : ¬ (0 < N.K ∧ N.b = 1 ∧ N.J + N.c = 1)) : Loc x := by
  obtain ⟨X, -, W⟩ := B
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have i1 : N.i < 1 := L.iJ.trans L.J1
  have s01 : N.s0 < 1 := s0_lt_one_of_faces R L
  have s00 : 0 < N.s0 := L.s10.trans L.s01
  have a1 : 1 < N.a := by linarith
  have bJ : N.b * N.J ≤ N.k := by
    rw [mb, show 1 - N.J - N.c = N.k - N.J by linarith] at X
    linarith
  have top : N.i * N.H < 1 - N.i * N.b := top_height L.b0 L.i0 L.iJ L.c0 s00 s01 L.e1 ck bJ
  have H0 : 0 < N.H := by
    have : 0 < N.J * N.H := by
      have h : N.J * N.H = N.c * (1 - N.s0) := by linear_combination L.e1 - ck
      exact h ▸ mul_pos L.c0 (sub_pos.2 s01)
    exact pos_of_mul_pos_right this J0.le
  have H1 : N.H < 1 := L.H1
  have df : N.d < N.f := by
    have h := L.L0
    rw [mb, mul_comm N.d] at h
    exact lt_of_mul_lt_mul_left h L.b0.le
  have high : N.i + N.f - 1 - N.d ≤ 0 → N.b < 1 → N.s0 < N.H := fun e b1 => by
    have h1 : N.i * (1 - N.H) ≤ N.d * (1 - N.s0) := by linarith [L.e2]
    have h2 : N.d * (1 - N.s0) < N.i * N.b * (1 - N.s0) := mul_lt_mul_of_pos_right L.di (sub_pos.2 s01)
    have h3 : 1 - N.H < N.b * (1 - N.s0) := lt_of_mul_lt_mul_left (by linarith) L.i0.le
    have h4 : N.b * (1 - N.s0) ≤ 1 * (1 - N.s0) := mul_le_mul_of_nonneg_right b1.le (sub_pos.2 s01).le
    linarith
  rcases le_or_gt N.K 0 with K | K
  · have K' : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0 := K
    have ia : 1 ≤ N.i * N.a := by
      have h1 : N.d * (N.a - 1) ≤ N.i * N.b * (N.a - 1) := mul_le_mul_of_nonneg_right L.di.le (by linarith)
      have h2 : 1 - N.i ≤ N.i * (N.a - 1) := le_of_mul_le_mul_left (by linarith) L.b0
      linarith
    have v : 1 - N.f < N.i * (N.a - N.b) := v_neg_top L.i0 i1 L.b0.le L.d0 L.f0 s00 H1 L.e2 top (.inl ia)
    have u : (1 - N.i) * N.m < N.f * (N.a - 1) := by
      rw [mb]
      have := mul_lt_mul_of_pos_right df (sub_pos.2 a1)
      linarith
    rcases le_or_gt 0 (N.i + N.f - 1 - N.d) with e | e
    · exact of_ringEdge R L (by linarith) u (mb ▸ v)
    rcases le_or_gt (N.J + N.c) 1 with Jc | Jc
    · exact of_ringAndQuadrilateral R L K' (mb ▸ v) Jc ck df e
    have b1 : N.b < 1 := by
      have : N.b * N.J < 1 * N.J := by rw [one_mul]; linarith
      exact lt_of_mul_lt_mul_right this J0.le
    exact J_apexEdge45 R L b1 (high e.le b1)
  have K' : 0 < N.b * (1 - N.i) - N.d * (N.a - 1) := K
  rcases lt_or_ge (N.J + N.c) 1 with Jc | Jc
  · exact J_narrow R L W.le K Jc
  rcases Jc.eq_or_lt with Jc | Jc
  · have hk : N.k = N.J := by linarith
    have b1 : N.b ≤ 1 := by
      have : N.b * N.J ≤ 1 * N.J := by rw [one_mul]; linarith
      exact le_of_mul_le_mul_right this J0
    exact of_neighbors R L K'.le a1 mb (lt_of_le_of_ne b1 fun h => tie ⟨K, h, Jc.symm⟩) Jc.symm ck
  have kJ : N.k < N.J := by linarith
  have b1 : N.b < 1 := by
    have : N.b * N.J < 1 * N.J := by rw [one_mul]; linarith
    exact lt_of_mul_lt_mul_right this J0.le
  rcases le_or_gt (N.i + N.f - 1 - N.d) 0 with e | e
  · exact J_apexEdge45 R L b1 (high e b1)
  rcases lt_or_ge ((1 - N.i) * N.b) (N.f * (N.a - 1)) with u | u
  · have v : 1 - N.f < N.i * (N.a - N.b) := v_neg_top L.i0 i1 L.b0.le L.d0 L.f0 s00 H1 L.e2 top (.inr u)
    exact of_ringEdge R L (by linarith) (mb.symm ▸ u) (mb ▸ v)
  rcases lt_or_ge ((N.J - N.k) * (N.i * (N.a - N.b) + N.f - 1)) (N.k * (N.i * N.b - N.d)) with Fv | Fv
  · exact of_outline R L K' a1 mb b1 kJ ck e u H0 Fv
  have v : 1 - N.f < N.i * (N.a - N.b) := by
    have h : 0 < (N.J - N.k) * (N.i * (N.a - N.b) + N.f - 1) := lt_of_lt_of_le (mul_pos L.k0 (sub_pos.2 L.di)) Fv
    have := pos_of_mul_pos_right h (sub_pos.2 kJ).le
    linarith
  obtain ⟨r, hr⟩ : ∃ r, (1 - N.J) * r = N.c * N.s1 + N.k := ⟨_, mul_div_cancel₀ _ (sub_pos.2 L.J1).ne'⟩
  rcases le_or_gt r (N.a - N.b + N.b * N.s1) with le | hi
  · have Y : 0 ≤ 1 - N.c - N.k + N.J * (N.m - N.b) := by rw [mb, sub_self, mul_zero, add_zero]; linarith
    exact of_shortEdge R L K' mb.le e Jc.le b1.le X Y (mb.symm ▸ u) hr (mb.symm ▸ le) (.inl b1)
  have fib : N.i * N.b < N.f := by
    have := mul_pos L.d0 s00
    linarith [L.e2]
  have ia : N.i * N.a < 1 := by
    have h1 : N.i * N.b * (N.a - 1) < N.f * (N.a - 1) := mul_lt_mul_of_pos_right fib (sub_pos.2 a1)
    have h2 : N.i * (N.a - 1) < 1 - N.i := lt_of_mul_lt_mul_left (by linarith) L.b0.le
    linarith
  exact of_pentagon R L K' a1 mb b1 kJ ck bJ H0 e fib ia v Fv hr hi

end MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces
