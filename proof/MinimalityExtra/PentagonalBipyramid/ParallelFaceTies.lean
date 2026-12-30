module

public import MinimalityExtra.PentagonalBipyramid.PentagonShadowAndStoppedWall
public import MinimalityExtra.BipyramidWithTwoHeightTestsAtAShortEdge
public import MinimalityExtra.TwoWideAngles

/-!
# Two ties with `H ≥ 0`: parallel faces

- `isLocallyRupert_of_parallel_side`: `b s0 ≥ H + m`, by two wide angles (numbering `D E A B C P Q`).
- `tie_height_test`, `isLocallyRupert_of_tie_height_test`: `m = a`, `f = 1`, `b s0 > m`, by the height test at a short edge.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.RingAndQuadrilateral (det_view cp ce cg from_three)
open MinimalityExtra.SweepThroughAFace (view)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-! ## Two wide angles -/

/-- `i + f < 1 + d`, from the low side of the face `016`. -/
theorem sum_of_T (R : N.Ring x U V) (L : N.Label) (T : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) : N.i + N.f < 1 + N.d := by
  have s01 := s0_lt_one_of_faces R L
  have H1 : N.H < 1 := L.H1
  have J0 := L.J0
  have i1 : N.i < 1 := L.iJ.trans L.J1
  have e : N.J * (N.f - N.d) - (1 - N.i) * (1 - N.c - N.k) = N.J * (1 - N.H) - (1 - N.s0) * (N.J * N.d - (1 - N.i) * N.c) := by
    linear_combination N.J * L.e2 + (1 - N.i) * L.e1
  have h1 := mul_nonneg (sub_pos.2 s01).le (mul_nonneg (sub_pos.2 i1).le L.c0.le)
  have h2 : N.J * (1 - N.H) ≤ N.J * (N.d * (1 - N.s0)) := by linarith
  have h3 := le_of_mul_le_mul_left h2 J0
  have := mul_pos (sub_pos.2 i1) (sub_pos.2 H1)
  linarith [L.e2]

theorem isLocallyRupert_of_parallel_side (R : N.Ring x U V) (L : N.Label) (H0 : 0 ≤ N.H)
    (narrow : N.b * (N.J + N.c + N.k - 1) < N.c * (N.a - 1 + N.b - N.m)) (K : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0)
    (T : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) (S : N.H + N.m ≤ N.b * N.s0) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have d0 := L.d0
  have c0 := L.c0
  have s01 := s0_lt_one_of_faces R L
  have H1 : N.H < 1 := L.H1
  have s00 : 0 < N.s0 := L.s10.trans L.s01
  have sum := sum_of_T R L T
  set D := det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) with hD
  have D0 : D ≠ 0 := R.pos.2.2.2.2.2.2.2
  have pt : ∀ i k : Fin 7, x i - x k = view x (cp N.a N.i N.J i - cp N.a N.i N.J k) (ce N.a N.b N.d N.c i - ce N.a N.b N.d N.c k)
      (cg N.a N.m N.f N.k k * 0 + cg N.a N.m N.f N.k i - cg N.a N.m N.f N.k k) := by
    intro i k
    rw [← sub_sub_sub_cancel_right (x i) (x k) (x 3), from_three R i, from_three R k]
    unfold view; module
  let σ : Fin 7 → Fin 7 := ![3, 4, 0, 1, 2, 5, 6]
  have hσ : Function.Injective σ := by decide
  refine Loc.of_comp hσ (bipyramidWithTwoWideAnglesIsLocallyRupert (fun i => x (σ i)) ![U 3, U 4, U 0, U 1, U 2] ![V 3, V 4, V 0, V 1, V 2]
    (EdgeViewOfABipyramid.rename R.a3 σ (by decide)) (EdgeViewOfABipyramid.rename R.a4 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a0 σ (by decide)) (EdgeViewOfABipyramid.rename R.a1 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a2 σ (by decide)) (EdgeViewOfABipyramid.rename R.b3 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b4 σ (by decide)) (EdgeViewOfABipyramid.rename R.b0 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b1 σ (by decide)) (EdgeViewOfABipyramid.rename R.b2 σ (by decide)) ?_ ?_ ?_)
  · change det3 (x 5 - x 4) (x 6 - x 4) (x 0 - x 4) * det3 (x 5 - x 4) (x 6 - x 4) (x 1 - x 4) ≤ 0
    rw [pt 5 4, pt 6 4, pt 0 4, pt 1 4, det_view, det_view, ← hD]
    simp only [cp, ce, cg, Matrix.cons_val, mul_zero, zero_add]
    have h1 : 0 < N.J + N.c + N.k - 1 := by
      have := add_pos (mul_pos L.J0 (sub_pos.2 H1)) (mul_pos c0 (sub_pos.2 s01))
      linarith [L.e1]
    have h := mul_nonneg (sq_nonneg D) (mul_nonneg h1.le (show 0 ≤ 1 + N.d - N.i - N.f by linarith))
    linear_combination h
  · change det3 (x 5 - x 2) (x 6 - x 2) (x 1 - x 2) * det3 (x 5 - x 2) (x 6 - x 2) (x 0 - x 2) ≤ 0
    rw [pt 5 2, pt 6 2, pt 1 2, pt 0 2, det_view, det_view, ← hD]
    simp only [cp, ce, cg, Matrix.cons_val, mul_zero, zero_add]
    have hA : N.b * (N.J + N.k - 1) + N.c * (1 + N.m - N.a) ≤ 0 := by linarith
    have hB : 0 ≤ N.b * (N.i + N.f - 1) - N.d * (1 + N.m - N.a) := by linarith [L.L0]
    have h := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (div_nonneg (sq_nonneg D) (sq_nonneg N.a)) hB) hA
    refine le_of_eq_of_le ?_ h
    field_simp
    ring
  · rintro ⟨⟨u, hu⟩, -⟩
    have inj : Function.Injective (![0, 5, 2, 6] : Fin 4 → Fin 7) := by decide
    obtain ⟨s, hs⟩ := EdgeRow.exists_sign (k := 3) (by norm_num) inj hu
    -- the view in the basis of the three edges
    have cramer : D • u = view x (det3 u (x 4 - x 3) (x 6 - x 3)) (det3 (x 5 - x 3) u (x 6 - x 3)) (det3 (x 5 - x 3) (x 4 - x 3) u) := by
      rw [hD]; unfold view; ext j; fin_cases j <;> simp [det3] <;> ring
    obtain ⟨u1, u2, u3, eu⟩ : ∃ u1 u2 u3, u = view x u1 u2 u3 := by
      refine ⟨det3 u (x 4 - x 3) (x 6 - x 3) / D, det3 (x 5 - x 3) u (x 6 - x 3) / D, det3 (x 5 - x 3) (x 4 - x 3) u / D, ?_⟩
      have e : ∀ p q r : ℝ, view x (p / D) (q / D) (r / D) = D⁻¹ • view x p q r := fun p q r => by unfold view; module
      rw [e, ← cramer, inv_smul_smul₀ D0]
    obtain ⟨X, hX⟩ : ∃ X, X = s * D * u1 := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = s * D * u2 := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = s * D * u3 := ⟨_, rfl⟩
    have h1 := hs 0 1 (by decide) (by decide)
    have h2 := hs 0 4 (by decide) (by decide)
    have h3 := hs 3 1 (by decide) (by decide)
    have h4 := hs 3 4 (by decide) (by decide)
    have h5 := hs 2 3 (by decide) (by decide)
    change 0 < s * det3 (x 5 - x 3) (x 4 - x 3) u at h1
    change 0 < s * det3 (x 5 - x 3) (x 2 - x 3) u at h2
    change 0 < s * det3 (x 3 - x 6) (x 4 - x 6) u at h3
    change 0 < s * det3 (x 3 - x 6) (x 2 - x 6) u at h4
    change 0 < s * det3 (x 6 - x 0) (x 1 - x 0) u at h5
    rw [eu, pt 5 3, pt 4 3, det_view, ← hD] at h1
    rw [eu, pt 5 3, pt 2 3, det_view, ← hD] at h2
    rw [eu, pt 3 6, pt 4 6, det_view, ← hD] at h3
    rw [eu, pt 3 6, pt 2 6, det_view, ← hD] at h4
    rw [eu, pt 6 0, pt 1 0, det_view, ← hD] at h5
    simp only [cp, ce, cg, Matrix.cons_val, mul_zero, zero_add] at h1 h2 h3 h4 h5
    have z0 : 0 < Z := by rw [hZ]; linear_combination h1
    have q2 : 0 < -(N.b * Z + N.m * Y) := by
      refine pos_of_mul_pos_right (a := N.a⁻¹) ?_ (inv_pos.2 a0).le
      rw [hY, hZ]; refine h2.trans_eq ?_; field_simp; ring
    have x0 : 0 < X := by rw [hX]; linear_combination h3
    have q4 : 0 < -(N.b * X + Y) := by
      refine pos_of_mul_pos_right (a := N.a⁻¹) ?_ (inv_pos.2 a0).le
      rw [hX, hY]; refine h4.trans_eq ?_; field_simp; ring
    have q5 : 0 < N.H * X + N.s0 * Y + Z := by
      have M0 : 0 < N.J * N.d + N.i * N.c := add_pos (mul_pos L.J0 L.d0) (mul_pos L.i0 c0)
      refine pos_of_mul_pos_right (a := N.J * N.d + N.i * N.c) ?_ M0.le
      have e1 : N.d * (1 - N.k) + N.c * (1 - N.f) = N.H * (N.J * N.d + N.i * N.c) := by
        linear_combination -N.d * L.e1 - N.c * L.e2
      have e2 : N.i * (1 - N.k) - N.J * (1 - N.f) = N.s0 * (N.J * N.d + N.i * N.c) := by
        linear_combination -N.i * L.e1 + N.J * L.e2
      have e : (N.J * N.d + N.i * N.c) * (N.H * X + N.s0 * Y + Z)
          = (N.d * (1 - N.k) + N.c * (1 - N.f)) * X + (N.i * (1 - N.k) - N.J * (1 - N.f)) * Y + (N.J * N.d + N.i * N.c) * Z := by
        rw [e1, e2]; ring
      rw [e, hX, hY, hZ]; linear_combination h5
    have Y0 : Y < 0 := by
      have := mul_pos b0 x0
      linarith
    have l1 := mul_le_mul_of_nonneg_left (show N.b * X ≤ -Y by linarith) H0
    have l2 := mul_le_mul_of_nonneg_right (show N.H ≤ N.b * N.s0 - N.m by linarith) (show 0 ≤ -Y by linarith)
    have l3 := mul_pos b0 q5
    linarith

/-! ## The height test at a short edge, at the tie -/

/-- **`x b (1 - k) ≤ H (b - m) (b J + c)`** for `m = a`, `f = 1`, with `x = b s0 - m`. -/
theorem tie_height_test {b m i d J c k H s0 s1 : ℝ} (b0 : 0 < b) (i0 : 0 < i) (d0 : 0 < d) (c0 : 0 < c) (iJ : i < J) (J1 : J < 1)
    (H0 : 0 < H) (H1 : H < 1) (s00 : 0 < s0) (s01 : s0 < 1) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + 1 = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * 1 - (1 - i) * k) (mb : b * s1 < m)
    (T : J * (1 - d) ≤ (1 - i) * (1 - c - k)) (x0 : 0 < b * s0 - m) :
    (b * s0 - m) * (b * (1 - k)) ≤ H * (b - m) * (b * J + c) := by
  have J0 : 0 < J := i0.trans iJ
  have i1 : i < 1 := iJ.trans J1
  have ek : k = 1 - J * H - c * s0 := by linarith
  have ds : d * s0 = i * H := by linarith
  have h1 : (s0 - s1) * (c * (1 - i) + d * (1 - J)) = (J - i) * (1 - H) := by
    linear_combination -es + (1 - J) * ds + (1 - i) * e1
  have h2 : (b * s0 - m) * (c * (1 - i) + d * (1 - J)) < b * ((J - i) * (1 - H)) := by
    have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1))
    have := mul_lt_mul_of_pos_right (show b * s0 - m < b * (s0 - s1) by linarith) D0
    rwa [mul_assoc b, h1] at this
  have h3 : (b * s0 - m) * c < b * J * (1 - H) := by
    refine lt_of_mul_lt_mul_right (a := 1 - i) ?_ (sub_pos.2 i1).le
    have p := mul_nonneg x0.le (mul_pos d0 (sub_pos.2 J1)).le
    have q := mul_nonneg b0.le (mul_nonneg (mul_pos i0 (sub_pos.2 J1)).le (sub_pos.2 H1).le)
    linarith
  have h4 : 1 - H ≤ d * (1 - s0) := by
    have p := mul_nonneg (sub_pos.2 i1).le (mul_nonneg c0.le (sub_pos.2 s01).le)
    have q : J * (1 - H) ≤ J * (d - i * H) := by rw [ek] at T; linarith
    have := le_of_mul_le_mul_left q J0
    linarith
  have h5 : s0 * (1 - H) ≤ H * (1 - s0) := by
    have p := mul_le_mul_of_nonneg_left h4 s00.le
    have q := mul_le_mul_of_nonneg_right i1.le (mul_nonneg H0.le (sub_pos.2 s01).le)
    have e : s0 * (d * (1 - s0)) = i * (H * (1 - s0)) := by linear_combination (1 - s0) * ds
    linarith
  have key : (b * s0 - m) * c * (b * s0 - H) ≤ H * b * (1 - s0) * (b * J + c) := by
    have r : 0 ≤ H * b * (1 - s0) := mul_nonneg (mul_pos H0 b0).le (sub_pos.2 s01).le
    have r' := mul_nonneg r (show 0 ≤ b * J + c from (add_pos (mul_pos b0 J0) c0).le)
    rcases le_or_gt (b * s0) H with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos x0 c0).le (sub_nonpos.2 h)).trans r'
    have p1 := mul_le_mul_of_nonneg_right h3.le (sub_pos.2 h).le
    have p2 := mul_le_mul_of_nonneg_left (show b * s0 - H ≤ b * s0 by linarith) (mul_nonneg (mul_pos b0 J0).le (sub_pos.2 H1).le)
    have p3 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_pos b0 J0).le b0.le)
    have p4 := mul_nonneg r c0.le
    linarith
  have e : H * (b - m) * (b * J + c) - (b * s0 - m) * (b * (1 - k))
      = H * b * (1 - s0) * (b * J + c) - (b * s0 - m) * c * (b * s0 - H) := by rw [ek]; ring
  linarith

/-- **`m = a`, `f = 1`, `m < b s0 < H + m`.** The height test at a short edge, numbering `B A E D C Q P`. -/
theorem isLocallyRupert_of_tie_below (R : N.Ring x U V) (L : N.Label) (eq : N.m = N.a) (f1 : N.f = 1) (ck : N.c + N.k < 1)
    (K : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0) (T : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k))
    (r : N.m < N.b * N.s0) (S0 : N.b * N.s0 < N.H + N.m) : Loc x := by
  have am : N.m ≤ N.a := eq.le
  have sum := sum_of_T R L T
  have n : N.b * (1 - N.f) ≤ N.d * (N.a - N.m) := by rw [f1, eq, sub_self, sub_self, mul_zero, mul_zero]
  have fim : N.f < N.i * N.m := by
    have i1 : N.i < 1 := L.iJ.trans L.J1
    have h : N.d * (1 - N.i) < N.d * (N.i * (N.m - 1)) := by
      have p := mul_lt_mul_of_pos_right L.di (sub_pos.2 i1)
      have q := mul_le_mul_of_nonneg_left (sub_nonpos.1 K) L.i0.le
      rw [← eq] at q
      linarith
    have := lt_of_mul_lt_mul_left h L.d0.le
    linarith
  have La := wall_pos (apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck).le L.H1 (s0_lt_one_of_faces R L) ck L.e1 L.e2 T
  have test0 : (N.b * N.s0 - N.m) * (N.b * (1 - N.k)) ≤ N.H * (N.b - N.m) * (N.b * N.J + N.c) := by
    have e2 := L.e2
    have es := L.es
    rw [f1] at e2 es
    rw [f1] at T
    exact tie_height_test L.b0 L.i0 L.d0 L.c0 L.iJ L.J1 (apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck) L.H1 (L.s10.trans L.s01) (s0_lt_one_of_faces R L) L.e1 e2 es L.mb T
      (sub_pos.2 r)
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have d0 := L.d0
  have c0 := L.c0
  have k0 := L.k0
  have J0 := L.J0
  have H0 := apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck
  have H1 := L.H1
  have s01 := s0_lt_one_of_faces R L
  have a1 : 1 < N.a := by
    have := lt_of_lt_of_le (mul_pos b0 (sub_pos.2 L.i1)) (sub_nonpos.1 K)
    exact sub_pos.1 (pos_of_mul_pos_right this d0.le)
  have V0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  obtain ⟨hij, hJ1⟩ := other_bounds L H0 r S0
  have i0' : 0 < N.k + N.c * N.m / N.b := by positivity
  have c'0 : 0 < N.d * N.a / N.b := by positivity
  have d'0 : 0 < N.c * N.a / N.b := by positivity
  have J'0 : 0 < N.f - N.d * N.m / N.b := i0'.trans hij
  obtain ⟨s, hs'⟩ : ∃ s, N.a * N.H * s = N.H + N.m - N.b * N.s0 := ⟨_, mul_div_cancel₀ _ (mul_pos a0 H0).ne'⟩
  have s0 : 0 < s := by
    refine pos_of_mul_pos_right (a := N.a * N.H) ?_ (mul_pos a0 H0).le
    rw [hs']; linarith
  have X1 : N.b - N.b * N.k - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e1
  -- `S0 < m`
  have Sm : N.H + N.m - N.b * N.s0 < N.m := by
    by_contra! h
    have e : N.b * (1 - N.k) - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination X1
    have p := mul_pos (mul_pos b0 J0) H0
    have q := mul_pos c0 (sub_pos.2 r)
    have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ N.b * (1 - N.k) - N.c * N.m by linarith)
    have h2 := mul_lt_mul_of_pos_left (show N.c * (N.b * N.s0 - N.m) < N.b * (1 - N.k) - N.c * N.m by linarith) m0
    have h3 := mul_le_mul_of_nonneg_left (show N.b * N.s0 - N.m ≤ N.H by linarith) (mul_pos m0 c0).le
    linarith
  have es' : s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b))) =
      (1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b) := by
    have X2 : N.b - N.b * N.f + N.d * N.m = N.b * N.i * N.H - N.d * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e2
    refine mul_left_cancel₀ (mul_pos (mul_pos b0 b0) H0).ne' ?_
    have e : N.b * N.b * N.H * (s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b)))) =
        N.a * N.H * s * (N.d * (N.b - N.b * N.k - N.c * N.m) + N.c * (N.b - N.b * N.f + N.d * N.m)) := by field_simp; ring
    have e' : N.b * N.b * N.H * ((1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b)) =
        N.H * ((N.b - N.b * N.f + N.d * N.m) * (N.J * N.b + N.c) - (N.b - N.b * N.k - N.c * N.m) * (N.i * N.b - N.d)) := by field_simp; ring
    rw [e, e', hs', X1, X2]; ring
  have bs' : N.a / N.m * s < 1 / N.m := by
    refine lt_of_mul_lt_mul_left (a := N.m * N.H) ?_ (mul_pos m0 H0).le
    have e : N.m * N.H * (N.a / N.m * s) = N.a * N.H * s := by field_simp
    have e' : N.m * N.H * (1 / N.m) = N.H := by field_simp
    rw [e, e', hs']; linarith
  have b1' : 1 ≤ N.a / N.m := (one_le_div m0).2 am
  have Jc' : 1 ≤ N.f - N.d * N.m / N.b + N.d * N.a / N.b := by
    have e : N.f - N.d * N.m / N.b + N.d * N.a / N.b = 1 + (N.d * (N.a - N.m) - N.b * (1 - N.f)) / N.b := by field_simp; ring
    rw [e]; exact le_add_of_nonneg_right (div_nonneg (by linarith) b0.le)
  have K' : N.c * N.a / N.b * (N.b / N.m - 1) < N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) := by
    refine sub_pos.1 ?_
    have e : N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.b / N.m - 1) = N.a * (1 - N.c - N.k) / N.m := by field_simp; ring
    rw [e]; exact div_pos (mul_pos a0 (by linarith)) m0
  have Jm' : (N.f - N.d * N.m / N.b) * (1 / N.m) < N.i - N.d / N.b := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (N.i - N.d / N.b) = N.m * (N.i * N.b - N.d) := by field_simp
    have e' : N.b * N.m * ((N.f - N.d * N.m / N.b) * (1 / N.m)) = N.f * N.b - N.d * N.m := by field_simp
    rw [e, e']
    linarith [mul_lt_mul_of_pos_left fim b0]
  have T' : (1 - (N.k + N.c * N.m / N.b)) * (1 - N.d * N.a / N.b - (N.i - N.d / N.b)) <
      (N.f - N.d * N.m / N.b) * (N.J + N.c / N.b - N.c * N.a / N.b) := by
    have La' : 0 ≤ N.d * (1 - N.k) - N.c * N.f := by
      have e : N.d * (1 - N.k) - N.c * N.f = N.H * (N.J * N.d + N.i * N.c) - N.c := by
        linear_combination -N.d * L.e1 - N.c * L.e2
      rw [e]; exact La.le
    have M0 : N.c < N.J * N.d + N.i * N.c := by
      have h1 := mul_lt_of_lt_one_left (add_pos (mul_pos L.J0 L.d0) (mul_pos L.i0 L.c0)) H1
      have h2 : 0 ≤ N.H * (N.J * N.d + N.i * N.c) - N.c := La.le
      linarith
    have q : 0 < N.b * N.J * (1 - N.H) + (N.b * N.s0 - N.m) * (N.J * N.d + N.i * N.c - N.c) :=
      add_pos (mul_pos (mul_pos b0 L.J0) (sub_pos.2 H1)) (mul_pos (sub_pos.2 r) (sub_pos.2 M0))
    have id : (N.b * N.f - N.d * N.m) * (N.b * N.J - N.c * (N.a - 1)) - (N.b * (1 - N.k) - N.c * N.m) * (N.b * (1 - N.i) - N.d * (N.a - 1))
        = N.b * ((N.a - 1) * (N.d * (1 - N.k) - N.c * N.f) + (N.b * N.J * (1 - N.H) + (N.b * N.s0 - N.m) * (N.J * N.d + N.i * N.c - N.c))) := by
      have hf : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith [L.e2]
      have hk : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith [L.e1]
      rw [hf, hk]; ring
    have h := mul_pos b0 (add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 a1).le La') q)
    rw [← id] at h
    refine lt_of_mul_lt_mul_left (a := N.b * N.b) ?_ (mul_pos b0 b0).le
    have e : N.b * N.b * ((1 - (N.k + N.c * N.m / N.b)) * (1 - N.d * N.a / N.b - (N.i - N.d / N.b)))
        = (N.b * (1 - N.k) - N.c * N.m) * (N.b * (1 - N.i) - N.d * (N.a - 1)) := by field_simp; ring
    have e' : N.b * N.b * ((N.f - N.d * N.m / N.b) * (N.J + N.c / N.b - N.c * N.a / N.b))
        = (N.b * N.f - N.d * N.m) * (N.b * N.J - N.c * (N.a - 1)) := by field_simp; ring
    rw [e, e']; linarith
  have R' : (1 - (N.k + N.c * N.m / N.b)) * (1 / N.H) = N.J + N.c / N.b - N.c * N.a / N.b * s := by
    refine mul_left_cancel₀ (mul_pos b0 H0).ne' ?_
    have e : N.b * N.H * ((1 - (N.k + N.c * N.m / N.b)) * (1 / N.H)) = N.b - N.b * N.k - N.c * N.m := by field_simp; ring
    have e' : N.b * N.H * (N.J + N.c / N.b - N.c * N.a / N.b * s) = N.H * (N.J * N.b + N.c) - N.c * (N.a * N.H * s) := by field_simp
    rw [e, e', hs', X1]; ring
  -- the condition on the face `016`
  have last : N.a / N.m * (N.f - N.d * N.m / N.b + N.d * N.a / N.b + (N.k + N.c * N.m / N.b) * 0 + (N.i - N.d / N.b) - 1) <
      N.d * N.a / N.b * (N.b / N.m - 1 + N.a / N.m - 1 / N.m) := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (N.a / N.m * (N.f - N.d * N.m / N.b + N.d * N.a / N.b + (N.k + N.c * N.m / N.b) * 0 + (N.i - N.d / N.b) - 1))
        = N.a * (N.b * (N.f + N.i - 1) + N.d * (N.a - N.m - 1)) := by field_simp; ring
    have e' : N.b * N.m * (N.d * N.a / N.b * (N.b / N.m - 1 + N.a / N.m - 1 / N.m)) = N.a * (N.d * (N.b - N.m + N.a - 1)) := by
      field_simp
    rw [e, e']
    refine mul_lt_mul_of_pos_left ?_ a0
    have := mul_lt_mul_of_pos_left (show N.f + N.i - 1 < N.d by linarith) b0
    linarith
  rw [mul_zero, add_zero] at last
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  obtain ⟨v1, v2, v3⟩ := other_numbering (N := N) m0.ne' b0.ne' R.hm R.hA R.hB
  have F0 := EdgeViewOfABipyramid.rename R.b0 σ (t' := {0, 1, 5}) (by decide)
  have F1 := EdgeViewOfABipyramid.rename R.b4 σ (t' := {1, 2, 5}) (by decide)
  have F2 := EdgeViewOfABipyramid.rename R.b3 σ (t' := {2, 3, 5}) (by decide)
  have F3 := EdgeViewOfABipyramid.rename R.b2 σ (t' := {3, 4, 5}) (by decide)
  have F4 := EdgeViewOfABipyramid.rename R.b1 σ (t' := {0, 4, 5}) (by decide)
  have G0 := EdgeViewOfABipyramid.rename R.a0 σ (t' := {0, 1, 6}) (by decide)
  have G1 := EdgeViewOfABipyramid.rename R.a4 σ (t' := {1, 2, 6}) (by decide)
  have G2 := EdgeViewOfABipyramid.rename R.a3 σ (t' := {2, 3, 6}) (by decide)
  have G3 := EdgeViewOfABipyramid.rename R.a2 σ (t' := {3, 4, 6}) (by decide)
  have G4 := EdgeViewOfABipyramid.rename R.a1 σ (t' := {0, 4, 6}) (by decide)
  refine Loc.of_comp hσ ?_
  have test : (1 / N.m - N.a / N.m * s) * (1 - (N.k + N.c * N.m / N.b) + N.c * N.a / N.b) ≤ (N.b / N.m - 1) * (N.J + N.c / N.b) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos m0 H0) b0)
    have e : N.m * N.H * N.b * ((1 / N.m - N.a / N.m * s) * (1 - (N.k + N.c * N.m / N.b) + N.c * N.a / N.b))
        = (N.H - N.a * N.H * s) * (N.b - N.b * N.k - N.c * N.m + N.c * N.a) := by field_simp; ring
    have e' : N.m * N.H * N.b * ((N.b / N.m - 1) * (N.J + N.c / N.b)) = N.H * (N.b - N.m) * (N.b * N.J + N.c) := by
      field_simp
    have e'' : N.H - N.a * N.H * s = N.b * N.s0 - N.m := by rw [hs']; ring
    have e3 : N.b - N.b * N.k - N.c * N.m + N.c * N.a = N.b * (1 - N.k) := by rw [← eq]; ring
    rw [e, e', e'', e3]
    exact test0
  refine bipyramidWithAHeightTestAtAShortEdgeIsLocallyRupert (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1] ![U 0, U 4, U 3, U 2, U 1]
    (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b)
    (N.i - N.d / N.b) s (1 / N.H) F0 F1 F2 F3 F4 G0 G1 G2 G3 G4 v1 v2 v3 c'0 d'0 hij hJ1 es' R' s0 bs' ?_ Jm' Jc' ?_ K' last T' test
  · refine le_of_mul_le_mul_left ?_ (mul_pos m0 H0)
    have e : N.m * N.H * (N.a / N.m * s) = N.a * N.H * s := by field_simp
    have e' : N.m * N.H * (1 / N.H) = N.m := by field_simp
    rw [e, e', hs']; exact Sm.le
  · have e : N.a / N.m * (N.f - N.d * N.m / N.b) + N.d * N.a / N.b = N.a * N.f / N.m := by field_simp; ring
    rw [e, ← eq, mul_div_cancel_left₀ _ m0.ne', f1]

end MinimalityExtra.PentagonalBipyramid
