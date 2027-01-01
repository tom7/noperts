module

public import MinimalityExtra.PentagonalBipyramid.PositiveSecondHeightSideConditions
public import MinimalityExtra.PentagonalBipyramid.PositiveSecondHeightOutlines
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# A narrow vertex with the letter of the face `126` positive

A bipyramid over a pentagon with a narrow vertex, two hidden faces, `0 < H`, `1 ≤ c + k` and `0 < b (1 - f) + d (m - a)` is locally Rupert. The numbers of
the solid satisfy the hypotheses `ScalarNumbers` of the inequality in `PositiveSecondHeightInequality`. The other sign is `NonpositiveSecondHeight`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

noncomputable section

namespace MinimalityExtra.PositiveSecondHeight

open StoppedWall SweepThroughAFace PentagonalBipyramid PositiveSecondHeightInequality

variable {x : Fin 7 → ℝ³} {a b m i d f J c k H s0 s1 R : ℝ}

/-- **Beyond.** If the scalar condition on the corner fails, a point just inside the corner `X = 1 + F Z`, `Z = m / b` is a view beyond the bound. -/
private theorem beyond_of_not (L : (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).Label) (P : Hyps a b m i d f J c k H s0)
    (hR : (1 - i) * R = f - d * s1)
    (no : (1 + m - b * s1) * (c * (a - 1 - m) + b * (1 - J - k)) ≤ b * (1 - J) * (R - 1) * (b - m * ((1 - J - c) / k) - 1)) :
    (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).Beyond := by
  have a0 : 0 < a := L.a0
  have b0 : 0 < b := L.b0
  have m0 : 0 < m := L.m0
  have i0 : 0 < i := L.i0
  have c0 : 0 < c := L.c0
  have k0 : 0 < k := L.k0
  have J1 : J < 1 := L.J1
  have J0 : 0 < J := L.i0.trans L.iJ
  have i1 : i < 1 := L.iJ.trans J1
  have R1 : 1 - J < c * s1 + k := L.R1
  have es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := L.es
  have er : (1 - J) * (R - 1) = c * s1 - (1 - J - k) := by
    have h : (1 - i) * ((1 - J) * (R - 1) - (c * s1 - (1 - J - k))) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 i1).ne')
  obtain ⟨T, hT⟩ : ∃ T, T = b - m * ((1 - J - c) / k) := ⟨_, rfl⟩
  rw [← hT] at no
  obtain ⟨F, hF⟩ : ∃ F, F = (J + c - 1) / k := ⟨_, rfl⟩
  have eF : F * k = J + c - 1 := by rw [hF]; exact div_mul_cancel₀ _ k0.ne'
  have eTF : T = b + m * F := by rw [hT, hF]; ring
  have T1 : 1 < T := by
    have h : T * k = b * k - m * (1 - J - c) := by rw [hT]; have := k0.ne'; field_simp
    have h2 : 1 * k < T * k := by linarith [P.front]
    exact lt_of_mul_lt_mul_right h2 k0.le
  have F1 : 0 < F + 1 := by
    have h : 0 * k < (F + 1) * k := by linarith [P.ck]
    exact lt_of_mul_lt_mul_right h k0.le
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 L.L0).ne'⟩
  obtain ⟨M, hM⟩ : ∃ M, M * (i * b - d) = b * (1 - f) + d * (m - a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 L.di).ne'⟩
  have M0 : 0 < M := by
    have h : 0 < M * (i * b - d) := by rw [hM]; linarith [P.Np]
    exact pos_of_mul_pos_left h (sub_pos.2 L.di).le
  -- the point
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun δ => T / b + (F - 1) / 2 * δ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun δ => m / b + δ := ⟨_, rfl⟩
  have cX : Continuous X := by rw [hX]; fun_prop
  have cZ : Continuous Z := by rw [hZ]; fun_prop
  have X0 : X 0 = T / b := by rw [hX]; simp
  have Z0 : Z 0 = m / b := by rw [hZ]; simp
  have ev : ∀ g h : ℝ → ℝ, Continuous g → Continuous h → g 0 < h 0 → ∀ᶠ δ in 𝓝[>] (0:ℝ), g δ < h δ :=
    fun g h cg ch l => (cg.continuousAt.eventually_lt ch.continuousAt l).filter_mono nhdsWithin_le_nhds
  have bm : 0 < b⁻¹ := inv_pos.2 b0
  have e1 := ev (fun _ => 1) (fun δ => b * X δ) continuous_const (by fun_prop)
    (by rw [X0, mul_div_cancel₀ _ b0.ne']; exact T1)
  have e2 := ev (fun _ => s0) (fun δ => H * X δ + Z δ) continuous_const (by fun_prop) (by
    rw [X0, Z0]
    have e : H * (T / b) + m / b = (H * T + m) / b := by ring
    rw [e, lt_div_iff₀ b0]
    have h1 := mul_lt_mul_of_pos_left T1 P.H0
    linarith [P.S0])
  have e3 := ev (fun _ => (m * G + 1 - a) / b) (fun δ => X δ + G * Z δ) continuous_const (by fun_prop) (by
    rw [X0, Z0]
    have e : T / b + G * (m / b) = (T + m * G) / b := by ring
    rw [e]; exact div_lt_div_of_pos_right (by linarith) b0)
  have e4 := ev (fun _ => (M + m - a) / b) (fun δ => M * X δ + Z δ) continuous_const (by fun_prop) (by
    rw [X0, Z0]
    have e : M * (T / b) + m / b = (M * T + m) / b := by ring
    rw [e]
    have h1 := mul_lt_mul_of_pos_left T1 M0
    exact div_lt_div_of_pos_right (by linarith) b0)
  have e5 := ev (fun δ => (1 - c - k) * X δ + J * Z δ) (fun _ => J) (by fun_prop) continuous_const (by
    rw [X0, Z0]
    have e : (1 - c - k) * (T / b) + J * (m / b) = ((1 - c - k) * T + J * m) / b := by ring
    rw [e, div_lt_iff₀ b0]
    have h1 := mul_le_mul_of_nonpos_left T1.le (show 1 - c - k ≤ 0 by linarith [P.ck])
    linarith [P.far])
  obtain ⟨δ, h1, h2, h3, h4, h5, hδ⟩ := (e1.and (e2.and (e3.and (e4.and (e5.and self_mem_nhdsWithin))))).exists
  have d0 : 0 < δ := hδ
  have bX : b * X δ = T + b * ((F - 1) / 2 * δ) := by rw [hX]; dsimp only; rw [mul_add, mul_div_cancel₀ _ b0.ne']
  have bZ : b * Z δ = m + b * δ := by rw [hZ]; dsimp only; rw [mul_add, mul_div_cancel₀ _ b0.ne']
  refine ⟨?_, P.front.le, P.far.le, P.S0, G, M, X δ, Z δ, hG, hM, h1, ?_, h2, h3, h4, ?_, h5, ?_⟩
  · change b * (J + k - 1) < c * (a - 1 - m)
    linarith [P.del]
  · change m < b * Z δ
    rw [bZ]; linarith [mul_pos b0 d0]
  · change k * X δ + (1 - J - c) * Z δ < k
    have e : k * X δ + (1 - J - c) * Z δ = k * (X δ - F * Z δ) := by linear_combination (Z δ) * eF
    have e' : X δ - F * Z δ = 1 - (F + 1) / 2 * δ := by
      have h : b * (X δ - F * Z δ) = b * (1 - (F + 1) / 2 * δ) := by
        linear_combination bX - F * bZ + eTF
      exact mul_left_cancel₀ b0.ne' h
    rw [e, e']
    have := mul_pos k0 (mul_pos F1 d0)
    linarith
  · change ((1 + m) / b - s1) * ((a - 1 - m) / b + (1 - J - k) / c) < (X δ + Z δ - (1 + m) / b) * (s1 - (1 - J - k) / c)
    have l1 : s1 - (1 - J - k) / c = (1 - J) * (R - 1) / c := by rw [er]; field_simp
    have l0 : 0 < s1 - (1 - J - k) / c := by
      rw [sub_pos, div_lt_iff₀ c0]; linarith
    have lhs : ((1 + m) / b - s1) * ((a - 1 - m) / b + (1 - J - k) / c)
        = ((1 + m - b * s1) * (c * (a - 1 - m) + b * (1 - J - k))) / (b * b * c) := by field_simp
    have rhs : (T - 1) / b * (s1 - (1 - J - k) / c) = (b * (1 - J) * (R - 1) * (T - 1)) / (b * b * c) := by
      rw [l1]; field_simp
    have le : ((1 + m) / b - s1) * ((a - 1 - m) / b + (1 - J - k) / c) ≤ (T - 1) / b * (s1 - (1 - J - k) / c) := by
      rw [lhs, rhs]; exact div_le_div_of_nonneg_right no (mul_pos (mul_pos b0 b0) c0).le
    refine le.trans_lt (mul_lt_mul_of_pos_right ?_ l0)
    have h : (T - 1) + (1 + m) < b * (X δ + Z δ) := by
      have := mul_pos b0 (mul_pos F1 d0)
      linear_combination this / 2 + (-1 : ℝ) * bX + (-1 : ℝ) * bZ
    rw [lt_sub_iff_add_lt]
    have e : (T - 1) / b + (1 + m) / b = ((T - 1) + (1 + m)) / b := by ring
    rw [e, div_lt_iff₀ b0, mul_comm]; exact h

/-- **The case of the scalar inequality.** A number `th` for the five rows. -/
private theorem good_of (L : (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).Label) (P : Hyps a b m i d f J c k H s0) (mle : m ≤ b) (Jk : J + k < 1)
    (hR : (1 - i) * R = f - d * s1) (de : b * s1 < R) (high : (i * b - d) * (1 - H) ≤ (H + m - b * s0) * d) (S0p : b * s0 < H + m)
    (yes : b * (1 - J) * (R - 1) * (b - m * ((1 - J - c) / k) - 1) < (1 + m - b * s1) * (c * (a - 1 - m) + b * (1 - J - k))) :
    ∃ th, Good a b m J c k H s0 s1 R th := by
  have a0 : 0 < a := L.a0
  have b0 : 0 < b := L.b0
  have m0 : 0 < m := L.m0
  have i0 : 0 < i := L.i0
  have d0' : 0 < d := L.d0
  have c0 : 0 < c := L.c0
  have k0 : 0 < k := L.k0
  have J1 : J < 1 := L.J1
  have J0 : 0 < J := L.i0.trans L.iJ
  have i1 : i < 1 := L.iJ.trans J1
  have H0 := P.H0
  have H1 : H < 1 := L.H1
  have R1 : 1 - J < c * s1 + k := L.R1
  have es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := L.es
  have e1 : J * H + c * s0 + k = 1 := L.e1
  have e2 : i * H - d * s0 + f = 1 := L.e2
  have bs1m : b * s1 < m := L.mb
  have s10 : 0 < s1 := L.s10
  have er : (1 - J) * (R - 1) = c * s1 - (1 - J - k) := by
    have h : (1 - i) * ((1 - J) * (R - 1) - (c * s1 - (1 - J - k))) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 i1).ne')
  -- the letters
  obtain ⟨A, eA⟩ : ∃ A, A * J = 1 - J := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  obtain ⟨B, eB⟩ : ∃ B, B * (b * J) = c := ⟨_, div_mul_cancel₀ _ (mul_pos b0 J0).ne'⟩
  obtain ⟨K, eK⟩ : ∃ K, K * J = k := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  obtain ⟨C, eC⟩ : ∃ C, C * J = c + k - 1 + J := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  obtain ⟨l, el⟩ : ∃ l, l = R - 1 := ⟨_, rfl⟩
  obtain ⟨V, eV⟩ : ∃ V, V = B * (a - 1 - m) + (A - K) := ⟨_, rfl⟩
  obtain ⟨U, eU⟩ : ∃ U, U * d = B * b * (1 - i) := ⟨_, div_mul_cancel₀ _ d0'.ne'⟩
  obtain ⟨j, ej⟩ : ∃ j, j * d = B * b * i := ⟨_, div_mul_cancel₀ _ d0'.ne'⟩
  obtain ⟨n, en⟩ : ∃ n, n = B * m - (A - K) := ⟨_, rfl⟩
  have A0 : 0 < A := pos_of_mul_pos_left (eA ▸ sub_pos.2 J1) J0.le
  have B0 : 0 < B := pos_of_mul_pos_left (eB ▸ c0) (mul_pos b0 J0).le
  have K0 : 0 < K := pos_of_mul_pos_left (eK ▸ k0) J0.le
  have etJ : (A - K) * J = 1 - J - k := by linear_combination eA - eK
  have t0 : 0 < A - K := pos_of_mul_pos_left (etJ ▸ (by linarith)) J0.le
  have Bb : B * b = (A - K) + C := by
    have h : (B * b - ((A - K) + C)) * J = 0 := by linear_combination eB - etJ - eC
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right J0.ne')
  have l0 : 0 < l := by
    have h : 0 < (1 - J) * l := by rw [el, er]; linarith
    exact pos_of_mul_pos_right h (sub_pos.2 J1).le
  have Bbs : B * b * s1 = (A - K) + A * l := by
    have h : (B * b * s1 - ((A - K) + A * l)) * J = 0 := by
      rw [el]; linear_combination s1 * eB - etJ - (R - 1) * eA - er
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right J0.ne')
  have U0 : 0 < U := by
    have h : 0 < U * d := by rw [eU]; exact mul_pos (mul_pos B0 b0) (sub_pos.2 i1)
    exact pos_of_mul_pos_left h d0'.le
  have j0 : 0 < j := by
    have h : 0 < j * d := by rw [ej]; exact mul_pos (mul_pos B0 b0) i0
    exact pos_of_mul_pos_left h d0'.le
  have V0 : 0 < V := by
    have h : 0 < V * (b * J) := by
      have e : V * (b * J) = c * (a - 1 - m) + b * (1 - J - k) := by
        rw [eV]; linear_combination (a - 1 - m) * eB + b * etJ
      rw [e]; linarith [P.del]
    exact pos_of_mul_pos_left h (mul_pos b0 J0).le
  have C1 : 1 ≤ C := by
    have h : 1 * J ≤ C * J := by linarith [P.ck]
    exact le_of_mul_le_mul_right h J0
  have nAl : A * l < n := by
    have h := mul_lt_mul_of_pos_left bs1m B0
    rw [en]; linarith
  have n0 : 0 < n := lt_trans (mul_pos A0 l0) nAl
  have lR : 1 + l = R := by rw [el]; ring
  have R0 : 0 < R := by linarith
  have delta : A - K + K * l / (1 + l) < B := by
    have h := mul_lt_mul_of_pos_left de B0
    have e : (A - K + K * l / (1 + l)) * R = (A - K) + A * l := by
      rw [lR, add_mul, div_mul_cancel₀ _ R0.ne', el]; ring
    exact lt_of_mul_lt_mul_right (by rw [e, ← Bbs]; linarith) R0.le
  -- `h = 1 - H`
  have BBs0 : B * b * s0 = (A - K) + 1 - H := by
    have h : (B * b * s0 - ((A - K) + 1 - H)) * J = 0 := by linear_combination s0 * eB - etJ + e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right J0.ne')
  have lU : l * U = j * (1 - H) + ((1 - H) - A * l) := by
    have h : (l * U - (j * (1 - H) + ((1 - H) - A * l))) * d = 0 := by
      rw [el] at Bbs ⊢
      linear_combination (R - 1) * eU - (1 - H) * ej + (B * b) * hR + (B * b) * e2 + d * BBs0 - d * Bbs
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right d0'.ne')
  have hj : (1 + j) * (1 - H) = l * (A + U) := by linear_combination -lU
  have hh : l * (A + U) / (1 + j) = 1 - H := by
    rw [div_eq_iff (by linarith : (1:ℝ) + j ≠ 0), ← hj]; ring
  have es0 : n + B - (1 + B) * (1 - H) = B * (H + m - b * s0) := by rw [en]; linear_combination BBs0
  have ed0 : (1 + B) * (1 - H) - B + (A - K) = B * (b * s0 - H) := by linear_combination -BBs0
  have h0J : K < b * s0 - H := by
    have h : K * J < (b * s0 - H) * J := by rw [eK]; linarith [P.g]
    exact lt_of_mul_lt_mul_right h J0.le
  have S0 : 0 < H + m - b * s0 := by linarith
  have H6 : l * (A + U) ≤ n + B := by
    have h1 : (j - B) * (1 - H) ≤ B * (H + m - b * s0) := by
      have h : (j - B) * (1 - H) * d ≤ B * (H + m - b * s0) * d := by
        have h2 := mul_le_mul_of_nonneg_left high B0.le
        have e : (j - B) * (1 - H) * d = B * ((i * b - d) * (1 - H)) := by linear_combination (1 - H) * ej
        linarith
      exact le_of_mul_le_mul_right h d0'
    rw [← hj, ← es0] at *
    linarith
  have SN : ScalarNumbers A B K l V U j n C := by
    refine
      { A_pos := A0, B_pos := B0, K_pos := K0, l_pos := l0, V_pos := V0, U_pos := U0, j_pos := j0, n_pos := n0, one_le_C := C1,
        t_pos := t0, delta_pos := delta, h_lt_one := ?_, s_pos := ?_, d0_gt := ?_, H2 := ?_, H3 := ?_, H4 := ?_,
        H5a := nAl, H5b := ?_, H5c := ?_, H6 := H6, H7 := ?_, H8 := ?_ }
    · rw [hh]; linarith
    · rw [hh, es0]; exact mul_pos B0 S0
    · rw [hh, ed0]; exact mul_lt_mul_of_pos_left h0J B0
    · have h : A * j * (J * d) < U * (J * d) := by
        have e : A * j * (J * d) = (B * b) * ((1 - J) * i) := by linear_combination (j * d) * eA + (1 - J) * ej
        have e' : U * (J * d) = (B * b) * (J * (1 - i)) := by linear_combination J * eU
        rw [e, e']
        exact mul_lt_mul_of_pos_left (by linarith [L.iJ]) (mul_pos B0 b0)
      exact lt_of_mul_lt_mul_right h (mul_pos J0 d0').le
    · have eCl : (C + l) * J = J * R + (c + k - 1) := by rw [el]; linear_combination eC
      have h1 : (1 - i) * (C + l) ≤ d * (1 - s1) := by
        have h : J * ((1 - i) * (C + l)) ≤ J * (d * (1 - s1)) := by
          have e : J * ((1 - i) * (C + l)) = (1 - i) * (J * R + (c + k - 1)) := by linear_combination (1 - i) * eCl
          have T := P.tee
          rw [show f = (1 - i) * R + d * s1 by linarith] at T
          linarith
        exact le_of_mul_le_mul_left h J0
      have h2 : U * (C + l) ≤ B * b * (1 - s1) := by
        have h : U * (C + l) * d ≤ B * b * (1 - s1) * d := by
          have e : U * (C + l) * d = (B * b) * ((1 - i) * (C + l)) := by linear_combination (C + l) * eU
          have := mul_le_mul_of_nonneg_left h1 (mul_pos B0 b0).le
          linarith
        exact le_of_mul_le_mul_right h d0'
      linear_combination h2 + Bb - Bbs
    · have h : (B + V + l * (A + U)) * d < j * d := by
        have N0 := mul_lt_mul_of_pos_left (show d * (a - m) < b * (1 - f) by linarith [P.Np]) B0
        have jH : B * (a - m) + B * b * s0 < j * H := by
          have h : (B * (a - m) + B * b * s0) * d < j * H * d := by
            have e : j * H * d = B * b * (i * H) := by linear_combination H * ej
            rw [e, show i * H = 1 - f + d * s0 by linarith]
            linarith
          exact lt_of_mul_lt_mul_right h d0'.le
        have h2 : B + V + l * (A + U) < j := by
          rw [← hj, eV]; linear_combination jH - BBs0
        exact mul_lt_mul_of_pos_right h2 d0'
      exact lt_of_mul_lt_mul_right h d0'.le
    · have h : n * d < (U + l * (A + U)) * d := by
        have h1 := mul_lt_mul_of_pos_left L.L0 B0
        have e : (U + l * (A + U)) * d = (B * b) * ((1 - i) * R) + (A * l) * d := by
          rw [el]; linear_combination R * eU
        have e' : (B * b) * ((1 - i) * R) = B * (b * f) - (B * b * s1) * d := by rw [hR]; ring
        rw [e, e', Bbs, en]
        change B * (d * m) < B * (b * f) at h1
        linarith
      exact lt_of_mul_lt_mul_right h d0'.le
    · have := mul_le_mul_of_nonneg_left mle B0.le
      rw [en]; linarith
    · have h : U * d ≤ (n + V) * d := by
        have h1 := mul_le_mul_of_nonneg_left (show b * (1 - i) ≤ d * (a - 1) by linarith [P.K]) B0.le
        have e : (n + V) * d = B * (d * (a - 1)) := by rw [en, eV]; ring
        rw [e, eU]; linarith
      exact le_of_mul_le_mul_right h d0'
    · have eT : B * (b - m * ((1 - J - c) / k)) = C * (n + (A - K)) / K + C - n := by
        have h : (B * (b - m * ((1 - J - c) / k)) - (C - n)) * K = C * (n + (A - K)) := by
          have eq : (1 - J - c) / k * k = 1 - J - c := div_mul_cancel₀ _ k0.ne'
          have h2 : (1 - J - c) / k * K = K - C := by
            have h3 : ((1 - J - c) / k * K - (K - C)) * J = 0 := by
              linear_combination ((1 - J - c) / k) * eK + eq + eC - eK
            exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right J0.ne')
          rw [en]; linear_combination K * Bb - (B * m) * h2
        rw [← h, mul_div_cancel_right₀ _ K0.ne']; ring
      rw [← eT]
      have h : (A * l * (B * (b - m * ((1 - J - c) / k)) - B + V)) * (b * J) < ((n + B) * V) * (b * J) := by
        have eVb : V * (b * J) = c * (a - 1 - m) + b * (1 - J - k) := by
          rw [eV]; linear_combination (a - 1 - m) * eB + b * etJ
        have enB : n + B = B * (1 + m - b * s1) + A * l := by rw [en]; linear_combination Bbs
        have eAl : A * l * J = (1 - J) * (R - 1) := by rw [el]; linear_combination (R - 1) * eA
        have h1 := mul_lt_mul_of_pos_left yes B0
        have e : (A * l * (B * (b - m * ((1 - J - c) / k)) - B + V)) * (b * J)
            = B * (b * (1 - J) * (R - 1) * (b - m * ((1 - J - c) / k) - 1)) + (A * l) * (V * (b * J)) := by
          linear_combination (B * b * (b - m * ((1 - J - c) / k) - 1)) * eAl
        have e' : ((n + B) * V) * (b * J) = B * ((1 + m - b * s1) * (V * (b * J))) + (A * l) * (V * (b * J)) := by
          rw [enB]; ring
        rw [e, e', eVb]; linarith
      exact lt_of_mul_lt_mul_right h (mul_pos b0 J0).le
  -- the number `th = (b / c) Z`
  obtain ⟨Z0', Zbr, ZN⟩ := SN.sides
  have Zc := SN.claim
  simp only [hh, ed0, es0] at Z0' Zbr ZN Zc
  obtain ⟨t, ht⟩ : ∃ t, t = A - K := ⟨_, rfl⟩
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = B * (b * s0 - H) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = B * (H + m - b * s0) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * (n + t) / K + C - n := ⟨_, rfl⟩
  rw [← ht] at Z0' Zbr ZN Zc
  rw [← hd0, ← hs] at Z0' Zbr ZN Zc
  rw [← hQ] at Zbr ZN Zc
  obtain ⟨p, hp⟩ : ∃ p, p = K * l / (1 + l) := ⟨_, rfl⟩
  rw [← hp] at Zc
  obtain ⟨Zm, hZm⟩ : ∃ Zm, Zm = min 1 (s / (1 + t - d0)) := ⟨_, rfl⟩
  rw [← hZm] at Z0' Zbr ZN Zc
  have s0' : 0 < s := by rw [hs]; exact mul_pos B0 S0
  have std : s + d0 = n + t := by rw [hs, hd0, ht, en]; ring
  have den : 0 < 1 + t - d0 := by
    have e : 1 + t - d0 = (1 + B) * H := by rw [ht, hd0]; linear_combination (-1 : ℝ) * BBs0
    rw [e]; exact mul_pos (by linarith) H0
  -- a `Z` with `c th < b` if `n ≤ 1`
  obtain ⟨Z, Z00, Z1, Zs, strict, br0, N0, cl0⟩ : ∃ Z : ℝ, 0 < Z ∧ Z ≤ 1 ∧ Z * (1 + t - d0) ≤ s ∧ (Z < 1 ∨ 1 < n) ∧
      0 < Z * ((1 + B) * Q - B) - B ^ 2 ∧ 0 < (n + t) * (n + V - Z) + (1 + t) * Z * (Q - B) + B * (1 - Z) * (s - d0) ∧
      0 < Z * (Q * ((1 + (t + p)) * (V + p) + p * (B - (t + p))) - B * (V + p)
          + (B - (t + p)) * (n + V + B * (1 + t + s - d0)))
        - B ^ 2 * (V + p) - (B - (t + p)) * ((n + V) ^ 2 + 2 * B * s) := by
    have Zm1 : Zm ≤ 1 := by rw [hZm]; exact min_le_left _ _
    have Zms : Zm * (1 + t - d0) ≤ s := by
      rw [← le_div_iff₀ den, hZm]; exact min_le_right _ _
    by_cases n1 : n = 1
    · have Zm' : Zm = 1 := by
        rw [hZm]; refine min_eq_left ?_
        rw [le_div_iff₀ den]; linarith
      rw [Zm'] at Zbr ZN Zc Zms
      have ev : ∀ g : ℝ → ℝ, Continuous g → 0 < g 1 → ∀ᶠ z in 𝓝[<] (1:ℝ), 0 < g z :=
        fun g cg l => (continuous_const.continuousAt.eventually_lt cg.continuousAt l).filter_mono nhdsWithin_le_nhds
      have a1 := ev (fun z => z) continuous_id one_pos
      have a2 := ev (fun z => z * ((1 + B) * Q - B) - B ^ 2) (by fun_prop) Zbr
      have a3 := ev (fun z => (n + t) * (n + V - z) + (1 + t) * z * (Q - B) + B * (1 - z) * (s - d0)) (by fun_prop) ZN
      have a4 := ev (fun z => z * (Q * ((1 + (t + p)) * (V + p) + p * (B - (t + p))) - B * (V + p)
          + (B - (t + p)) * (n + V + B * (1 + t + s - d0)))
        - B ^ 2 * (V + p) - (B - (t + p)) * ((n + V) ^ 2 + 2 * B * s)) (by fun_prop) Zc
      obtain ⟨z, z0, zbr, zN, zc, z1⟩ := (a1.and (a2.and (a3.and (a4.and self_mem_nhdsWithin)))).exists
      have z1' : z < 1 := z1
      exact ⟨z, z0, z1'.le, le_trans (mul_le_mul_of_nonneg_right z1'.le den.le) Zms, .inl z1', zbr, zN, zc⟩
    · refine ⟨Zm, Z0', Zm1, Zms, ?_, Zbr, ZN, Zc⟩
      rcases lt_or_gt_of_ne n1 with h | h
      · refine .inl (lt_of_le_of_lt (show Zm ≤ s / (1 + t - d0) by rw [hZm]; exact min_le_right _ _) ?_)
        rw [div_lt_one den]; linarith
      · exact .inr h
  obtain ⟨th, hth⟩ : ∃ th, th * c = Z * b := ⟨_, div_mul_cancel₀ _ c0.ne'⟩
  have th0 : 0 < th := pos_of_mul_pos_left (hth ▸ mul_pos Z00 b0) c0.le
  have thJ : th * B * J = Z := by
    have h : (th * B * J - Z) * b = 0 := by linear_combination th * eB + hth
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right b0.ne')
  obtain ⟨T, hT⟩ : ∃ T, T = b - m * ((1 - J - c) / k) := ⟨_, rfl⟩
  have eTk : T * k = b * k - m * (1 - J - c) := by rw [hT]; have := k0.ne'; field_simp
  have eQ : B * T = Q := by
    have h : (B * T - (C - n)) * K = C * (n + t) := by
      have h2 : ((1 - J - c) / k) * K = K - C := by
        have eq : (1 - J - c) / k * k = 1 - J - c := div_mul_cancel₀ _ k0.ne'
        have h3 : ((1 - J - c) / k * K - (K - C)) * J = 0 := by
          linear_combination ((1 - J - c) / k) * eK + eq + eC - eK
        exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right J0.ne')
      rw [hT, en, ht]; linear_combination K * Bb - (B * m) * h2
    rw [hQ, ← h, mul_div_cancel_right₀ _ K0.ne']; ring
  obtain ⟨br, hbr⟩ : ∃ br, br = Z * ((1 + B) * Q - B) - B ^ 2 := ⟨_, rfl⟩
  rw [← hbr] at br0
  have eL : J * b * (T - 1) + c * T = b * J * ((1 + B) * T - 1) := by linear_combination -T * eB
  have F1 : B ^ 2 * (th * (J * b * (T - 1) + c * T) - b) = b * br := by
    rw [eL, hbr, ← eQ]; linear_combination (B * b * ((1 + B) * T - 1)) * thJ
  have bL : b < th * (J * b * (T - 1) + c * T) := by
    have h : 0 < B ^ 2 * (th * (J * b * (T - 1) + c * T) - b) := by rw [F1]; exact mul_pos b0 br0
    exact sub_pos.1 (pos_of_mul_pos_right h (sq_nonneg _))
  have cth : c * th = Z * b := by rw [mul_comm]; exact hth
  have hB : th * (H * (b * J + c)) ≤ b * (H + m - b * s0) := by
    have h : th * (H * (b * J + c)) * B ≤ b * (H + m - b * s0) * B := by
      have e : th * (H * (b * J + c)) * B = b * (Z * (1 + t - d0)) := by
        have e' : 1 + t - d0 = (1 + B) * H := by rw [ht, hd0]; linear_combination (-1 : ℝ) * BBs0
        rw [e', ← thJ]; linear_combination (-(th * H * B)) * eB
      have := mul_le_mul_of_nonneg_left Zs b0.le
      rw [e]; refine this.trans_eq ?_; rw [hs]; ring
    exact le_of_mul_le_mul_right h B0
  refine ⟨th, th0.le, by rw [cth]; exact mul_le_of_le_one_left b0.le Z1, hB, ?_, ?_⟩
  · rcases strict with h | h
    · exact .inl (by rw [cth]; exact mul_lt_of_lt_one_left b0 h)
    · refine .inr ?_
      have h1 : A - K + 1 < B * m := by rw [en] at h; linarith
      have h2 := mul_lt_mul_of_pos_right h1 (mul_pos b0 J0)
      have e1' : (A - K + 1) * (b * J) = b * (1 - k) := by linear_combination b * etJ
      have e2' : B * m * (b * J) = c * m := by linear_combination m * eB
      linarith
  unfold Side
  rw [← hT]
  dsimp only
  have de' : 0 < R - b * s1 := sub_pos.2 de
  obtain ⟨S, hS⟩ : ∃ S, S = (th * (J * b * (T - 1) + c * T) - b) / (R - b * s1) := ⟨_, rfl⟩
  rw [← hS]
  obtain ⟨Pi, hPi⟩ : ∃ Pi, Pi = th * T * J - (a - 1) + S * s1 := ⟨_, rfl⟩
  rw [← hPi]
  obtain ⟨N1, hN1⟩ : ∃ N1, N1 = m * (a - 2) + th * ((1 - k) * T - m * J)
      + ((m - (1 - k) * th) + (b - c * th) * ((H + m - b * s0) - (b * s0 - H)) / b) := ⟨_, rfl⟩
  rw [← hN1]
  -- the three normal forms
  have eSd : S * (R - b * s1) = th * (J * b * (T - 1) + c * T) - b := by rw [hS]; exact div_mul_cancel₀ _ de'.ne'
  obtain ⟨be, hbe⟩ : ∃ be, be = t + p := ⟨_, rfl⟩
  have beR : be * R = t + A * l := by
    rw [hbe, hp, lR, add_mul, div_mul_cancel₀ _ R0.ne', ht, el]; ring
  have dlR : (B - be) * R = B * R - B * b * s1 := by rw [Bbs, ← ht]; linear_combination -beR
  have dl0 : 0 < B - be := by rw [hbe, ht, hp]; exact sub_pos.2 delta
  have eSs : B ^ 2 * (S * s1) * (B - be) = be * br := by
    have h : (B ^ 2 * (S * s1) * (B - be) - be * br) * R = 0 := by
      have h1 : B ^ 2 * (S * s1) * (B - be) * R = (B * b * s1) * br := by
        have h2 : B ^ 2 * (S * s1) * (B - be) * R = B * s1 * (B ^ 2 * (S * (R - b * s1))) := by
          linear_combination (B ^ 2 * (S * s1)) * dlR
        rw [h2, eSd, F1]; ring
      rw [Bbs, ← ht, ← beR] at h1
      linear_combination h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right R0.ne')
  have F2 : B ^ 2 * Pi * (B - be) = (Z * Q - B * (n + V)) * (B - be) + be * br := by
    have h1 : B ^ 2 * (th * T * J) = Z * Q := by rw [← eQ, ← thJ]; ring
    have h2 : B * (a - 1) = n + V := by rw [en, eV]; ring
    rw [hPi]; linear_combination (B - be) * h1 - (B * (B - be)) * h2 + eSs
  have F3 : B ^ 2 * N1 = (n + t) * (n + V - Z) + (1 + t) * Z * (Q - B) + B * (1 - Z) * (s - d0) := by
    have h1 : N1 = m * (a - 1) + th * ((1 - k) * (T - 1) - m * J) + (1 - Z) * ((H + m - b * s0) - (b * s0 - H)) := by
      have e : (b - c * th) * ((H + m - b * s0) - (b * s0 - H)) / b = (1 - Z) * ((H + m - b * s0) - (b * s0 - H)) := by
        rw [cth, div_eq_iff b0.ne']; ring
      rw [hN1, e]; ring
    have q1 : B * m = n + t := by rw [en, ht]; ring
    have q2 : B * (a - 1) = n + V := by rw [en, eV]; ring
    have q3 : B * (th * (1 - k)) = Z * (1 + t) := by
      have e : (1 + t) * J = 1 - k := by rw [ht]; linear_combination etJ
      rw [← e, ← thJ]; ring
    have q4 : B * (th * (m * J)) = Z * m := by rw [← thJ]; ring
    have q5 : B * (T - 1) = Q - B := by rw [← eQ]; ring
    have q6 : B * ((H + m - b * s0) - (b * s0 - H)) = s - d0 := by rw [hs, hd0]; ring
    have h2 : B ^ 2 * (m * (a - 1)) = (n + t) * (n + V) := by rw [← q1, ← q2]; ring
    have h3 : B ^ 2 * (th * ((1 - k) * (T - 1))) = Z * (1 + t) * (Q - B) := by rw [← q3, ← q5]; ring
    have h4 : B ^ 2 * (th * (m * J)) = Z * (n + t) := by
      rw [← q1]; linear_combination B * q4
    rw [h1]; linear_combination h2 + h3 - h4 + (B * (1 - Z)) * q6
  have N10 : 0 < N1 := by
    have h : 0 < B ^ 2 * N1 := by rw [F3]; exact N0
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have W : B * (a - m) = V + B - t := by rw [eV, ht]; ring
  have am0 : 0 < a - m := by
    have h : 0 < B * (a - m) := by rw [W]; have : 0 < p := by rw [hp]; exact div_pos (mul_pos K0 l0) (by linarith)
                                   linarith [hbe]
    exact pos_of_mul_pos_right h B0.le
  have G0 : N1 < (a - m) * Pi := by
    have key : B * (Z * (Q * ((1 + (t + p)) * (V + p) + p * (B - (t + p))) - B * (V + p)
          + (B - (t + p)) * (n + V + B * (1 + t + s - d0)))
        - B ^ 2 * (V + p) - (B - (t + p)) * ((n + V) ^ 2 + 2 * B * s))
        = B ^ 3 * ((a - m) * Pi - N1) * (B - be) := by
      have h1 : B ^ 3 * ((a - m) * Pi - N1) * (B - be)
          = (V + B - t) * (B ^ 2 * Pi * (B - be)) - B * (B - be) * (B ^ 2 * N1) := by
        rw [← W]; ring
      have hd : d0 = n + t - s := by linarith
      rw [h1, F2, F3, hbr, hbe, hd]; ring
    have h : 0 < B ^ 3 * ((a - m) * Pi - N1) * (B - be) := by rw [← key]; exact mul_pos B0 cl0
    have h2 := pos_of_mul_pos_left h dl0.le
    exact sub_pos.1 (pos_of_mul_pos_right h2 (pow_pos B0 3).le)
  have Pi0 : 0 < Pi := pos_of_mul_pos_right (lt_trans N10 G0) am0.le
  exact ⟨bL.le, le_trans (neg_nonpos.2 (mul_pos k0 Pi0).le) (mul_pos J0 N10).le, G0.le⟩

/-- **`N > 0`.** Here `N (i b - d) = b (1 - f) + d (m - a)` is the letter of the face `126`. Every linear image is locally Rupert. -/
theorem isLocallyRupert_of_positive (hx : HasBipyramidNumbers x a b m i d f J c k H s0 s1) (mle : m ≤ b)
    (front : (1 - b) * k + m * (1 - J - c) < 0) (far : 1 - c - k + J * (m - b) < 0)
    (narrow : b * (J + c + k - 1) < c * (a - 1 + b - m)) (K : b * (1 - i) ≤ d * (a - 1)) (H0 : 0 < H) (S0 : b * s0 < H + m)
    (ck : 1 ≤ c + k) (km : k < J * m) (am : m ≤ a) (T : J * (f - d) ≤ (1 - i) * (1 - c - k)) (SS : 1 < (b * J + c) * s0)
    (Np : 0 < b * (1 - f) + d * (m - a)) : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j)) := by
  have P : Hyps a b m i d f J c k H s0 :=
    ⟨H0, ck, am, front, far, S0.le, narrow, by linarith, km, T, SS, by linarith⟩
  obtain ⟨U, V, W, L⟩ := exists_ring hx
  have i1 : i < 1 := L.iJ.trans L.J1
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), mul_div_cancel₀ _ (sub_pos.2 i1).ne'⟩
  have uniq : ∀ R' : ℝ, (1 - i) * R' = f - d * s1 → R' = R :=
    fun R' h => mul_left_cancel₀ (sub_pos.2 i1).ne' (h.trans hR.symm)
  -- `J + k ≥ 1`
  rcases le_or_gt 1 (J + k) with Jk | Jk
  · exact J_twoViewsAll W L Jk (show b * (J + k - 1) ≤ c * (a - 1 - m) by linarith)
  by_cases h : b * s1 < R ∧ (i * b - d) * (1 - H) ≤ (H + m - b * s0) * d
  swap
  · exact isLocallyRupert_of_side hx P fun R' hR' de high => absurd ⟨uniq R' hR' ▸ de, high⟩ h
  rcases le_or_gt ((1 + m - b * s1) * (c * (a - 1 - m) + b * (1 - J - k)))
      (b * (1 - J) * (R - 1) * (b - m * ((1 - J - c) / k) - 1)) with no | yes
  · exact J_beyond W L (beyond_of_not L P hR no)
  · exact isLocallyRupert_of_side hx P fun R' hR' _ _ => uniq R' hR' ▸ good_of L P mle Jk hR h.1 h.2 S0 yes

/-- The hypotheses of `good_of` (and so of `isLocallyRupert_of_positive` on the numbers) are satisfiable. -/
example : ∃ a b m i d f J c k H s0 s1 R : ℝ, (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).Label ∧ Hyps a b m i d f J c k H s0 ∧ m ≤ b ∧ J + k < 1 ∧
    (1 - i) * R = f - d * s1 ∧ b * s1 < R ∧ (i * b - d) * (1 - H) ≤ (H + m - b * s0) * d ∧ b * s0 < H + m ∧
    b * (1 - J) * (R - 1) * (b - m * ((1 - J - c) / k) - 1) < (1 + m - b * s1) * (c * (a - 1 - m) + b * (1 - J - k)) := by
  refine ⟨(2299/86), (783/50), (148/67), (69/80), (19/63), (19/96), (63/73), (56/43), (6/71), (370865185/388515834), (3473325/49335344), (17401713/247547464), (79537515/61886866), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  all_goals norm_num

/-- The hypotheses of `beyond_of_not` are satisfiable. -/
example : ∃ a b m i d f J c k H s0 s1 R : ℝ, (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).Label ∧ Hyps a b m i d f J c k H s0 ∧
    (1 - i) * R = f - d * s1 ∧
    (1 + m - b * s1) * (c * (a - 1 - m) + b * (1 - J - k)) ≤ b * (1 - J) * (R - 1) * (b - m * ((1 - J - c) / k) - 1) := by
  refine ⟨(87629/973), (183671/787), (22159/366), (303/994), (968/531), (230/301), (365/986), (369/800), (488/715), (80009567365142/94889804969479), (12107942202240/1043787854664269), (965641747520/208900428170577), (185798769743900/170918532139563), ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  all_goals norm_num

end MinimalityExtra.PositiveSecondHeight
