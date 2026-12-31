module

public import MinimalityExtra.PentagonalBipyramid.BothFacesHiddenLastRegion
public import MinimalityExtra.TwoParallelFaces

@[expose] public section

/-!
# The faces `045`, `046` both hidden, `K > 0`, `S₀ ≤ 0`

`bipyramid_locallyRupert_of_both_faces_hidden` joins the regions of `BothFacesHiddenLastRegion` with the tie where the faces `125` and `036` are parallel:
`A₃ = c (a - 1 - m) - b (J + k - 1) < 0`, `E₁ = (J + c - 1) (f - 1) - k (i - d) = 0`, and the face `126` contains the direction
of the view (`LA = J M + k - (1 - c) v = 0`). If `(1 - i) m < f (a - 1)`, the tie is `J_ringEdge`. Otherwise it is
`BipyramidWithParallelFacesIsLocallyRupert` in the numbering `3 2 1 0 4` with the apexes exchanged.
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.EdgeViewOfABipyramid (rename)
open MinimalityExtra.RingAndQuadrilateral
open MinimalityExtra.SweepThroughAFace
open BothHiddenLow (Facts facts)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

namespace ParallelFaces125And036

/-- A linear combination of three views, from the three coefficients. -/
private theorem view_comb {a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 α β γ : ℝ} (h0 : a0 = α * b0 + β * c0 + γ * d0)
    (h1 : a1 = α * b1 + β * c1 + γ * d1) (h2 : a2 = α * b2 + β * c2 + γ * d2) :
    view x a0 a1 a2 = α • view x b0 b1 b2 + β • view x c0 c1 c2 + γ • view x d0 d1 d2 := by
  subst h0 h1 h2; unfold view; module

/-- `J (f - 1) < i k`, from the face `016` and `s₀ < 1`. -/
private theorem jg_lt {J c k i d f H s0 : ℝ} (c0 : 0 < c) (k0 : 0 < k) (i0 : 0 < i) (J0 : 0 < J) (d0 : 0 < d) (Jc : 1 ≤ J + c)
    (s01 : s0 < 1) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (E1 : (J + c - 1) * (f - 1) = k * (i - d)) :
    J * (f - 1) < i * k := by
  have e : k * (c * i + J * d) * (1 - s0) = (J + c - 1 + k) * (i * k - J * (f - 1)) := by
    linear_combination (-(i * k)) * e1 + (J * k) * e2 + J * E1
  have p : 0 < k * (c * i + J * d) * (1 - s0) :=
    mul_pos (mul_pos k0 (add_pos (mul_pos c0 i0) (mul_pos J0 d0))) (sub_pos.2 s01)
  rw [e] at p
  exact sub_pos.1 (pos_of_mul_pos_right p (by linarith))

/-- `k (b - 1) = (J + c - 1) (a - m)`. -/
private theorem kb_eq {a b m i d f J c k M v : ℝ} (b0 : 0 < b) (jg : J * (f - 1) < i * k)
    (E1 : (J + c - 1) * (f - 1) = k * (i - d)) (hM : M * (i * b - d) = b * (1 - f) + d * (m - a)) (hv : v * b = M + m - a)
    (LA : J * M + k = (1 - c) * v) : k * (b - 1) = (J + c - 1) * (a - m) := by
  have h1 : M * (b * J + c - 1) + (1 - c) * (a - m) + b * k = 0 := by linear_combination b * LA + (1 - c) * hv
  have h2 : M * (i * b - d) + b * (f - 1) + d * (a - m) = 0 := by linear_combination hM
  have p : b * (J * (f - 1) - k * i) * (k * (b - 1) - (J + c - 1) * (a - m)) = 0 := by
    linear_combination (k * (b * J + c - 1)) * h2 - (k * (i * b - d)) * h1 - (b * (J * (a - m) + k)) * E1
  have n : b * (J * (f - 1) - k * i) ≠ 0 := mul_ne_zero b0.ne' (by linarith)
  exact sub_eq_zero.1 ((mul_eq_zero.1 p).resolve_left n)

/-- `J + c > 1` and `a > m`. -/
private theorem S_h_pos {a b m J c k : ℝ} (k0 : 0 < k) (a1 : 1 < a) (mb : m ≤ b) (Jc : 1 ≤ J + c)
    (X : (1 - b) * k + m * (1 - J - c) < 0) (kb : k * (b - 1) = (J + c - 1) * (a - m)) : 0 < J + c - 1 ∧ 0 < a - m := by
  have S0 : 0 < J + c - 1 := by
    refine lt_of_le_of_ne (by linarith) fun q => ?_
    rw [← q, zero_mul] at kb
    have e : (1 - b) * k + m * (1 - J - c) = 0 := by linear_combination (-1) * kb + m * q
    linarith
  refine ⟨S0, not_le.1 fun q => ?_⟩
  have h1 : k * (b - 1) ≤ 0 := kb ▸ mul_nonpos_of_nonneg_of_nonpos S0.le q
  have h2 : b - 1 ≤ 0 := nonpos_of_mul_nonpos_right h1 k0
  linarith

/-- `(1 - J) (a - m) < k`, from `A₃ < 0`. -/
private theorem Nh_lt {a b m J c k : ℝ} (k0 : 0 < k) (Jc : 1 ≤ J + c) (A3 : c * (a - 1 - m) < b * (J + k - 1))
    (kb : k * (b - 1) = (J + c - 1) * (a - m)) : (1 - J) * (a - m) < k := by
  have e : k * (b * (J + k - 1) - c * (a - m - 1)) = (k + (J + c - 1)) * (k - (1 - J) * (a - m)) := by
    linear_combination (J + k - 1) * kb
  have p : 0 < k * (b * (J + k - 1) - c * (a - m - 1)) := mul_pos k0 (by linarith)
  rw [e] at p
  exact sub_pos.1 (pos_of_mul_pos_right p (by linarith))

/-- `J m < k + a (J + c - 1)`, from the face `235`. -/
private theorem Jm_lt {a b m i d f J c k : ℝ} (k0 : 0 < k) (i0 : 0 < i) (J0 : 0 < J) (a0 : 0 ≤ a) (S0 : 0 ≤ J + c - 1)
    (bf : b + d * m < b * f) (jg : J * (f - 1) < i * k) (E1 : (J + c - 1) * (f - 1) = k * (i - d))
    (kb : k * (b - 1) = (J + c - 1) * (a - m)) : J * m < k + a * (J + c - 1) := by
  have q : 0 < k + a * (J + c - 1) := add_pos_of_pos_of_nonneg k0 (mul_nonneg a0 S0)
  have h1 : 0 < k * (b * f - b - d * m) := mul_pos k0 (by linarith)
  have h2 : k * (b * f - b - d * m) = (f - 1) * (k + a * (J + c - 1)) - k * i * m := by
    linear_combination (f - 1) * kb - m * E1
  have h3 := mul_lt_mul_of_pos_left (show k * i * m < (f - 1) * (k + a * (J + c - 1)) by linarith) J0
  have h4 := mul_lt_mul_of_pos_right jg q
  have h5 : (i * k) * (J * m) < (i * k) * (k + a * (J + c - 1)) := by linarith
  exact lt_of_mul_lt_mul_left h5 (mul_pos i0 k0).le

example : ∃ a b m i d f J c k H s0 M v : ℝ, 0 < c ∧ 0 < k ∧ 0 < i ∧ 0 < J ∧ 0 < d ∧ 1 ≤ J + c ∧ s0 < 1 ∧ J * H + c * s0 + k = 1 ∧
    i * H - d * s0 + f = 1 ∧ (J + c - 1) * (f - 1) = k * (i - d) ∧ 0 < b ∧ 0 < m ∧ 1 < a ∧ m ≤ b ∧ b + d * m < b * f ∧
    (1 - b) * k + m * (1 - J - c) < 0 ∧ c * (a - 1 - m) < b * (J + k - 1) ∧ M * (i * b - d) = b * (1 - f) + d * (m - a) ∧
    v * b = M + m - a ∧ J * M + k = (1 - c) * v :=
  ⟨5 / 4, 5 / 4, 3 / 4, 2 / 5, 3 / 10, 6 / 5, 1 / 2, 3 / 4, 1 / 2, 0, 2 / 3, -2, -2, by norm_num⟩

/-- **`A₃ < 0`, `E₁ = 0`, `LA = 0`** is locally Rupert. -/
private theorem tie_loc (R : N.Ring x U V) (L : N.Label) (mb : N.m ≤ N.b) (Jc : 1 ≤ N.J + N.c) (bf : N.b + N.d * N.m < N.b * N.f)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (A3 : N.c * (N.a - 1 - N.m) < N.b * (N.J + N.k - 1))
    (E1 : (N.J + N.c - 1) * (N.f - 1) = N.k * (N.i - N.d)) {M v : ℝ}
    (hM : M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a)) (hv : v * N.b = M + N.m - N.a)
    (LA : N.J * M + N.k = (1 - N.c) * v) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have a1 := BothHiddenLow.one_lt_a R L
  have s01 := s0_lt_one_of_faces R L
  have f1 : 1 < N.f := by
    have : N.b * 1 < N.b * N.f := by linarith [mul_pos L.d0 L.m0]
    exact lt_of_mul_lt_mul_left this L.b0.le
  have jg := jg_lt L.c0 L.k0 L.i0 J0 L.d0 Jc s01 L.e1 L.e2 E1
  have kb := kb_eq L.b0 jg E1 hM hv LA
  obtain ⟨S0, h0⟩ := S_h_pos L.k0 a1 mb Jc X kb
  have di : 0 < N.i - N.d :=
    pos_of_mul_pos_right (E1 ▸ mul_pos S0 (sub_pos.2 f1)) L.k0.le
  by_cases u : (1 - N.i) * N.m < N.f * (N.a - 1)
  · refine J_ringEdge R L (by linarith) u ?_
    linarith [mul_pos L.i0 h0]
  have Nh := Nh_lt L.k0 Jc A3 kb
  have Jm := Jm_lt L.k0 L.i0 J0 L.a0.le S0.le bf jg E1 kb
  have ia : N.i * N.a < 1 := by
    have h1 : N.a - 1 ≤ N.f * (N.a - 1) := le_mul_of_one_le_left (by linarith) f1.le
    have h2 : (1 - N.i) * N.m < (1 - N.i) * N.a := mul_lt_mul_of_pos_left (by linarith) (by linarith [L.iJ, L.J1])
    linarith [not_lt.1 u]
  have a0 := L.a0.ne'
  have k0 := L.k0.ne'
  have kS : 0 < N.k + (N.J + N.c - 1) := add_pos L.k0 S0
  have kS0 := kS.ne'
  have ak : 0 < N.a * N.k := mul_pos L.a0 L.k0
  obtain ⟨d', hd'⟩ : ∃ t : ℝ, t = (N.k - (1 - N.J) * (N.a - N.m)) / (N.a * N.k) := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ t : ℝ, t = (N.k + N.J * (N.a - N.m)) / (N.a * N.k) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ t : ℝ, t = N.i + (1 - N.J) * (N.f - 1) / N.k := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ t : ℝ, t = N.i - N.J * (N.f - 1) / N.k := ⟨_, rfl⟩
  have hD : x 3 - x 0 = (N.k / (N.k + (N.J + N.c - 1))) • (x 6 - x 0) + (N.c / (N.k + (N.J + N.c - 1))) • (x 4 - x 0) +
      (N.J / (N.k + (N.J + N.c - 1))) • (x 5 - x 0) := by
    rw [diff R 3 0, diff R 6 0, diff R 4 0, diff R 5 0]
    simp only [cp, ce, cg, Matrix.cons_val]
    apply view_comb <;> field_simp <;> ring
  have hC : x 2 - x 0 = (x 6 - x 0) - d' • (x 4 - x 0) + f' • (x 5 - x 0) := by
    rw [sub_eq_add_neg (x 6 - x 0), ← neg_smul, ← one_smul ℝ (x 6 - x 0), diff R 2 0, diff R 6 0, diff R 4 0, diff R 5 0, hd', hf']
    simp only [cp, ce, cg, Matrix.cons_val]
    apply view_comb
    · field_simp; ring
    · field_simp; linear_combination (-1) * kb
    · field_simp; ring
  have hB : x 1 - x 0 = (x 6 - x 0) - b' • (x 4 - x 0) + m' • (x 5 - x 0) := by
    rw [sub_eq_add_neg (x 6 - x 0), ← neg_smul, ← one_smul ℝ (x 6 - x 0), diff R 1 0, diff R 6 0, diff R 4 0, diff R 5 0, hb', hm']
    simp only [cp, ce, cg, Matrix.cons_val]
    apply view_comb
    · field_simp; ring
    · field_simp; linear_combination (-1) * E1
    · field_simp; ring
  have c' : 0 < N.c / (N.k + (N.J + N.c - 1)) := div_pos L.c0 kS
  have d0' : 0 < d' := hd' ▸ div_pos (sub_pos.2 Nh) ak
  have df : d' < f' := by
    rw [hd', hf']; exact div_lt_div_of_pos_right (by linarith) ak
  have mb' : m' < b' := by
    have e : b' - m' = (N.f - 1) / N.k := by rw [hb', hm']; field_simp; ring
    linarith [div_pos (sub_pos.2 f1) L.k0]
  have mf' : m' < f' := by
    have h1 : m' ≤ N.i := by
      rw [hm']; exact sub_le_self _ (div_nonneg (mul_nonneg J0.le (by linarith)) L.k0.le)
    have h2 : N.i < 1 / N.a := by rwa [lt_div_iff₀ L.a0]
    have h3 : f' = 1 / N.a + N.J * (N.a - N.m) / (N.a * N.k) := by rw [hf']; field_simp
    have h4 : 0 < N.J * (N.a - N.m) / (N.a * N.k) := div_pos (mul_pos J0 h0) ak
    linarith
  have jk : N.k / (N.k + (N.J + N.c - 1)) + N.J / (N.k + (N.J + N.c - 1)) < 1 + N.k / (N.k + (N.J + N.c - 1)) * f' := by
    have e : 1 + N.k / (N.k + (N.J + N.c - 1)) * f' - (N.k / (N.k + (N.J + N.c - 1)) + N.J / (N.k + (N.J + N.c - 1))) =
        (N.k + N.a * (N.J + N.c - 1) - N.J * N.m) / (N.a * (N.k + (N.J + N.c - 1))) := by
      rw [hf']; field_simp; ring
    have := div_pos (sub_pos.2 Jm) (mul_pos L.a0 kS)
    linarith
  have db : d' < b' := by
    have h1 : ⟪U 0, x 2⟫ < ⟪U 0, x 1⟫ := (R.a0 1 (by decide) 2).2 (by decide)
    have h2 : ⟪U 0, x 4⟫ < ⟪U 0, x 0⟫ := (R.a0 0 (by decide) 4).2 (by decide)
    have h3 : ⟪U 0, x 5⟫ = ⟪U 0, x 0⟫ := (R.a0 0 (by decide) 5).1 (by decide)
    have eC := congrArg (fun z => ⟪U 0, z⟫) hC
    have eB := congrArg (fun z => ⟪U 0, z⟫) hB
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h3, sub_self, mul_zero, add_zero] at eC eB
    have p : (b' - d') * (⟪U 0, x 4⟫ - ⟪U 0, x 0⟫) < 0 := by linarith
    exact sub_pos.1 (pos_of_mul_neg_left p (sub_neg.2 h2).le)
  let σ : Fin 7 → Fin 7 := ![3, 2, 1, 0, 4, 6, 5]
  have hσ : Function.Injective σ := by decide
  exact Loc.of_comp hσ (bipyramidWithParallelFacesIsLocallyRupert (fun i => x (σ i)) ![V 2, V 1, V 0, V 4, V 3]
    ![U 2, U 1, U 0, U 4, U 3] _ _ _ d' f' b' m'
    (rename R.b2 σ (by decide)) (rename R.b1 σ (by decide)) (rename R.b0 σ (by decide)) (rename R.b4 σ (by decide))
    (rename R.b3 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a0 σ (by decide))
    (rename R.a4 σ (by decide)) (rename R.a3 σ (by decide)) hD hC hB c' d0' db df mb' mf' jk)

end ParallelFaces125And036

/-- **`X4, Y4 < 0`, `S₀ ≤ 0`, `K > 0`.** With a center at `4`, every linear image is locally Rupert. -/
theorem bipyramid_locallyRupert_of_both_faces_hidden (R : N.Ring x U V) (L : N.Label) (c4 : Center x 4) (K : 0 < N.K)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0)
    (S0 : N.H + N.m ≤ N.b * N.s0) : Loc x :=
  LastRegion.J_bothHidden R L c4 K X Y S0 fun A3 E1 _ _ hM hv LA => by
    by_contra g
    have F := facts R L g c4 K S0
    exact g (ParallelFaces125And036.tie_loc R L F.mb F.Jc F.bf X A3 E1 hM hv LA)

end MinimalityExtra.PentagonalBipyramid
