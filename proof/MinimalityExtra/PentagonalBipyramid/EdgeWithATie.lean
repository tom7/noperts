module

public import MinimalityExtra.TwoOutlinesAtAnEdge

/-!
# The outlines at the apex edge `35`, with `m ≤ b`

`atEdge35` is `bipyramidWithAnOutlineNextToTheApexEdge35IsLocallyRupert` with `m ≤ b` for `m < b`. The price is that `b (1 - J - k) < c m` is strict.
The views next to `w = m (x 6 - x 3) - b (x 4 - x 3)`
are turned toward `3 - 4` first, and only then toward `5 - 3`: If `m = b`, then `w` is the direction of the edge `46`, and `4` has to be hidden.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.EdgeWithATie

open _root_.MinimalityExtra.PairOfOutlines (turn)
open _root_.MinimalityExtra.TwoOutlinesAtAnEdge (Strict Near strict2 finish pts coords quad_turns1)

variable {g b m i d f J c k : ℝ}

/-- `0` and `1` are below `6` in the view `w`. -/
theorem facts1 (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (b0 : 0 < b) (mb : m ≤ b) (ck : c + k < 1) (iq : d < b * i)
    (q4 : i * (b - b * k - c * m) < J * (b - b * f + d * m)) : 0 < b - b * k - c * m ∧ 0 < b - b * f + d * m := by
  have Z : 0 < b - b * k - c * m := by linarith [mul_le_mul_of_nonneg_left mb c0.le, mul_lt_mul_of_pos_left ck b0]
  exact ⟨Z, pos_of_mul_pos_right ((mul_pos (pos_of_mul_pos_right (d0.trans iq) b0.le) Z).trans q4) J0.le⟩

/-- The quadrilateral `5 3 6 0` next to the view `-b (x 4 - x 3) + m (x 6 - x 3)`. -/
theorem cell1 (g0 : 0 < g) (g1 : g < 1) (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (mb : m ≤ b)
    (ck : c + k < 1) (iq : d < b * i) (L0 : d * m < b * f) (q1 : b * (1 - J - k) < c * m)
    (q3 : (1 - J) * (b * f - d * m) < (1 - i) * (b * k + c * m)) (q4 : i * (b - b * k - c * m) < J * (b - b * f + d * m))
    (q5 : g * (b - b * k - c * m) < J * b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Strict (pts g b m i d f J c k) ![5, 3, 6, 0] (-1) (!₂[0, -b, m] + t • !₂[0, -1, 0] + t ^ 2 • !₂[1, 0, 0]) := by
  have b0 : 0 < b := m0.trans_le mb
  have i0 : 0 < i := pos_of_mul_pos_right (d0.trans iq) b0.le
  have f0 : 0 < f := pos_of_mul_pos_right ((mul_pos d0 m0).trans L0) b0.le
  obtain ⟨Z, W⟩ := facts1 J0 c0 d0 b0 mb ck iq q4
  have Y : 0 < b * f - d * m := sub_pos.2 L0
  have X : 0 < b * k + c * m := add_pos (mul_pos b0 k0) (mul_pos c0 m0)
  have AC : g * (b * k + c * m) < b * k + c * m := mul_lt_of_lt_one_left X g1
  have fd : 0 < 1 + d - f := by
    have : b * f < b * (1 + d) := by nlinarith [mul_le_mul_of_nonneg_left mb d0.le]
    have := lt_of_mul_lt_mul_left this b0.le
    linarith
  have q2 : m * (1 - J - c) < b * k := by
    rcases le_or_gt (1 - J - c) 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos m0.le h, mul_pos b0 k0]
    · nlinarith [mul_le_mul_of_nonneg_right mb h.le, mul_nonneg c0.le (sub_nonneg.2 mb)]
  have Jm : J * m ≤ J * b := mul_le_mul_of_nonneg_left mb J0.le
  refine strict2 fun i j => ?_
  fin_cases i <;> fin_cases j <;> intro h1 h2 <;> try first | exact (h1 rfl).elim | exact (h2 rfl).elim
  all_goals simp [pts, det3]
  all_goals rcases Jm.lt_or_eq with Jm' | Jm'
  all_goals first
    | linarith
    | (left; positivity)
    | (left; linarith)
    | (right; refine ⟨by linarith, ?_⟩; (left; linarith))
    | (right; refine ⟨by ring1, ?_⟩; positivity)

/-- The signs for the pentagon `1 2 3 4 6`. Here `n` is `g` times the determinant of the face `126` in the view `x 5 - x 3`. -/
theorem pent1 {n T : ℝ} (g0 : 0 < g) (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (mb : m ≤ b)
    (ck : c + k < 1) (iq : d < b * i) (L0 : d * m < b * f) (q4 : i * (b - b * k - c * m) < J * (b - b * f + d * m))
    (hn : n = d - g * (b - b * f + d * m))
    (hT : T = g * (J * b - J * b * f + J * d * m + b * i * k + c - c * f + c * i * m - d * k) - J * d - c * i)
    (P : 0 < n ∨ n = 0 ∧ 0 < T) :
    Near (pts g b m i d f J c k) ![1, 2, 3, 4, 6] !₂[1, 0, 0] ((0:ℝ) • !₂[0, 0, 1] - !₂[J, c, k]) ∧
    ∀ i', 0 ≤ 1 * turn (k := 2) (pts g b m i d f J c k) ![1, 2, 3, 4, 6] i' !₂[0, b, -m] := by
  have b0 : 0 < b := m0.trans_le mb
  have i0 : 0 < i := pos_of_mul_pos_right (d0.trans iq) b0.le
  have f0 : 0 < f := pos_of_mul_pos_right ((mul_pos d0 m0).trans L0) b0.le
  obtain ⟨Z, W⟩ := facts1 J0 c0 d0 b0 mb ck iq q4
  have Y : 0 < b * f - d * m := sub_pos.2 L0
  have X : 0 < b * k + c * m := add_pos (mul_pos b0 k0) (mul_pos c0 m0)
  have n0 : 0 ≤ n := by rcases P with h | h; exacts [h.le, h.1.ge]
  have fd : 0 < 1 + d - f := by
    have : b * f < b * (1 + d) := by nlinarith [mul_le_mul_of_nonneg_left mb d0.le]
    have := lt_of_mul_lt_mul_left this b0.le
    linarith
  have H1 : 0 < c * f + d * k + g * (b * f - d * m - (b * k + c * m)) := by
    have e : b * (c * f + d * k + g * (b * f - d * m - (b * k + c * m))) =
        (b * k + c * m) * n + (b * f - d * m) * (g * (b - b * k - c * m) + c) := by rw [hn]; ring
    refine pos_of_mul_pos_right (e ▸ ?_) b0.le
    exact add_pos_of_nonneg_of_pos (mul_nonneg X.le n0) (mul_pos Y (add_pos (mul_pos g0 Z) c0))
  have H2 : 0 < f + g * (b * f - d * m - m) := by
    have e : b * (f + g * (b * f - d * m - m)) = (b * f - d * m) * (1 + g * (b - m)) + m * n := by rw [hn]; ring
    refine pos_of_mul_pos_right (e ▸ ?_) b0.le
    exact add_pos_of_pos_of_nonneg (mul_pos Y (add_pos_of_pos_of_nonneg one_pos (mul_nonneg g0.le (sub_nonneg.2 mb)))) (mul_nonneg m0.le n0)
  have H6 : g * (b - b * f + d * m) < b * i := by
    linarith
  have h7 : 0 < c * (1 - f) + d * (1 - k) := by
    have e : b * (c * (1 - f) + d * (1 - k)) = c * (b - b * f + d * m) + d * (b - b * k - c * m) := by ring
    exact pos_of_mul_pos_right (e ▸ add_pos (mul_pos c0 W) (mul_pos d0 Z)) b0.le
  have gH1 := mul_pos g0 H1
  have gH2 := mul_pos g0 H2
  have gm : 0 < g * m := mul_pos g0 m0
  have gY : 0 < g * (b * f - d * m) := mul_pos g0 Y
  have gX : 0 < g * (b * k + c * m) := mul_pos g0 X
  have im : i * m ≤ i * b := mul_le_mul_of_nonneg_left mb i0.le
  have abm : 0 < 1 + g * (b - m) := add_pos_of_pos_of_nonneg one_pos (mul_nonneg g0.le (sub_nonneg.2 mb))
  have gabm := mul_pos g0 abm
  have gb : 0 < g * b := mul_pos g0 b0
  subst hn hT
  refine ⟨fun i' j => ?_, fun i' => ?_⟩
  · fin_cases i' <;> fin_cases j <;> intro h1 h2 <;> try first | exact (h1 rfl).elim | exact (h2 rfl).elim
    all_goals simp [pts, det3]
    all_goals rcases P with P | ⟨P1, P2⟩
    all_goals first
      | linarith
      | (left; positivity)
      | (left; linarith)
      | (right; refine ⟨by linarith, ?_⟩; linarith)
  · fin_cases i' <;> simp [turn, pts, det3]
    all_goals first
      | linarith

/-- The signs for the quadrilateral `2 3 4 6`. -/
theorem quad1 {n T : ℝ} (g0 : 0 < g) (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (mb : m ≤ b)
    (ck : c + k < 1) (iq : d < b * i) (L0 : d * m < b * f) (q4 : i * (b - b * k - c * m) < J * (b - b * f + d * m))
    (hn : n = d - g * (b - b * f + d * m))
    (hT : T = g * (J * b - J * b * f + J * d * m + b * i * k + c - c * f + c * i * m - d * k) - J * d - c * i)
    (P : n < 0 ∨ n = 0 ∧ T ≤ 0) :
    Near (pts g b m i d f J c k) ![2, 3, 4, 6] !₂[1, 0, 0] ((k / 2) • !₂[0, 0, 1] - !₂[J, c, k]) ∧
    ∀ i', 0 ≤ 1 * turn (k := 1) (pts g b m i d f J c k) ![2, 3, 4, 6] i' !₂[0, b, -m] := by
  have b0 : 0 < b := m0.trans_le mb
  have i0 : 0 < i := pos_of_mul_pos_right (d0.trans iq) b0.le
  have f0 : 0 < f := pos_of_mul_pos_right ((mul_pos d0 m0).trans L0) b0.le
  obtain ⟨Z, W⟩ := facts1 J0 c0 d0 b0 mb ck iq q4
  have h8 : 0 < c + g * (b - b * k - c * m) := add_pos c0 (mul_pos g0 Z)
  have gh8 := mul_pos g0 h8
  have gm : 0 < g * m := mul_pos g0 m0
  have gb : 0 < g * b := mul_pos g0 b0
  have gc : 0 < g * c := mul_pos g0 c0
  have gZ : 0 < g * (b - b * k - c * m) := mul_pos g0 Z
  have abm : 0 < 1 + g * (b - m) := add_pos_of_pos_of_nonneg one_pos (mul_nonneg g0.le (sub_nonneg.2 mb))
  have gabm := mul_pos g0 abm
  have kiq : 0 < k * (b * i - d) := mul_pos k0 (sub_pos.2 iq)
  have gX : 0 < g * (b * k + c * m) := mul_pos g0 (add_pos (mul_pos b0 k0) (mul_pos c0 m0))
  have gY : 0 < g * (b * f - d * m) := mul_pos g0 (sub_pos.2 L0)
  have gbk : 0 < g * (b * k) := mul_pos g0 (mul_pos b0 k0)
  have gcm : 0 < g * (c * m) := mul_pos g0 (mul_pos c0 m0)
  have fd : 0 < 1 + d - f := by
    have : b * f < b * (1 + d) := by nlinarith [mul_le_mul_of_nonneg_left mb d0.le]
    have := lt_of_mul_lt_mul_left this b0.le
    linarith
  have gmb : g * m ≤ g * b := mul_le_mul_of_nonneg_left mb g0.le
  have gkiq : 0 < g * (k * (b * i - d)) := mul_pos g0 kiq
  subst hn hT
  refine ⟨fun i' j => ?_, fun i' => ?_⟩
  · fin_cases i' <;> fin_cases j <;> intro h1 h2 <;> try first | exact (h1 rfl).elim | exact (h2 rfl).elim
    all_goals simp [pts, det3]
    all_goals rcases P with P | ⟨P1, P2⟩
    all_goals first
      | linarith
      | (left; positivity)
      | (left; linarith)
      | (right; refine ⟨by linarith, ?_⟩; linarith)
  · fin_cases i' <;> simp [turn, pts, det3]
    all_goals first
      | linarith

theorem atEdge35 {x : Fin 7 → ℝ³} {a : ℝ} (a1 : 1 < a) (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (mb : m ≤ b)
    (ck : c + k < 1) (iq : d < b * i) (L0 : d * m < b * f) (q1 : b * (1 - J - k) < c * m)
    (q3 : (1 - J) * (b * f - d * m) < (1 - i) * (b * k + c * m)) (q4 : i * (b - b * k - c * m) < J * (b - b * f + d * m))
    (h5 : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (h0 : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (h1 : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (hΔ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
  have b0 : 0 < b := m0.trans_le mb
  have a0 : 0 < a := one_pos.trans a1
  have g0 : 0 < a⁻¹ := inv_pos.2 a0
  have g1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ a1
  obtain ⟨Z, -⟩ := facts1 J0 c0 d0 b0 mb ck iq q4
  have q5 : a⁻¹ * (b - b * k - c * m) < J * b := by
    have e : b - b * k - c * m < J * a * b := by nlinarith [mul_pos (mul_pos J0 b0) (sub_pos.2 a1)]
    exact (inv_mul_lt_iff₀ a0).2 (e.trans_eq (by ring))
  obtain ⟨L, hx, hL⟩ := coords a0.ne' h5 h0 h1 hΔ
  set g := a⁻¹
  have hW : Tendsto (fun t : ℝ => !₂[0, -b, m] + t • !₂[0, -1, 0] + t ^ 2 • !₂[1, 0, 0]) (𝓝 0) (𝓝 !₂[0, -b, m]) := by
    have c : Continuous fun t : ℝ => (!₂[0, -b, m] : ℝ³) + t • !₂[0, -1, 0] + t ^ 2 • !₂[1, 0, 0] := by fun_prop
    simpa using c.tendsto 0
  have w0 : (!₂[0, b, -m] : ℝ³) ≠ 0 := fun h => by
    have := congrArg (fun u : ℝ³ => u 1) h
    simp [b0.ne'] at this
  -- the other outline, next to the view `x 5 - x 3`
  have key : ∀ (n : ℕ) (r : Fin (n + 3) → Fin 7), Function.Injective r → ∀ t : ℝ, 0 ≤ t →
      Near (pts g b m i d f J c k) r !₂[1, 0, 0] (t • !₂[0, 0, 1] - !₂[J, c, k]) ∧
        (∀ i', 0 ≤ 1 * turn (pts g b m i d f J c k) r i' !₂[0, b, -m]) →
      ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
    intro n r hr t t0 ⟨Hr, Hw⟩
    exact finish (l := 1) (r' := ![5, 3, 6, 0]) hx hL hr (by decide) c0 w0 Hr Hw (quad_turns1 c0 t0) hW
      (cell1 g0 g1 J0 c0 d0 k0 m0 mb ck iq L0 q1 q3 q4 q5) (by ext j; fin_cases j <;> simp)
  -- the sign of the face `126` in the view `x 5 - x 3`
  obtain ⟨n, hn⟩ : ∃ n, n = d - g * (b - b * f + d * m) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = g * (J * b - J * b * f + J * d * m + b * i * k + c - c * f + c * i * m - d * k) - J * d - c * i := ⟨_, rfl⟩
  by_cases P : 0 < n ∨ n = 0 ∧ 0 < T
  · exact key 2 ![1, 2, 3, 4, 6] (by decide) 0 le_rfl (pent1 g0 J0 c0 d0 k0 m0 mb ck iq L0 q4 hn hT P)
  · have N0 : n ≤ 0 := le_of_not_gt fun h => P (Or.inl h)
    have T0 : n < 0 ∨ n = 0 ∧ T ≤ 0 := N0.lt_or_eq.imp id fun h => ⟨h, le_of_not_gt fun h' => P (Or.inr ⟨h, h'⟩)⟩
    exact key 1 ![2, 3, 4, 6] (by decide) (k / 2) (by linarith) (quad1 g0 J0 c0 d0 k0 m0 mb ck iq L0 q4 hn hT T0)

/-- The hypotheses of `atEdge35` are satisfiable with `m = b`. -/
example : ∃ a b m i d f J c k : ℝ, m = b ∧ 1 < a ∧ 0 < J ∧ 0 < c ∧ 0 < d ∧ 0 < k ∧ 0 < m ∧ c + k < 1 ∧ d < b * i ∧ d * m < b * f ∧ b * (1 - J - k) < c * m ∧
    (1 - J) * (b * f - d * m) < (1 - i) * (b * k + c * m) ∧ i * (b - b * k - c * m) < J * (b - b * f + d * m) :=
  ⟨2, 2, 2, 1 / 2, 3 / 10, 1 / 2, 9 / 10, 3 / 10, 1 / 10, by norm_num⟩

end MinimalityExtra.EdgeWithATie
