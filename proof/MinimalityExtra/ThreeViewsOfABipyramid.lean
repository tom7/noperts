module

public import MinimalityExtra.ThreeViewsOfQuadrilaterals
public import MinimalityExtra.ThreeViewInequalities
public import MinimalityExtra.SelectedLabelWithoutAnOutline

/-!
# Three views that cancel, for a bipyramid over a pentagon

The vertices are the ring `0 … 4` and the apexes `5`, `6`; `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`. Three views are used: two with
the outline `1 5 3 6` and one with the outline `0 5 2 6`. In each of them the view of one of the other two or their difference is a combination of
"front minus back" of the two diagonals. The three products cancel identically, so no metric makes all three positive. Proof of
`BipyramidWithThreeViewsThatCancelIsLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ThreeViews

open StoppedWall (Ring)
open ApexEdgeRows (Coords coords F cen_of)
open ThreeViewInequalities
open CentersOfABipyramid (Cen)

/-! ## The bipyramid -/

variable {x y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s G u K N v F' I X Z τ : ℝ}

/-- The inequalities of `SelectedLabel.Label` without `m ≤ b s0`. -/
structure Inequalities (a b m i d f J c k H s0 s1 : ℝ) : Prop extends ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1 where
  a1 : 1 < a
  u : f * (a - 1) < m * (1 - i)
  fim : i * m ≤ f
  wide : m - b * s1 < a - 1
  bal : d + 1 < i + f
  Jc : 1 ≤ J + c
  s01 : s1 < s0
  s0' : s0 < 1
  H1 : H < 1

theorem Inequalities.of_label (L : SelectedLabel.Label a b m i d f J c k H s0 s) : Inequalities a b m i d f J c k H s0 s :=
  ⟨L.toNumbers, L.a1, L.u, L.fim, L.wide, L.bal, L.Jc, L.s01, L.s0', L.H1⟩

/-- `α p + β e + γ g`. -/
noncomputable def vec (x : Fin 7 → ℝ³) (α β γ : ℝ) : ℝ³ := α • (x 5 - x 3) + β • (x 4 - x 3) + γ • (x 6 - x 3)

/-- The values of the ten faces on `α p + β e + γ g`, up to positive factors. -/
noncomputable def form (b m H s0 s G u K N v F' I α β γ : ℝ) : Fin 10 → ℝ :=
  ![α + β * (s * G) + γ * G, α + β * u + γ * K, -(m / b) * β - γ, -γ, α + β + γ * F', H * α + s0 * β + γ, N * α + v * β + γ, -α - β / b, -α, I * α + β + γ]

theorem face_sg (C : Coords x U V a b m i d f J c k H s0 s G u K N v F' I) (sg : Fin 10 → ℝ) {α β γ : ℝ}
    (h : ∀ n, 0 < sg n * form b m H s0 s G u K N v F' I α β γ n) (n : Fin 10) : 0 < sg n * ⟪F U V n, vec x α β γ⟫ := by
  obtain ⟨q, q0, val⟩ := C.val
  rw [show ⟪F U V n, vec x α β γ⟫ = q n * form b m H s0 s G u K N v F' I α β γ n from val α β γ n, mul_left_comm]
  exact mul_pos (q0 n) (h n)

theorem vec_ne (C : Coords x U V a b m i d f J c k H s0 s G u K N v F' I) (b0 : 0 < b) (m0 : 0 < m) {α β γ : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    vec x α β γ ≠ 0 := by
  intro e
  obtain ⟨q, q0, val⟩ := C.val
  have z : ∀ n, form b m H s0 s G u K N v F' I α β γ n = 0 := fun n => by
    have h : ⟪F U V n, vec x α β γ⟫ = q n * form b m H s0 s G u K N v F' I α β γ n := val α β γ n
    rw [e, inner_zero_right] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (q0 n).ne'
  have z2 : -(m / b) * β - γ = 0 := z 2
  have z3 : -γ = 0 := z 3
  have z8 : -α = 0 := z 8
  rcases h with h | h
  · exact h (neg_eq_zero.1 z8)
  · have : (m / b) * β = 0 := by linarith
    exact h ((mul_eq_zero.1 this).resolve_left (div_pos m0 b0).ne')

/-- The diagonal `13` of the first outline is in front of `56`, and the cone of their differences. -/
theorem coneK (W : Ring x U V a b m i d f J c k) {α β γ : ℝ} (β0 : β ≤ 0) (h1 : α ≤ -β * (i / d)) (h2 : γ ≤ -β * (f / d))
    (h3 : α + γ ≤ -β * ((i + f - 1) / d)) : InCone (x 1) (x 3) (x 5) (x 6) (vec x α β γ) := by
  have d0 := W.d0
  refine InCone.of_base (o := x 3) (-β / d) (-β * ((i + f - 1) / d) - (α + γ)) (-β * (i / d) - α) (-β * (f / d) - γ)
    (div_nonneg (neg_nonneg.2 β0) d0.le) (sub_nonneg.2 h3) (sub_nonneg.2 h1) (sub_nonneg.2 h2) (by field_simp; ring) ?_
  have e : (-β / d) • (x 1 - x 3) = (-β * (i / d)) • (x 5 - x 3) + β • (x 4 - x 3) + (-β * (f / d)) • (x 6 - x 3) := by
    rw [W.hB]
    have e1 : -β / d * i = -β * (i / d) := by ring
    have e2 : -β / d * d = -β := by field_simp
    have e3 : -β / d * f = -β * (f / d) := by ring
    simp only [smul_add, smul_sub, smul_smul, e1, e2, e3]
    module
  rw [e, sub_self, smul_zero, vec]
  module

theorem numbers (W : Ring x U V a b m i d f J c k) (L : Inequalities a b m i d f J c k H s0 s) (b1 : 1 < b) (Zr : m ≤ b * s0 - H) :
    ∃ G u K N v F' I : ℝ, Coords x U V a b m i d f J c k H s0 s G u K N v F' I ∧ Facts a b m i d f J c k H s0 s G u K N v F' I := by
  obtain ⟨G, E, K, N, v, F', I, C⟩ := coords W L.toNumbers
  obtain ⟨u0, KG, uG, -⟩ := ApexEdgeRows.tip W C L.u
  obtain ⟨-, -, m0, k0, i0, di, L0, -⟩ := W.pos
  exact ⟨G, E, K, N, v, F', I, C, ⟨L.a1, b1, m0, i0, W.d0, W.c0, k0, W.iJ, W.J1, di, sub_pos.1 L0, L.K, L.e1, L.e2, L.s10, L.s01, L.s0', L.H1, L.mb, L.v1, L.u,
    L.fim, L.wide, L.bal, L.Jc, C.G0, C.G1, C.A0, C.B0, C.C1, C.B1, C.C6, C.B6, C.hF, C.hI, u0, KG, uG, Zr⟩⟩

/-- A view of the first cell: the outline is `1 5 3 6`, the diagonal `13` is in front. -/
theorem rises_X (W : Ring x U V a b m i d f J c k) (C : Coords x U V a b m i d f J c k H s0 s G u K N v F' I)
    (A : Facts a b m i d f J c k H s0 s G u K N v F' I) {z x0 : ℝ} (h : InX b s G u K N v x0 z) (τ0 : 0 < τ) {dir : ℝ³}
    (c : InCone (x 1) (x 3) (x 5) (x 6) dir) (dir0 : dir ≠ 0) : RisesInView x (τ • vec x x0 (-1) z) dir := by
  obtain ⟨zs, zm⟩ := A.InX_z h
  obtain ⟨X0, Z0, bx, up, l1, l2⟩ := h
  have b0 := A.b0
  have G0 := A.G0
  have xb : x0 < 1 / b := by rw [lt_div_iff₀ b0, mul_comm]; exact bx
  have ib : 1 / b < 1 := (div_lt_one b0).2 A.b1
  have zr : z < m / b := by rw [lt_div_iff₀ b0, mul_comm]; exact zm
  have xz : x0 + z < s := by
    have h1 := mul_le_mul_of_nonneg_left (le_refl x0) G0.le
    have h2 := mul_lt_of_lt_one_left X0 A.G1
    have h3 : G * (x0 + z) < G * s := by linarith
    exact lt_of_mul_lt_mul_left h3 G0.le
  have V0 : H * x0 + z < s0 := by
    have := mul_lt_of_lt_one_left X0 A.H1
    linarith [A.s01]
  have V4 : I * x0 + z < 1 := by
    have := mul_lt_mul_of_pos_right A.IH X0
    linarith [A.s0']
  have zF := mul_nonpos_of_nonneg_of_nonpos Z0.le A.F0
  have sg : ∀ n, 0 < (![-1, 1, 1, -1, -1, -1, 1, 1, -1, -1] : Fin 10 → ℝ) n * form b m H s0 s G u K N v F' I x0 (-1) z n := by
    intro n
    fin_cases n <;> simp [form, neg_div] <;> rw [one_div] at * <;> nlinarith
  have pos : ∀ n, 0 < (![-1, 1, 1, -1, -1, -1, 1, 1, -1, -1] : Fin 10 → ℝ) n * ⟪F U V n, τ • vec x x0 (-1) z⟫ := fun n => by
    rw [real_inner_smul_right, mul_left_comm]
    exact mul_pos τ0 (face_sg C _ sg n)
  have ne : τ • vec x x0 (-1) z ≠ 0 := smul_ne_zero τ0.ne' (vec_ne C b0 A.m0 (.inr (by norm_num)))
  have ho : HasOutline x (τ • vec x x0 (-1) z) ![1, 5, 3, 6] := by
    refine StoppedWall.outline_of W ne _ ![1, 2, 7, 6] ![0, 3, 8, 5] (fun j => ?_) (fun j => ?_) (by decide)
    · have h1 := pos 1
      have h2 := pos 2
      have h7 := pos 7
      have h6 := pos 6
      fin_cases j
      exacts [by simpa using h1, by simpa using h2, by simpa using h7, by simpa using h6]
    · have h0 := pos 0
      have h3 := pos 3
      have h8 := pos 8
      have h5 := pos 5
      fin_cases j
      exacts [by simpa using h0, by simpa using h3, by simpa using h8, by simpa using h5]
  -- where the diagonals cross
  have L : x0 + z < (i + f - 1) / d := by
    have h1 := mul_pos (sub_pos.2 A.H1) (div_pos A.i0 A.d0)
    rw [A.L_eq]; linarith [A.s01]
  obtain ⟨S, hS⟩ : ∃ S, S = i + f - d * (x0 + z) := ⟨_, rfl⟩
  have S1 : 1 < S := by
    have := (lt_div_iff₀ A.d0).1 L
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / S := ⟨_, rfl⟩
  have κ0 : 0 < κ := hκ ▸ one_div_pos.2 (zero_lt_one.trans S1)
  have κ1 : κ < 1 := hκ ▸ (div_lt_one (zero_lt_one.trans S1)).2 S1
  have κS : κ * (i + f - d * (x0 + z)) = 1 := by rw [← hS, hκ]; exact one_div_mul_cancel (zero_lt_one.trans S1).ne'
  refine rises_front (lam := 1 - κ) (mu := κ * (f - d * z)) (t := κ * d / τ) ho (by decide) (sub_pos.2 κ1) (by linarith)
    (div_nonneg (mul_nonneg κ0.le A.d0.le) τ0.le) ?_ c dir0
  show (1 - (1 - κ)) • x 1 + (1 - κ) • x 3 - ((1 - κ * (f - d * z)) • x 5 + (κ * (f - d * z)) • x 6) = (κ * d / τ) • τ • vec x x0 (-1) z
  have et : κ * d / τ * τ = κ * d := div_mul_cancel₀ _ τ0.ne'
  have em : 1 - κ * (f - d * z) = κ * (i - d * x0) := by linear_combination (-1 : ℝ) * κS
  have eB : x 1 = x 3 + (i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3)) := by rw [← W.hB]; module
  rw [smul_smul, et, em, vec, eB]
  have e2 : (1 - κ) • x 3 = (1 - κ) • x 3 := rfl
  have e3 : κ * (f - d * z) = 1 - κ * (i - d * x0) := by linear_combination κS
  rw [e3]
  have e4 : κ * f = 1 - κ * (i - d * x0) + κ * d * z := by linear_combination κS
  match_scalars <;> first | ring1 | linear_combination κS | linear_combination (-1 : ℝ) * κS

/-- The point where the diagonals `02` and `56` cross in the view `-T`. -/
theorem cross_Y (W : Ring x U V a b m i d f J c k) (A : Facts a b m i d f J c k H s0 s G u K N v F' I) (h : InY b m H s0 N v F' I X Z) :
    ∃ lam mu t D : ℝ, 0 < lam ∧ lam < 1 ∧ 0 < D ∧ t * D = -(b / a) * (J + k + c * ((m - a + 1) / b) - 1) ∧
      (1 - lam) • x 0 + lam • x 2 - ((1 - mu) • x 5 + mu • x 6) = t • vec x (-X) 1 (-Z) := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := h
  have b0 := A.b0
  have a0 : 0 < a := zero_lt_one.trans A.a1
  have XB : 1 / b < X := by rw [div_lt_iff₀ b0, mul_comm]; exact h1
  have X0 : 0 < X := (one_div_pos.2 b0).trans XB
  obtain ⟨N1, hN1⟩ : ∃ t, t = J + k + c * (X + Z) - 1 := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ t, t = (a + b * (X + Z) - 1 - m) / a := ⟨_, rfl⟩
  have N10 : 0 < N1 := by
    have h4 := mul_lt_mul_of_pos_right A.H1 X0
    have h5 : 0 < X + Z - s0 := by linarith
    have h6 := mul_pos A.c0 h5
    have h7 : 0 ≤ J * (1 - H) := mul_nonneg (A.i0.trans A.iJ).le (sub_nonneg.2 A.H1.le)
    have e : N1 = J * (1 - H) + c * (X + Z - s0) := by rw [hN1]; linear_combination A.e1
    linarith
  have N20 : 0 < N2 := by
    rw [hN2]
    refine div_pos ?_ a0
    have : b * (X + Z) = b * X + b * Z := by ring
    linarith [A.a1]
  have D0 : 0 < N1 + N2 := add_pos N10 N20
  obtain ⟨lam, hl⟩ : ∃ t, t = N1 / (N1 + N2) := ⟨_, rfl⟩
  have lD : lam * (N1 + N2) = N1 := by rw [hl]; exact div_mul_cancel₀ _ D0.ne'
  have l0 : 0 < lam := hl ▸ div_pos N10 D0
  have l1 : lam < 1 := hl ▸ (div_lt_one D0).2 (by linarith)
  obtain ⟨t, ht⟩ : ∃ t, t = (1 - lam) * c - lam * (b / a) := ⟨_, rfl⟩
  refine ⟨lam, (1 - lam) * k + lam * (m / a) + t * Z, t, N1 + N2, l0, l1, D0, ?_, ?_⟩
  · have e : (b / a) * (J + k + c * ((m - a + 1) / b) - 1) = (b / a) * N1 - c * N2 := by
      rw [hN1, hN2]; field_simp; ring
    rw [neg_mul, e, ht]
    linear_combination (-(c + b / a)) * lD
  · have eA : x 0 = x 3 + (J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3)) := by rw [← W.hA]; module
    have eC : x 2 = x 3 + (a⁻¹ • (x 5 - x 3) - (b / a) • (x 4 - x 3) + (m / a) • (x 6 - x 3)) := by
      have : a⁻¹ • (x 5 - x 3) - (b / a) • (x 4 - x 3) + (m / a) • (x 6 - x 3) = x 2 - x 3 := by
        rw [W.hm, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_sub, ← smul_add]
        have : a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) = a • (x 2 - x 3) := by module
        rw [this, inv_smul_smul₀ a0.ne']
      rw [this]; module
    have key : (1 - lam) * J + lam * a⁻¹ - 1 + ((1 - lam) * k + lam * (m / a) + t * Z) + t * X = 0 := by
      have e2 : N2 = 1 + (b / a) * (X + Z) - (1 + m) * a⁻¹ := by rw [hN2]; field_simp; ring
      have e3 : (1 - lam) * N1 - lam * N2 = 0 := by linear_combination (-1 : ℝ) * lD
      rw [ht]
      linear_combination e3 - (1 - lam) * hN1 + lam * e2
    rw [vec, eA, eC]
    match_scalars <;> first | ring1 | linear_combination key | linear_combination (-1 : ℝ) * key | linear_combination (-1 : ℝ) * key + ht | linear_combination (-1 : ℝ) * ht

/-- A view `-T` with `T` in the second cell has the outline `0 5 2 6`. -/
theorem outline_Y (W : Ring x U V a b m i d f J c k) (C : Coords x U V a b m i d f J c k H s0 s G u K N v F' I)
    (A : Facts a b m i d f J c k H s0 s G u K N v F' I) (h : InY b m H s0 N v F' I X Z) : HasOutline x (vec x (-X) 1 (-Z)) ![0, 5, 2, 6] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have b0 := A.b0
  have XB : 1 / b < X := by rw [div_lt_iff₀ b0, mul_comm]; exact h1
  have X0 : 0 < X := (one_div_pos.2 b0).trans XB
  have ZB : m / b < Z := by rw [div_lt_iff₀ b0, mul_comm]; exact h2
  have sm : s < m / b := (lt_div_iff₀ b0).2 (by linarith [A.mb])
  have sZ := sm.trans ZB
  have Z0 := A.s10.trans sZ
  have U0 : s * G < X + Z * G := by
    have := mul_lt_mul_of_pos_right sZ A.G0
    linarith
  have U1 : u < X + Z * K := by
    have := mul_lt_mul_of_pos_left sZ A.Kpos
    linarith [A.uKs]
  have sg : ∀ n, 0 < (![-1, -1, 1, 1, 1, -1, -1, 1, 1, 1] : Fin 10 → ℝ) n * form b m H s0 s G u K N v F' I (-X) 1 (-Z) n := by
    intro n
    fin_cases n <;> simp [form] <;> rw [one_div] at XB <;> nlinarith
  have pos := face_sg C _ sg
  refine StoppedWall.outline_of W (vec_ne C b0 A.m0 (.inr one_ne_zero)) _ ![4, 2, 7, 9] ![0, 1, 6, 5] (fun j => ?_) (fun j => ?_) (by decide)
  · have h4 := pos 4
    have h2 := pos 2
    have h7 := pos 7
    have h9 := pos 9
    fin_cases j
    exacts [by simpa using h4, by simpa using h2, by simpa using h7, by simpa using h9]
  · have h0 := pos 0
    have h1 := pos 1
    have h6 := pos 6
    have h5 := pos 5
    fin_cases j
    exacts [by simpa using h0, by simpa using h1, by simpa using h6, by simpa using h5]

/-- `δ ≤ 0`: the diagonal `02` is in front in the view `-T`. -/
theorem rises_Y_front (W : Ring x U V a b m i d f J c k) (C : Coords x U V a b m i d f J c k H s0 s G u K N v F' I)
    (A : Facts a b m i d f J c k H s0 s G u K N v F' I) (h : InY b m H s0 N v F' I X Z) (δ0 : J + k + c * ((m - a + 1) / b) - 1 ≤ 0) {dir : ℝ³}
    (cn : InCone (x 0) (x 2) (x 5) (x 6) dir) (dir0 : dir ≠ 0) : RisesInView x (vec x (-X) 1 (-Z)) dir := by
  obtain ⟨lam, mu, t, D, l0, l1, D0, tD, e⟩ := cross_Y W A h
  have t0 : 0 ≤ t := by
    refine nonneg_of_mul_nonneg_left (tD ▸ ?_) D0
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (div_pos A.b0 (zero_lt_one.trans A.a1)).le) δ0
  exact rises_front (outline_Y W C A h) (by decide) l0 l1 t0 e cn dir0

/-- `δ ≥ 0`: the diagonal `56` is in front in the view `-T`. -/
theorem rises_Y_back (W : Ring x U V a b m i d f J c k) (C : Coords x U V a b m i d f J c k H s0 s G u K N v F' I)
    (A : Facts a b m i d f J c k H s0 s G u K N v F' I) (h : InY b m H s0 N v F' I X Z) (δ0 : 0 ≤ J + k + c * ((m - a + 1) / b) - 1) {dir : ℝ³}
    (cn : InCone (x 5) (x 6) (x 2) (x 0) dir) (dir0 : dir ≠ 0) : RisesInView x (vec x (-X) 1 (-Z)) dir := by
  obtain ⟨lam, mu, t, D, l0, l1, D0, tD, e⟩ := cross_Y W A h
  have t0 : t ≤ 0 := by
    refine nonpos_of_mul_nonpos_left (tD ▸ ?_) D0
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (div_pos A.b0 (zero_lt_one.trans A.a1)).le) δ0
  exact rises_back (outline_Y W C A h) (by decide) l0 l1 t0 e cn dir0

/-- The sandwich: `T - v` is in the cone at `v'`, and `v' - T` is in the cone at `v`. So only the view `-T` with `v' - v` is left. -/
theorem sandwich (W : Ring x U V a b m i d f J c k) (C : Coords x U V a b m i d f J c k H s0 s G u K N v F' I)
    (A : Facts a b m i d f J c k H s0 s G u K N v F' I) {x1 z1 x2 z2 : ℝ} (h1 : InX b s G u K N v x1 z1) (h2 : InX b s G u K N v x2 z2)
    (hY : InY b m H s0 N v F' I X Z) (τ0 : 0 < τ) (τ1 : τ < 1) (xX : x2 ≤ X) (zZ : z2 ≤ Z)
    (s1 : X - τ * x1 ≤ (1 - τ) * (i / d)) (s2 : Z - τ * z1 ≤ (1 - τ) * (f / d)) (s3 : (X - τ * x1) + (Z - τ * z1) ≤ (1 - τ) * ((i + f - 1) / d))
    (R : RisesInView x (vec x (-X) 1 (-Z)) (vec x (x2 - τ * x1) (-(1 - τ)) (z2 - τ * z1))) : IsLocallyRupert (univ.image x) := by
  have b0 := A.b0
  have d0 := A.d0
  have x2X : x2 < X := by
    have h3 : b * x2 < b * X := h2.2.2.1.trans hY.1
    exact lt_of_mul_lt_mul_left h3 b0.le
  have e0 : vec x x2 (-1) z2 - τ • vec x x1 (-1) z1 = vec x (x2 - τ * x1) (-(1 - τ)) (z2 - τ * z1) := by
    simp only [vec]; module
  have e1 : vec x X (-1) Z - τ • vec x x1 (-1) z1 = vec x (X - τ * x1) (-(1 - τ)) (Z - τ * z1) := by
    simp only [vec]; module
  have e2 : vec x x2 (-1) z2 - vec x X (-1) Z = vec x (x2 - X) 0 (z2 - Z) := by
    simp only [vec]; module
  have e3 : -vec x X (-1) Z = vec x (-X) 1 (-Z) := by simp only [vec]; module
  have ne : vec x (x2 - τ * x1) (-(1 - τ)) (z2 - τ * z1) ≠ 0 := vec_ne C b0 A.m0 (.inr (by linarith))
  refine three (v := τ • vec x x1 (-1) z1) (v' := vec x x2 (-1) z2) (T := vec x X (-1) Z) (by rwa [e0, e3]) ?_ ?_ (.inl (by rwa [e0]))
  · have h := rises_X W C A h2 (τ := 1) one_pos (dir := vec x (X - τ * x1) (-(1 - τ)) (Z - τ * z1))
      (coneK W (by linarith) (by rwa [neg_neg]) (by rwa [neg_neg]) (by rwa [neg_neg])) (vec_ne C b0 A.m0 (.inr (by linarith)))
    rwa [one_smul, ← e1] at h
  · rw [e2]
    have h3 := mul_nonneg (show (0 : ℝ) ≤ 0 from le_rfl) (div_pos A.i0 d0).le
    exact rises_X W C A h1 τ0 (coneK W le_rfl (by simpa using xX) (by simpa using zZ) (by simp; linarith))
      (vec_ne C b0 A.m0 (.inl (by linarith)))

/-! ## The three cases -/

/-- **`δ < 0`** (here `δ = J + k + c (m - a + 1) / b - 1`): the solid is locally Rupert. -/
theorem of_delta_neg (W : Ring x U V a b m i d f J c k) (L : Inequalities a b m i d f J c k H s0 s) (b1 : 1 < b) (Zr : m ≤ b * s0 - H)
    (δ0 : J + k + c * ((m - a + 1) / b) - 1 < 0) : IsLocallyRupert (univ.image x) := by
  obtain ⟨G, u, K, N, v, F', I, C, A⟩ := numbers W L b1 Zr
  obtain ⟨x1, z1, h, sq, X, Z, e, e0, e1, hY, xX, zZ, s1, s2, s3⟩ := A.plan_neg
  have b0 := A.b0
  have a0 : 0 < a := zero_lt_one.trans A.a1
  have ρ : 0 < 1 - e := sub_pos.2 e1
  refine sandwich W C A h h hY e0 e1 xX zZ s1.le s2.le s3.le ?_
  obtain ⟨q, hq⟩ : ∃ q, q = (m - a + 1) / b := ⟨_, rfl⟩
  have bq : b * q = m - a + 1 := by rw [hq]; exact mul_div_cancel₀ _ b0.ne'
  rw [← hq] at sq δ0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = J + k + c * q - 1 := ⟨_, rfl⟩
  rw [← hδ] at δ0
  obtain ⟨α, hα⟩ : ∃ α, α = (1 - e) * (x1 + z1 - q) / δ := ⟨_, rfl⟩
  have αδ : α * δ = (1 - e) * (x1 + z1 - q) := by rw [hα]; exact div_mul_cancel₀ _ δ0.ne
  have α0 : 0 < α := hα ▸ div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ρ (sub_neg.2 sq)) δ0
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (a / b) * ((1 - e) + c * α) := ⟨_, rfl⟩
  have γ0 : 0 < γ := hγ ▸ mul_pos (div_pos a0 b0) (add_pos ρ (mul_pos A.c0 α0))
  have γa : γ / a = ((1 - e) + c * α) / b := by rw [hγ]; field_simp
  have J0 : 0 < J := A.i0.trans A.iJ
  have xb : x1 < 1 / b := by rw [lt_div_iff₀ b0, mul_comm]; exact h.2.2.1
  have zr : z1 < m / b := by rw [lt_div_iff₀ b0, mul_comm]; exact (A.InX_z h).2
  obtain ⟨PP, hP⟩ : ∃ t, t = J * α + γ / a - (1 - e) * x1 := ⟨_, rfl⟩
  obtain ⟨QQ, hQ⟩ : ∃ t, t = k * α + m * (γ / a) - (1 - e) * z1 := ⟨_, rfl⟩
  have P0 : 0 ≤ PP := by
    have e' : PP = α * (J + c / b) + (1 - e) * (1 / b - x1) := by rw [hP, γa]; ring
    rw [e']
    exact add_nonneg (mul_pos α0 (add_pos J0 (div_pos A.c0 b0))).le (mul_pos ρ (sub_pos.2 xb)).le
  have Q0 : 0 ≤ QQ := by
    have e' : QQ = α * (k + c * (m / b)) + (1 - e) * (m / b - z1) := by rw [hQ, γa]; ring
    rw [e']
    exact add_nonneg (mul_pos α0 (add_pos A.k0 (mul_pos A.c0 (div_pos A.m0 b0)))).le (mul_pos ρ (sub_pos.2 zr)).le
  have sum : α + γ = PP + QQ := by
    have qb : q = (m - a + 1) / b := hq
    have e' : PP + QQ - (α + γ) = α * δ - (1 - e) * (x1 + z1 - q) := by
      rw [hP, hQ, hδ, γa, qb, hγ]; field_simp; ring
    linarith
  have cn : InCone (x 0) (x 2) (x 5) (x 6) (vec x (x1 - e * x1) (-(1 - e)) (z1 - e * z1)) := by
    refine InCone.of_base (o := x 3) α γ PP QQ α0.le γ0.le P0 Q0 sum ?_
    have eC : γ • (x 2 - x 3) = (γ / a) • (x 5 - x 3) - (b * (γ / a)) • (x 4 - x 3) + (m * (γ / a)) • (x 6 - x 3) := by
      have h1 : γ = γ / a * a := (div_mul_cancel₀ _ a0.ne').symm
      conv_lhs => rw [h1, mul_smul]
      rw [W.hm]
      module
    have bg : b * (γ / a) = (1 - e) + c * α := by rw [γa]; field_simp
    rw [eC, bg, W.hA, vec, hP, hQ]
    module
  exact rises_Y_front W C A hY (hq ▸ hδ ▸ δ0.le) cn (vec_ne C b0 A.m0 (.inr (by linarith)))

/-- **`δ = 0`:** the diagonals `02` and `56` meet in space, so the solid is locally Rupert. -/
theorem of_delta_zero (W : Ring x U V a b m i d f J c k) (L : Inequalities a b m i d f J c k H s0 s) (b1 : 1 < b) (Zr : m ≤ b * s0 - H)
    (δ0 : J + k + c * ((m - a + 1) / b) - 1 = 0) : IsLocallyRupert (univ.image x) := by
  obtain ⟨G, u, K, N, v, F', I, C, A⟩ := numbers W L b1 Zr
  obtain ⟨e, hY⟩ := A.y_point.exists
  have ne : vec x (J - 1) c k ≠ 0 := vec_ne C A.b0 A.m0 (.inr A.c0.ne')
  have ex : x 0 - x 5 = vec x (J - 1) c k := by
    have eA : x 0 = x 3 + (J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3)) := by rw [← W.hA]; module
    rw [eA, vec]; module
  have r1 : RisesInView x (vec x (-(1 / b + e)) 1 (-(s0 - H / b + (|H| + 1) * e))) (x 0 - x 5) :=
    rises_Y_front W C A hY δ0.le ⟨1, 0, 1, 0, zero_le_one, le_rfl, zero_le_one, le_rfl, rfl, by module⟩ (ex ▸ ne)
  have r2 : RisesInView x (vec x (-(1 / b + e)) 1 (-(s0 - H / b + (|H| + 1) * e))) (x 5 - x 0) :=
    rises_Y_back W C A hY δ0.ge ⟨1, 0, 0, 1, zero_le_one, le_rfl, le_rfl, zero_le_one, by ring, by module⟩
      (by rw [← neg_sub, neg_ne_zero]; exact ex ▸ ne)
  by_contra hL
  have p1 := r1.pos hL (ex ▸ ne)
  have p2 := r2.pos hL (by rw [← neg_sub, neg_ne_zero]; exact ex ▸ ne)
  rw [← neg_sub, inner_neg_left] at p2
  linarith

/-- **`δ > 0`**, with `m > a f` and the inequality `eight`: the solid is locally Rupert. -/
theorem of_delta_pos (W : Ring x U V a b m i d f J c k) (L : Inequalities a b m i d f J c k H s0 s) (b1 : 1 < b) (Zr : m ≤ b * s0 - H)
    (δ0 : 0 < J + k + c * ((m - a + 1) / b) - 1) (am : a * f < m)
    (eight : d * (1 - J) * (b * (s0 - s) + 1 - H) * (b - a * d) < b * c * (1 - i) * (s * (b - a * d) - (1 - a * i + (m - a * f)))) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨G, u, K, N, v, F', I, C, A⟩ := numbers W L b1 Zr
  obtain ⟨ρ, x1, z1, x2, z2, X, Z, ρ0, ρ1, h1, h2, hY, xX, zZ, s1, s2, s3, sum, l0, l1⟩ := A.plan_pos am eight
  have b0 := A.b0
  have c0 := A.c0
  have τ : 1 - (1 - ρ) = ρ := sub_sub_cancel _ _
  refine sandwich W C A h1 h2 hY (τ := 1 - ρ) (sub_pos.2 ρ1) (by linarith) xX zZ (by rw [τ]; exact s1.le) (by rw [τ]; exact s2.le)
    (by rw [τ]; exact s3.le) ?_
  rw [τ]
  obtain ⟨lam, hl⟩ : ∃ t, t = J + c * (x2 - (1 - ρ) * x1) / ρ := ⟨_, rfl⟩
  have J0 : 0 < J := A.i0.trans A.iJ
  have lam0 : 0 ≤ lam := hl ▸ add_nonneg J0.le (div_nonneg (mul_pos c0 l0).le ρ0.le)
  have lam1 : lam ≤ 1 := by
    have h : c * (x2 - (1 - ρ) * x1) / ρ ≤ 1 - J := by
      rw [div_le_iff₀ ρ0]; linarith
    linarith
  have cl : ρ / c * (lam - J) = x2 - (1 - ρ) * x1 := by
    rw [hl]; field_simp; ring
  have cn : InCone (x 5) (x 6) (x 2) (x 0) (vec x (x2 - (1 - ρ) * x1) (-ρ) (z2 - (1 - ρ) * z1)) := by
    have rc : 0 ≤ ρ / c := (div_pos ρ0 c0).le
    refine InCone.of_base (o := x 3) (ρ / c * lam) (ρ / c * (1 - lam)) 0 (ρ / c) (mul_nonneg rc lam0) (mul_nonneg rc (sub_nonneg.2 lam1)) le_rfl rc
      (by ring) ?_
    have eg : z2 - (1 - ρ) * z1 = ρ / c * (1 - lam) - ρ / c * k := by
      have h : ρ / c * (1 - J - k) = ρ * ((1 - J - k) / c) := by ring
      linear_combination sum + cl - h
    have ee : ρ / c * c = ρ := div_mul_cancel₀ _ c0.ne'
    have ep : x2 - (1 - ρ) * x1 = ρ / c * lam - ρ / c * J := by rw [← cl]; ring
    rw [vec, W.hA, eg, ep]
    simp only [smul_add, smul_smul, ee]
    module
  exact rises_Y_back W C A hY δ0.le cn (vec_ne C b0 A.m0 (.inr (by linarith)))

/-- **The three cases together:** `δ ≤ 0`, or `m > a f` and the inequality `eight`. -/
theorem isLocallyRupert_of_cancel (W : Ring x U V a b m i d f J c k) (L : Inequalities a b m i d f J c k H s0 s) (b1 : 1 < b) (Zr : m ≤ b * s0 - H)
    (h : J + k + c * ((m - a + 1) / b) - 1 ≤ 0 ∨ a * f < m ∧
      d * (1 - J) * (b * (s0 - s) + 1 - H) * (b - a * d) < b * c * (1 - i) * (s * (b - a * d) - (1 - a * i + (m - a * f)))) :
    IsLocallyRupert (univ.image x) := by
  rcases lt_trichotomy (J + k + c * ((m - a + 1) / b) - 1) 0 with δ | δ | δ
  · exact of_delta_neg W L b1 Zr δ
  · exact of_delta_zero W L b1 Zr δ
  · rcases h with h | ⟨am, eight⟩
    · exact absurd δ (not_lt.2 h)
    · exact of_delta_pos W L b1 Zr δ am eight

/-! ## The missing outline `3 5 0 6` -/

/-- With `0 < H` and without the outline `3 5 0 6`, `H X + m / b ≤ s0` for all `X` with `b X ≤ 1` and `X ≤ 1 - F' m / b`. -/
private theorem missing {E : ℝ} (W : Ring x U V a b m i d f J c k) (C : Coords x U V a b m i d f J c k H s0 s G E K N v F' I)
    (s10 : 0 < s) (mb : b * s < m) (s00 : s0 < 1) (IH : I < H) (rs : m / b ≤ s0) (F0 : F' ≤ 0) (H0 : 0 < H)
    (no : ¬ ∃ w, Cen x 3 0 5 6 w) {X : ℝ} (bX : b * X ≤ 1) (XF : X ≤ 1 - m / b * F') : H * X + m / b ≤ s0 := by
  obtain ⟨-, b0, m0, -⟩ := W.pos
  have G0 := C.G0
  refine not_lt.1 fun h => no ?_
  obtain ⟨r, hr⟩ : ∃ r, r = m / b := ⟨_, rfl⟩
  rw [← hr] at h XF rs
  have r0 : 0 < r := hr ▸ div_pos m0 b0
  have sr : s < r := hr ▸ (lt_div_iff₀ b0).2 (by linarith)
  obtain ⟨X', hX⟩ : ∃ z, z = (s0 - r) / H := ⟨_, rfl⟩
  have HX : H * X' = s0 - r := by rw [hX, mul_div_cancel₀ _ H0.ne']
  have X'0 : 0 ≤ X' := hX ▸ div_nonneg (sub_nonneg.2 rs) H0.le
  have X'X : X' < X := lt_of_mul_lt_mul_left (a := H) (by linarith) H0.le
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ, 0 < δ ∧ δ ≤ (X - X') / 2 ∧ H * δ ≤ (1 - s0) / 2 := by
    refine ⟨min ((X - X') / 2) ((1 - s0) / 2 / H), lt_min (by linarith) (div_pos (by linarith) H0), min_le_left _ _, ?_⟩
    have := mul_le_mul_of_nonneg_left (min_le_right ((X - X') / 2) ((1 - s0) / 2 / H)) H0.le
    rwa [mul_div_cancel₀ _ H0.ne'] at this
  obtain ⟨τ, τ0, τ1, τ2, τ3⟩ : ∃ τ, 0 < τ ∧ τ < H * δ ∧ τ * (1 - F') < δ ∧ τ < r - s := by
    have F1 : 0 < 1 - F' := by linarith
    have p1 : 0 < H * δ := mul_pos H0 δ0
    have p2 : 0 < δ / (1 - F') := div_pos δ0 F1
    have p3 : 0 < r - s := sub_pos.2 sr
    refine ⟨min (min (H * δ) (δ / (1 - F'))) (r - s) / 2, half_pos (lt_min (lt_min p1 p2) p3),
      lt_of_lt_of_le (half_lt_self (lt_min (lt_min p1 p2) p3)) ((min_le_left _ _).trans (min_le_left _ _)), ?_,
      lt_of_lt_of_le (half_lt_self (lt_min (lt_min p1 p2) p3)) (min_le_right _ _)⟩
    exact (lt_div_iff₀ F1).1 (lt_of_lt_of_le (half_lt_self (lt_min (lt_min p1 p2) p3)) ((min_le_left _ _).trans (min_le_right _ _)))
  have x0 : 0 < X' + δ := by linarith
  have xX : X' + δ < X := by linarith
  have τF : τ * F' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos τ0.le F0
  have e : H * (X' + δ) = s0 - r + H * δ := by rw [mul_add, HX]
  refine cen_of W C (X := X' + δ) (Z := r - τ) x0 ?_ (by linarith) (by rw [← hr]; linarith) ?_ ?_ (by linarith) ?_
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left xX b0) bX
  · have h1 := mul_lt_mul_of_pos_right (show s < r - τ by linarith) G0
    linarith
  · have h1 : (r - τ) * F' = r * F' - τ * F' := by ring
    have h2 : τ * (1 - F') = τ - τ * F' := by ring
    linarith
  · have h1 := mul_lt_mul_of_pos_right IH x0
    linarith

/-- **Without the outline `3 5 0 6`** the point `(1 / b, s0 - H / b)` is not below the face `125`: `m ≤ b s0 - H`. -/
theorem le_of_no_cen (W : Ring x U V a b m i d f J c k) (L : SelectedLabel.Label a b m i d f J c k H s0 s) (b1 : 1 < b)
    (no : ¬ ∃ w, Cen x 3 0 5 6 w) : m ≤ b * s0 - H := by
  rcases le_or_gt H 0 with H0 | H0
  · linarith [L.Ec]
  obtain ⟨G, E, K, N, v, F', I, C⟩ := coords W L.toNumbers
  obtain ⟨-, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have IH : I < H := by
    have h : J * (H - I) = c * (1 - s0) := by linear_combination L.e1 - C.hI
    have h1 : 0 < J * (H - I) := h ▸ mul_pos W.c0 (sub_pos.2 L.s0')
    exact sub_pos.1 (pos_of_mul_pos_right h1 J0.le)
  have F0 : F' ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := k) ?_ k0
    rw [C.hF]; linarith [L.Jc]
  have rs : m / b ≤ s0 := by rw [div_le_iff₀ b0]; linarith [L.Ec]
  have bX : b * (1 / b) ≤ 1 := (mul_one_div_cancel b0.ne').le
  have XF : 1 / b ≤ 1 - m / b * F' := by
    have h1 : 1 / b ≤ 1 := ((div_lt_one b0).2 b1).le
    linarith [mul_nonpos_of_nonneg_of_nonpos (div_pos m0 b0).le F0]
  have h := missing W C L.s10 L.mb L.s0' IH rs F0 H0 no bX XF
  have e : H * (1 / b) + m / b = (H + m) / b := by ring
  rw [e, div_le_iff₀ b0] at h
  linarith

end MinimalityExtra.ThreeViews
