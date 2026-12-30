module

public import MinimalityExtra.PentagonalBipyramid.CornerInsideBounds
public import MinimalityExtra.PentagonalBipyramid.CornerBeyondCover
public import MinimalityExtra.PentagonalBipyramid.CornerBeyondNumbers

/-!
# The corner case, corner on the far wall or beyond it: soundness of the test of the cover

The rounded arithmetic (`L`, `U`, `L_mL`, ...) is the one of `CornerInsideBounds.lean`.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.LowFCase.Cover

open MinimalityExtra.PentagonalBipyramid.LowFGap.Cover (mL mU dL dU mn cut L U L_self U_self L_zero L_one U_one L_add U_add L_sub U_sub L_subMax U_subMax L_mL U_mU L_dL U_dU
  U_mn cond_cases both_true lt_of_blt le_of_ble pos_of_blt pos_of_ble_false L_of_max L_max_pos v_nn)

/-- The facts that the tests use, in the letters of a box: `m = n / ρ`, `k = δ / ρ`, `w = v / ρ`. -/
structure Pt where
  (m ρ k w l n δ v P Z T a α h e u W j t B X D K C S G : ℝ)
  hn : n = m * ρ
  hδ : δ = k * ρ
  hv : v = w * ρ
  hP : P = 1 - n
  hZ : Z = P - δ
  hT : T = 1 / (1 + (1 - ρ) / (ρ * (1 - m)))
  hy : T = ρ * (1 / (1 + m * (1 - ρ) / (1 - m)))
  TP : T * P = ρ * (1 - m)
  ha : a = 1 - l * T
  hα : α = 1 - ρ * (1 - (1 - l) * (1 - m))
  hh : h = δ / α
  hu : u = a * Z + e
  hW : W = 1 - ((1 - T) * v + T * e)
  hX : X = T * (a - l * (W / u))
  hD : D = 1 - (1 - T) * v + v * (W / u)
  hK : K = (1 + e - (v + (n + t))) * X / (D + (1 - (n + t)) * X)
  hC : C = v - (δ + l * T * Z)
  hS : S = (k - B) * (1 + B) / (m + B)
  hG : G = (m + k) * (1 + B) / (m + B) - 1 + h
  ht : t = B * ρ
  m0 : 0 < m
  m1 : m < 1
  ρ0 : 0 < ρ
  ρ1 : ρ ≤ 1
  k0 : 0 < k
  w0 : 0 < w
  l0 : 0 < l
  l1 : l ≤ 1
  T0 : 0 < T
  T1 : T ≤ 1 / 2
  P0 : 0 < P
  Z0 : 0 < Z
  α0 : 0 < α
  h1 : h ≤ 1
  e0 : 0 < e
  W0 : 0 < W
  X0 : 0 < X
  B0 : 0 < B
  Bk : B ≤ k
  j0 : 0 < j
  Ct : 0 < C + t
  δP : 2 * δ ≤ P
  kw : k ≤ w
  vZ : v ≤ Z
  g : (1 - m) * (1 + l * (1 - T)) ≤ w
  ten : w * (P - l * (δ / Z)) ≤ l
  e1 : e ≤ α * (n + δ) / (Z + (1 - l) * ρ * (1 - m))
  e2 : e ≤ n + δ + (n + δ)
  jL : n + (δ + n * h) * (W / ((1 - h) * W + T * u)) ≤ j
  tL : k * (1 + j / α) * (ρ / (ρ + a * Z)) ≤ B
  jH : j * (1 - h) ≤ e + v - l * T * Z
  jρ : j * ρ ≤ α * (a * Z)
  jt : j * h ≤ t * (1 + a * Z / ρ) - δ
  tK : t ≤ K * (C + t)
  last : 0 < 1 - h - S → (1 - h - S) * (1 - j * G / Z) ≤
    l * T / (a * v) * (1 - (v + (n + t)) + j / Z * ((1 - h) * (δ - t) + S * (Z - v)))

/-- The point is in the box. -/
structure In (X : Box) (q : Pt) : Prop where
  m0 : L X.m0 q.m
  m1 : U X.m1 q.m
  r0 : L X.r0 q.ρ
  r1 : U X.r1 q.ρ
  k0 : L X.k0 q.k
  k1 : U X.k1 q.k
  w0 : L X.w0 q.w
  w1 : U X.w1 q.w
  l0 : L X.l0 q.l
  l1 : U X.l1 q.l

/-! ## Monotone expressions -/

/-- `(1 + e - v - s) X / (D + (1 - s) X)` increases in `X` and `e`, decreases in `D`, `v` and `s`. -/
theorem K_mono {e v s X D e' v' s' X' D' : ℝ} (E0 : 0 ≤ 1 + e - (v + s)) (ee : e ≤ e') (vv : v' ≤ v) (ss : s' ≤ s) (s1 : s ≤ 1) (X0 : 0 < X)
    (XX : X ≤ X') (D0 : 0 < D') (DD : D' ≤ D) (hD : (e' - v') * X' ≤ D') :
    (1 + e - (v + s)) * X / (D + (1 - s) * X) ≤ (1 + e' - (v' + s')) * X' / (D' + (1 - s') * X') := by
  have X0' : 0 < X' := by linarith
  have s2 := sub_nonneg.2 s1
  have d1 : 0 < D + (1 - s) * X := by have := mul_nonneg s2 X0.le; linarith
  have d2 : 0 < D' + (1 - s) * X' := by have := mul_nonneg s2 X0'.le; linarith
  have d3 : 0 < D' + (1 - s') * X' := by have := mul_nonneg (sub_nonneg.2 ss) X0'.le; linarith
  refine le_trans (b := (1 + e - (v + s)) * X' / (D' + (1 - s) * X')) ?_ ?_
  · rw [div_le_div_iff₀ d1 d2]
    have h1 : X * D' ≤ X' * D := mul_le_mul XX DD D0.le X0'.le
    have := mul_le_mul_of_nonneg_left h1 E0
    linarith
  · rw [div_le_div_iff₀ d2 d3]
    have h1 := mul_nonneg (mul_nonneg (show 0 ≤ (e' - e) + (v - v') by linarith) X0'.le) d3.le
    have h2 := mul_nonneg X0'.le (mul_nonneg (sub_nonneg.2 ss) (sub_nonneg.2 hD))
    linarith

theorem frac_mono {m B b : ℝ} (m1 : m ≤ 1) (bB : b ≤ B) (d : 0 < m + b) : (1 + B) / (m + B) ≤ (1 + b) / (m + b) := by
  rw [div_le_div_iff₀ (by linarith) d]
  have := mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 bB)
  linarith

theorem S_mono {m k B M b : ℝ} (m1 : m ≤ 1) (bB : b ≤ B) (Bk : B ≤ k) (b0 : 0 ≤ b) (Mm : M ≤ m) (d : 0 < M + b) :
    (k - B) * (1 + B) / (m + B) ≤ (k - b) * (1 + b) / (M + b) := by
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_le_mul (by linarith) ((frac_mono m1 bB (by linarith)).trans ?_) (div_nonneg (by linarith) (by linarith)) (by linarith)
  exact div_le_div_of_nonneg_left (by linarith) d (by linarith)

theorem G_mono {m k B M b : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (bB : b ≤ B) (Bk : B ≤ k) (b0 : 0 ≤ b) (Mm : M ≤ m) (d : 0 < M + b) :
    (m + k) * (1 + B) / (m + B) ≤ (M + k) * (1 + b) / (M + b) := by
  refine le_trans (b := (m + k) * (1 + b) / (m + b)) ?_ ?_
  · rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (frac_mono m1 bB (by linarith)) (by linarith)
  · rw [div_le_div_iff₀ (by linarith) d]
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 Mm) (sub_nonneg.2 (bB.trans Bk))) (show 0 ≤ 1 + b by linarith)
    linarith

/-! ## The bounds on a box -/

section bounds
variable {X : Box} (q : Pt) (b : In X q)

theorem add_pos' (a : ℕ) : 0 < Nat.add 16777216 a := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right _ _)
include q
theorem δ_pos : 0 < q.δ := by rw [q.hδ]; exact mul_pos q.k0 q.ρ0
theorem v_pos : 0 < q.v := by rw [q.hv]; exact mul_pos q.w0 q.ρ0
theorem t_pos : 0 < q.t := by rw [q.ht]; exact mul_pos q.B0 q.ρ0
theorem h_nn : 0 ≤ q.h := by rw [q.hh]; exact div_nonneg (δ_pos q).le q.α0.le
theorem tδ : q.t ≤ q.δ := by rw [q.ht, q.hδ]; exact mul_le_mul_of_nonneg_right q.Bk q.ρ0.le
theorem lT1 : q.l * q.T ≤ 1 / 2 := by have := mul_le_mul_of_nonneg_right q.l1 q.T0.le; have := q.T1; linarith
theorem a_pos : 0 < q.a := by have := lT1 q; rw [q.ha]; linarith
theorem u_pos : 0 < q.u := by have := mul_pos (a_pos q) q.Z0; have := q.e0; rw [q.hu]; linarith
theorem s_le : q.n + q.t ≤ 1 - q.v := by have := tδ q; have := q.vZ; have := q.hZ; have := q.hP; linarith
theorem s_lt : q.n + q.t ≤ 1 := by have := s_le q; have := v_pos q; linarith
theorem m_nn : 0 ≤ 1 - q.m := by have := q.m1; linarith
theorem l_nn : 0 ≤ 1 - q.l := by have := q.l1; linarith
theorem T_nn : 0 ≤ 1 - q.T := by have := q.T1; linarith
theorem ρ_nn : 0 ≤ 1 - q.ρ := by have := q.ρ1; linarith
theorem Tv1 : 0 ≤ 1 - (1 - q.T) * q.v := by
  have := q.hW; have := q.W0; have := mul_pos q.T0 q.e0; linarith
theorem F_pos : 0 < q.a - q.l * (q.W / q.u) := by
  have := q.X0; rw [q.hX] at this; exact pos_of_mul_pos_right this q.T0.le

include b
theorem n0_ok : L (n0 X) q.n := by rw [q.hn]; exact L_mL b.m0 b.r0
theorem n1_ok : U (n1 X) q.n := by rw [q.hn]; exact U_mU b.m1 b.r1
theorem d0_ok : L (d0 X) q.δ := by rw [q.hδ]; exact L_mL b.k0 b.r0
theorem d1_ok : U (d1 X) q.δ := by rw [q.hδ]; exact U_mU b.k1 b.r1
theorem v0_ok : L (v0 X) q.v := by rw [q.hv]; exact L_mL b.w0 b.r0
theorem v1_ok : U (v1 X) q.v := by rw [q.hv]; exact U_mU b.w1 b.r1
theorem P0_ok : L (P0 X) q.P := by rw [q.hP]; exact L_sub L_one (n1_ok q b) (by rw [← q.hP]; exact q.P0.le)
theorem P1_ok : U (P1 X) q.P := by rw [q.hP]; exact U_sub U_one (n0_ok q b) (by rw [← q.hP]; exact q.P0.le)
theorem Z0_ok : L (Z0 X) q.Z := by rw [q.hZ]; exact L_sub (P0_ok q b) (d1_ok q b) (by rw [← q.hZ]; exact q.Z0.le)
theorem Z1_ok : U (Z1 X) q.Z := by rw [q.hZ]; exact U_sub (P1_ok q b) (d0_ok q b) (by rw [← q.hZ]; exact q.Z0.le)
theorem m1_ok : L (Nat.sub 16777216 X.m1) (1 - q.m) := L_sub L_one b.m1 (m_nn q)
theorem m0_ok : U (Nat.sub 16777216 X.m0) (1 - q.m) := U_sub U_one b.m0 (m_nn q)
theorem l1_ok : L (Nat.sub 16777216 X.l1) (1 - q.l) := L_sub L_one b.l1 (l_nn q)
theorem rm_ok : L (rm X) (q.ρ * (1 - q.m)) := L_mL b.r0 (m1_ok q b)
theorem T0_ok : L (T0 X) q.T := by
  refine cond_cases (P := fun c => L c q.T) _ (fun _ => L_zero q.T0.le) (fun e => ?_)
  rw [q.hT]
  have r := rm_ok q b
  have p := pos_of_ble_false e
  refine L_dL L_one (U_add U_one (U_dU (U_sub U_one b.r0 (ρ_nn q)) r p)) ?_
  have := div_nonneg (ρ_nn q) (L_max_pos r p).le
  linarith
theorem T1_ok : U (T1 X) q.T := by
  have half : U 8388608 q.T := ⟨q.T0.le, by have := q.T1; push_cast; linarith⟩
  refine U_mn half ?_
  rw [q.hT]
  exact U_dU U_one (L_add L_one (L_dL (L_sub L_one b.r1 (ρ_nn q)) (U_mU b.r1 (m0_ok q b)) (mul_pos q.ρ0 (sub_pos.2 q.m1)))) (add_pos' _)
theorem T1'_ok : L (Nat.sub 16777216 (T1 X)) (1 - q.T) := L_sub L_one (T1_ok q b) (T_nn q)
theorem T0'_ok : U (Nat.sub 16777216 (T0 X)) (1 - q.T) := U_sub U_one (T0_ok q b) (T_nn q)
theorem a0_ok : L (a0 X) q.a := by
  rw [q.ha]; exact L_sub L_one (U_mU b.l1 (T1_ok q b)) (by rw [← q.ha]; exact (a_pos q).le)
theorem a1_ok : U (a1 X) q.a := by
  rw [q.ha]; exact U_sub U_one (L_mL b.l0 (T0_ok q b)) (by rw [← q.ha]; exact (a_pos q).le)
omit b in
theorem lm_nn : 0 ≤ 1 - (1 - q.l) * (1 - q.m) := by
  have := mul_nonneg q.l0.le (m_nn q); have := q.m0; linarith
theorem al0_ok : L (al0 X) q.α := by
  rw [q.hα]
  exact L_sub L_one (U_mU b.r1 (U_sub U_one (L_mL (l1_ok q b) (m1_ok q b)) (lm_nn q))) (by rw [← q.hα]; exact q.α0.le)
theorem al1_ok : U (al1 X) q.α := by
  rw [q.hα]
  exact U_sub U_one (L_mL b.r0 (L_sub L_one (U_mU (U_sub U_one b.l0 (l_nn q)) (m0_ok q b)) (lm_nn q))) (by rw [← q.hα]; exact q.α0.le)
theorem h0_ok : L (h0 X) q.h := by rw [q.hh]; exact L_dL (d0_ok q b) (al1_ok q b) q.α0
theorem h1_ok : U (h1 X) q.h := by
  have o : U 16777216 q.h := U_one.mono (h_nn q) q.h1
  refine cond_cases (P := fun c => U c q.h) _ (fun _ => o) (fun e => U_mn o ?_)
  rw [q.hh]; exact U_dU (d1_ok q b) (al0_ok q b) (pos_of_ble_false e)
theorem H0_ok : L (H0 X) (1 - q.h) := L_sub L_one (h1_ok q b) (sub_nonneg.2 q.h1)
theorem H1_ok : U (H1 X) (1 - q.h) := U_sub U_one (h0_ok q b) (sub_nonneg.2 q.h1)
theorem z1_ok : U (z1 X) (q.n + q.δ) := U_add (n1_ok q b) (d1_ok q b)
theorem den_ok : L (den X) (q.Z + (1 - q.l) * q.ρ * (1 - q.m)) := L_add (Z0_ok q b) (L_mL (L_mL (l1_ok q b) b.r0) (m1_ok q b))
theorem e1_ok : U (e1 X) q.e := by
  have o : U (Nat.add (z1 X) (z1 X)) q.e := (U_add (z1_ok q b) (z1_ok q b)).mono q.e0.le q.e2
  refine cond_cases (P := fun c => U c q.e) _ (fun _ => o) (fun e => U_mn o ?_)
  exact (U_dU (U_mU (al1_ok q b) (z1_ok q b)) (den_ok q b) (pos_of_ble_false e)).mono q.e0.le q.e1
theorem aZ_ok : U (aZ X) (q.a * q.Z) := U_mU (a1_ok q b) (Z1_ok q b)
theorem U1_ok : U (U1 X) q.u := by rw [q.hu]; exact U_add (aZ_ok q b) (e1_ok q b)
theorem W0_ok : L (W0 X) q.W := by
  rw [q.hW]
  exact L_sub L_one (U_add (U_mU (T0'_ok q b) (v1_ok q b)) (U_mU (T1_ok q b) (e1_ok q b))) (by rw [← q.hW]; exact q.W0.le)
theorem R0_ok : L (R0 X) (q.W / q.u) := L_dL (W0_ok q b) (U1_ok q b) (u_pos q)
theorem F1_ok : U (F1 X) (q.a - q.l * (q.W / q.u)) := U_sub (a1_ok q b) (L_mL b.l0 (R0_ok q b)) (F_pos q).le
theorem ratio_ok : L (dL (W0 X) (Nat.add (mU (H1 X) (W0 X)) (mU (T1 X) (U1 X)))) (q.W / ((1 - q.h) * q.W + q.T * q.u)) := by
  have Tu := mul_pos q.T0 (u_pos q)
  have H := sub_nonneg.2 q.h1
  have p := add_pos_of_nonneg_of_pos (mul_nonneg H (v_nn (W0 X))) Tu
  refine (L_dL (L_self _) (U_add (U_mU (H1_ok q b) (U_self (W0 X))) (U_mU (T1_ok q b) (U1_ok q b))) p).mono ?_
  rw [div_le_div_iff₀ p (add_pos_of_nonneg_of_pos (mul_nonneg H q.W0.le) Tu)]
  have := mul_le_mul_of_nonneg_right (W0_ok q b).le Tu.le
  linarith
theorem jl_ok : L (jl X) q.j :=
  (L_add (n0_ok q b) (L_mL (L_add (d0_ok q b) (L_mL (n0_ok q b) (h0_ok q b))) (ratio_ok q b))).mono q.jL
theorem B0_ok : L (B0 X) q.B := by
  have y := mul_pos (a_pos q) q.Z0
  have r := b.r0.le
  have p := add_pos_of_nonneg_of_pos (v_nn X.r0) y
  refine (L_dL (L_mL (L_mL b.k0 (L_add L_one (L_dL (jl_ok q b) (al1_ok q b) q.α0))) (L_self X.r0)) (U_add (U_self X.r0) (aZ_ok q b)) p).mono ?_
  refine le_trans ?_ q.tL
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg q.k0.le (by have := div_pos q.j0 q.α0; linarith))
  rw [div_le_div_iff₀ p (add_pos q.ρ0 y)]
  have := mul_le_mul_of_nonneg_right r y.le
  linarith
theorem t0_ok : L (t0 X) q.t := by rw [q.ht]; exact L_mL (B0_ok q b) b.r0
theorem qZ_ok : L (qZ X) (q.l * q.T * q.Z) := L_mL (L_mL b.l0 (T0_ok q b)) (Z0_ok q b)
theorem C1_ok : U (C1 X) (max 0 q.C) := by rw [q.hC]; exact U_subMax (v1_ok q b) (L_add (d0_ok q b) (qZ_ok q b))
theorem s0_ok : L (s0 X) (q.n + q.t) := L_add (n0_ok q b) (t0_ok q b)
theorem X1_ok : U (X1 X) q.X := by rw [q.hX]; exact U_mU (T1_ok q b) (F1_ok q b)
theorem D0_ok : L (D0 X) q.D := by
  rw [q.hD]
  exact L_add (L_sub L_one (U_mU (T0'_ok q b) (v1_ok q b)) (Tv1 q)) (L_mL (v0_ok q b) (R0_ok q b))

/-- `K1` can be used. -/
structure GK (X : Box) : Prop where
  a : 0 < D0 X
  b : Nat.ble (mU (Nat.sub (e1 X) (v0 X)) (X1 X)) (D0 X) = true
  c : Nat.blt (K1 X) 16777216 = true

omit q b in
theorem gK_ok (h : gK X = true) : GK X := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨h2, h3⟩ := both_true h
  exact ⟨pos_of_blt h1, h2, h3⟩

theorem K1_ok (g : GK X) : U (K1 X) q.K := by
  have e := (e1_ok q b).le
  have v := (v0_ok q b).le
  have s := (s0_ok q b).le
  have E0 : 0 ≤ 1 + q.e - (q.v + (q.n + q.t)) := by have := s_le q; have := q.e0; linarith
  have x := (X1_ok q b).le
  have D := L_max_pos (L_self (D0 X)) g.a
  have c := le_of_ble g.b (U_mU (U_subMax (U_self (e1 X)) (L_self (v0 X))) (U_self (X1 X))) (L_self (D0 X))
  have c' := (mul_le_mul_of_nonneg_right (le_max_right 0 ((e1 X : ℝ) / 16777216 - (v0 X : ℝ) / 16777216)) (v_nn (X1 X))).trans c
  have m := K_mono E0 e v s (s_lt q) q.X0 x D (D0_ok q b).le c'
  have hD : 0 ≤ q.D + (1 - (q.n + q.t)) * q.X := by
    have := (D0_ok q b).le; have := mul_nonneg (sub_nonneg.2 (s_lt q)) q.X0.le; linarith
  rw [q.hK]
  refine U.mono (U_dU (U_mU (U_sub (U_add U_one (U_self (e1 X))) (L_add (L_self (v0 X)) (L_self (s0 X))) (by linarith)) (U_self (X1 X)))
    (L_add (L_self (D0 X)) (L_mL (L_sub L_one (U_self (s0 X)) (by have := s_lt q; linarith)) (L_self (X1 X))))
    (Nat.lt_of_lt_of_le g.a (Nat.le_add_right _ _))) (div_nonneg (mul_nonneg E0 q.X0.le) hD) m

theorem tK_ok (g : GK X) : (K1 X : ℝ) / 16777216 < 1 ∧ q.t * (1 - (K1 X : ℝ) / 16777216) ≤ (K1 X : ℝ) / 16777216 * max 0 q.C := by
  refine ⟨lt_of_blt g.c (U_self _) L_one, ?_⟩
  have h1 := q.tK.trans (mul_le_mul_of_nonneg_right (K1_ok q b g).le q.Ct.le)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 q.C) (v_nn (K1 X))
  linarith

theorem tU_ok : U (tU X) q.t := by
  have o : U (d1 X) q.t := (d1_ok q b).mono (t_pos q).le (tδ q)
  refine cond_cases (P := fun c => U c q.t) _ (fun e => U_mn o ?_) (fun _ => o)
  have g := gK_ok e
  obtain ⟨k1, k2⟩ := tK_ok q b g
  have p : 0 < Nat.sub 16777216 (K1 X) := Nat.sub_pos_of_lt (Nat.le_of_ble_eq_true g.c)
  refine (U_dU (U_mU (U_self (K1 X)) (C1_ok q b)) (L_sub L_one (U_self (K1 X)) (by linarith)) p).mono (t_pos q).le ?_
  rwa [le_div_iff₀ (by linarith)]

theorem jB_ok (r : 0 < X.r0) : U (jB X) q.j := by
  refine (U_dU (U_mU (al1_ok q b) (aZ_ok q b)) b.r0 r).mono q.j0.le ?_
  rw [le_div_iff₀ q.ρ0]; exact q.jρ
theorem jA_ok (r : 0 < X.r0) : U (jA X) q.j := by
  refine cond_cases (P := fun c => U c q.j) _ (fun _ => jB_ok q b r) (fun e => U_mn (jB_ok q b r) ?_)
  have p := pos_of_ble_false e
  have H := H0_ok q b
  have H' := L_max_pos H p
  have i := q.jH
  have n := mul_nonneg q.j0.le H'.le
  refine (U_dU (U_sub (U_add (e1_ok q b) (v1_ok q b)) (qZ_ok q b) (by linarith)) H p).mono q.j0.le ?_
  rwa [le_div_iff₀ H']
theorem j1_ok (r : 0 < X.r0) : U (j1 X) q.j := by
  refine cond_cases (P := fun c => U c q.j) _ (fun _ => jA_ok q b r) (fun e => U_mn (jA_ok q b r) ?_)
  have p := pos_of_ble_false e
  have H := h0_ok q b
  have H' := L_max_pos H p
  have i := q.jt
  have n := mul_nonneg q.j0.le H'.le
  refine (U_dU (U_sub (U_mU (tU_ok q b) (U_add U_one (U_dU (aZ_ok q b) b.r0 r))) (d0_ok q b) (by linarith)) H p).mono q.j0.le ?_
  rwa [le_div_iff₀ H']

theorem L1_ok (p : 0 < mb X) : U (L1 X) q.S := by
  have B := (B0_ok q b).le
  have M := L_add (L_self X.m0) (L_self (B0 X))
  have M0 := L_max_pos M p
  rw [q.hS]
  refine (U_dU (U_mU (U_sub b.k1 (L_self (B0 X)) (by have := q.Bk; linarith)) (U_add U_one (U_self (B0 X)))) M p).mono ?_
    (S_mono q.m1.le B q.Bk (v_nn _) b.m0.le M0)
  exact div_nonneg (mul_nonneg (sub_nonneg.2 q.Bk) (by have := q.B0; linarith)) (add_pos q.m0 q.B0).le
theorem G1_ok (p : 0 < mb X) : U (G1 X) q.G := by
  have B := (B0_ok q b).le
  have M := L_add (L_self X.m0) (L_self (B0 X))
  have M0 := L_max_pos M p
  have B1 := q.B0
  have B2 := q.Bk
  have m0 := q.m0
  have n : 1 ≤ (q.m + q.k) * (1 + q.B) / (q.m + q.B) := by
    rw [le_div_iff₀ (by linarith)]
    have := mul_pos (show 0 < q.m + q.k by linarith) B1
    linarith
  rw [q.hG]
  refine U_add (U_sub ((U_dU (U_mU (U_add (U_self X.m0) b.k1) (U_add U_one (U_self (B0 X)))) M p).mono (by linarith)
    (G_mono m0.le q.m1.le B B2 (v_nn _) b.m0.le M0)) L_one (by linarith)) (h1_ok q b)

theorem A0_ok (p : 0 < mb X) (h : 0 < A0 X) : L (A0 X) (1 - q.h - q.S) := L_of_max (L_subMax (H0_ok q b) (L1_ok q b p)) h
theorem f0_ok (p : 0 < mb X) (r : 0 < X.r0) (z : 0 < Z0 X) (h : 0 < f0 X) : L (f0 X) (1 - q.j * q.G / q.Z) :=
  L_of_max (L_subMax L_one (U_dU (U_mU (j1_ok q b r) (G1_ok q b p)) (Z0_ok q b) z)) h

omit b in
theorem av_pos : 0 < q.a * q.v := mul_pos (a_pos q) (v_pos q)
theorem q2_ok (p : 0 < den2 X) : U (dU X.l1 (den2 X)) (q.l * q.T / (q.a * q.v)) := by
  have l := b.l1.le
  have a := a_pos q
  have T := T_nn q
  have l0 := v_nn X.l1
  have S0 : 0 < 1 + (X.l1 : ℝ) / 16777216 * (1 - q.T) := by have := mul_nonneg l0 T; linarith
  have d := mul_pos (mul_pos S0 q.P0) a
  refine (U_dU (U_self X.l1) (L_mL (L_mL (L_add L_one (L_mL (L_self X.l1) (T1'_ok q b))) (P0_ok q b)) (a0_ok q b)) p).mono
    (div_nonneg (mul_pos q.l0 q.T0).le (av_pos q).le) ?_
  rw [div_le_div_iff₀ (av_pos q) d]
  have g : q.T * q.P * (1 + q.l * (1 - q.T)) ≤ q.v := by
    have := mul_le_mul_of_nonneg_left q.g q.ρ0.le
    rw [q.TP, q.hv]; linarith
  have g1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g l0) a.le
  have g2 := mul_nonneg (mul_nonneg (mul_pos q.T0 q.P0).le a.le) (sub_nonneg.2 l)
  linarith
theorem q1_ok (p : 0 < den2 X) : U (q1 X) (q.l * q.T / (q.a * q.v)) := by
  refine cond_cases (P := fun c => U c _) _ (fun _ => q2_ok q b p) (fun e => U_mn (q2_ok q b p) ?_)
  have m := sub_pos.2 q.m1
  have y : U (y1 X) (1 / (1 + q.m * (1 - q.ρ) / (1 - q.m))) :=
    U_dU U_one (L_add L_one (L_dL (L_mL b.m0 (L_sub L_one b.r1 (ρ_nn q))) (m0_ok q b) m)) (add_pos' _)
  have h := U_dU (U_mU b.l1 y) (L_mL (a0_ok q b) b.w0) (pos_of_ble_false e)
  have E : q.l * q.T / (q.a * q.v) = q.l * (1 / (1 + q.m * (1 - q.ρ) / (1 - q.m))) / (q.a * q.w) := by
    have a := a_pos q
    have w := q.w0
    have r := q.ρ0
    rw [q.hv]
    conv_lhs => rw [q.hy]
    generalize 1 / (1 + q.m * (1 - q.ρ) / (1 - q.m)) = c
    field_simp
  rw [E]; exact h
theorem in1_ok (p : 0 < mb X) : U (in1 X) ((1 - q.h) * (q.δ - q.t) + q.S * (q.Z - q.v)) :=
  U_add (U_mU (H1_ok q b) (U_sub (d1_ok q b) (t0_ok q b) (sub_nonneg.2 (tδ q))))
    (U_mU (L1_ok q b p) (U_sub (Z1_ok q b) (v0_ok q b) (sub_nonneg.2 q.vZ)))

/-! ## The tests -/

theorem test0_ok (h : test0 X = true) : False := by
  revert h
  refine cond_cases (P := fun c => c = true → False) _ (fun e _ => ?_) (fun _ => ?_)
  · have := lt_of_blt e (P1_ok q b) (L_add (d0_ok q b) (d0_ok q b))
    have := q.δP; linarith
  refine cond_cases (P := fun c => c = true → False) _ (fun e _ => ?_) (fun _ h => ?_)
  · have := lt_of_blt e b.w1 b.k0
    have := q.kw; linarith
  · have := lt_of_blt h (Z1_ok q b) (v0_ok q b)
    have := q.vZ; linarith

theorem test1_ok (h : test1 X = true) : False := by
  have := lt_of_blt h b.w1 (L_mL (m1_ok q b) (L_add L_one (L_mL b.l0 (T1'_ok q b))))
  have := q.g; linarith

theorem test2_ok (h : test2 X = true) : False := by
  obtain ⟨h1, h⟩ := both_true h
  have c := U_mU b.l1 (U_dU (d1_ok q b) (Z0_ok q b) (pos_of_blt h1))
  have := lt_of_blt h b.l1 (L_mL b.w0 (L_subMax (P0_ok q b) c))
  have t := q.ten
  have l := q.l0
  rcases max_cases 0 (q.P - q.l * (q.δ / q.Z)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at this <;> linarith

theorem test3_ok (h : test3 X = true) : False := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨k1, k2⟩ := tK_ok q b (gK_ok h1)
  have := lt_of_blt h (U_mU (U_self (K1 X)) (C1_ok q b)) (L_mL (t0_ok q b) (L_sub L_one (U_self (K1 X)) (by linarith)))
  linarith

theorem test4_ok (h : test4 X = true) : False := by
  obtain ⟨h1, h⟩ := both_true h
  exact lt_irrefl _ (lt_of_blt h (j1_ok q b (pos_of_blt h1)) (jl_ok q b))

theorem test5_ok (h : test5 X = true) : False := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨h2, h⟩ := both_true h
  obtain ⟨h3, h⟩ := both_true h
  obtain ⟨h4, h⟩ := both_true h
  obtain ⟨h5, h⟩ := both_true h
  obtain ⟨h6, h⟩ := both_true h
  have r := pos_of_blt h1
  have p := pos_of_blt h2
  have z := pos_of_blt h3
  have A := A0_ok q b p (pos_of_blt h4)
  have f := f0_ok q b p r z (pos_of_blt h5)
  have R := U_mU (q1_ok q b (pos_of_blt h6)) (U_add (U_sub U_one (L_add (v0_ok q b) (s0_ok q b)) (by have := s_le q; linarith))
    (U_mU (U_dU (j1_ok q b r) (Z0_ok q b) z) (in1_ok q b p)))
  have := lt_of_blt h R (L_mL A f)
  have := q.last (L_max_pos A (pos_of_blt h4))
  linarith

theorem test6_ok (h : test6 X = true) : False := by
  have half : U 8388608 (1 / 2) := ⟨by norm_num, by norm_num⟩
  have := lt_of_blt h half (T0_ok q b)
  have := q.T1; linarith

theorem leaf_ok {k : ℕ} (h : leaf X k = true) : False := by
  revert h
  unfold leaf
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => test0_ok q b) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => test1_ok q b) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => test2_ok q b) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => test3_ok q b) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => test4_ok q b) (fun _ => ?_)
  exact cond_cases (P := fun c => c = true → False) _ (fun _ => test5_ok q b) (fun _ => test6_ok q b)

theorem cut_ok (v f : ℕ) : In (low v f X) q ∨ In (high v f X) q := by
  have two : ∀ (m : ℕ) {s : ℝ}, 0 ≤ s → U m s ∨ L m s := fun m s s0 => by
    rcases le_total (16777216 * s) m with h | h
    · exact .inl ⟨s0, h⟩
    · exact .inr h
  unfold low high
  rcases Nat.beq v 1 with _ | _
  · rcases Nat.beq v 2 with _ | _
    · rcases Nat.beq v 3 with _ | _
      · rcases Nat.beq v 4 with _ | _
        · exact (two (cut X.l0 X.l1 f) q.l0.le).imp (fun h => { b with l1 := h }) (fun h => { b with l0 := h })
        · exact (two (cut X.w0 X.w1 f) q.w0.le).imp (fun h => { b with w1 := h }) (fun h => { b with w0 := h })
      · exact (two (cut X.k0 X.k1 f) q.k0.le).imp (fun h => { b with k1 := h }) (fun h => { b with k0 := h })
    · exact (two (cut X.r0 X.r1 f) q.ρ0.le).imp (fun h => { b with r1 := h }) (fun h => { b with r0 := h })
  · exact (two (cut X.m0 X.m1 f) q.m0.le).imp (fun h => { b with m1 := h }) (fun h => { b with m0 := h })

end bounds

/-- **Soundness**: a cover that passes has no point in its boxes. -/
theorem run_sound (q : Pt) : ∀ (m d : ℕ) (l : List Box), run m d l = true → ∀ X ∈ l, ¬ In X q := by
  intro m
  induction m with
  | zero =>
    intro d l e X hX
    have : l = [] := by simpa [run] using e
    rw [this] at hX
    cases hX
  | succ m ih =>
    intro d l e X hX b
    match l with
    | [] => cases hX
    | Z :: l =>
      unfold run at e
      dsimp only at e
      rcases e1 : Nat.blt (Nat.mod d 128) 16 with _ | _ <;> rw [e1] at e
      · rw [Bool.cond_false] at e
        have i := ih _ _ e
        rcases List.mem_cons.1 hX with rfl | hX
        · rcases cut_ok q b (Nat.div (Nat.mod d 128) 16) (Nat.mod (Nat.mod d 128) 16) with k | k
          · exact i _ (by simp) k
          · exact i _ (by simp) k
        · exact i X (by simp [hX]) b
      · rw [Bool.cond_true] at e
        obtain ⟨e2, e⟩ := both_true e
        rcases List.mem_cons.1 hX with rfl | hX
        · exact leaf_ok q b e2
        · exact ih _ _ e X hX b

end MinimalityExtra.PentagonalBipyramid.LowFCase.Cover

/-!
## The corner case, corner on the far wall or beyond it: the system has no solution

`PentagonalBipyramid.caseOneFacts_empty`: `CaseOneFacts` has no solution. By hand: `X` and `C + t` are positive (`CaseOneFacts.signs`). The rest is a cover by boxes.
-/

namespace MinimalityExtra.PentagonalBipyramid

/-- If `C < 0`, then `F ≥ 0`: the smallest value is `(1 - l) (P (1 - l T (1 - T)) + n)`. -/
theorem F_nonneg_of_C_neg {n δ v l P T a Z τ e : ℝ} (hP : P = 1 - n) (hZ : Z = P - δ) (ha : a = 1 - l * T) (hτ : T * P = τ) (n0 : 0 ≤ n) (l0 : 0 ≤ l)
    (l1 : l ≤ 1) (T0 : 0 ≤ T) (T1 : T ≤ 1 / 2) (P0 : 0 ≤ P) (a0 : 0 < a) (d0 : 0 < Z + τ - l * τ) (g : a * τ ≤ v - l * τ)
    (he : e * (Z + τ - l * τ) = a * P * (n + δ)) (C : v - δ - l * T * Z ≤ 0) : 0 ≤ a * (a * Z + e) - l * (1 - v + T * (v - e)) := by
  have τ0 : 0 ≤ τ := by rw [← hτ]; exact mul_nonneg T0 P0
  have x0 : 0 ≤ δ - τ := by
    refine le_of_mul_le_mul_left ?_ a0
    have h : a * (δ - τ) = δ + l * T * Z - (a + l) * τ + l * (τ - T * P) := by rw [hZ, ha]; ring
    rw [h, hτ]; linarith
  have e1 : n + τ + a * (δ - τ) ≤ e := by
    have d : Z + τ - l * τ = a * P - (δ - τ) := by rw [hZ, ha, ← hτ]; ring
    rw [d] at he d0
    have nδ : 0 ≤ n + δ := by linarith
    have h1 : n + δ ≤ e := by
      refine le_of_mul_le_mul_right ?_ d0
      rw [he]
      have := mul_nonneg nδ x0
      linarith
    have := mul_nonneg (mul_nonneg l0 T0) x0
    have h2 : a * (δ - τ) = δ - τ - l * T * (δ - τ) := by rw [ha]; ring
    linarith
  have T2 : 0 ≤ 1 - T := by linarith
  have h1 := mul_nonneg (mul_nonneg l0 T2) (sub_nonneg.2 g)
  have h2 := mul_nonneg (mul_nonneg a0.le (mul_nonneg l0 T0)) x0
  have h3 := mul_nonneg (sub_nonneg.2 l1) (mul_nonneg P0 (sub_nonneg.2 (show l * (T * (1 - T)) ≤ 1 by
    have := mul_le_mul l1 (show T * (1 - T) ≤ 1 by have := mul_nonneg T0 T0; linarith) (mul_nonneg T0 T2) zero_le_one
    linarith)))
  have h4 := mul_nonneg (sub_nonneg.2 l1) n0
  have E : a * (a * Z + e) - l * (1 - v + T * (v - e)) = (e - (n + τ + a * (δ - τ))) + l * (1 - T) * (v - l * τ - a * τ) + a * (l * T) * (δ - τ)
      + (1 - l) * (P * (1 - l * (T * (1 - T)))) + (1 - l) * n := by
    have hn : n = 1 - P := by linarith
    rw [hZ, ha, ← hτ, hn]; ring
  rw [E]; linarith

/-- First consequences of `CaseOneFacts`. -/
structure FactsBasic (L : CornerFive) (t : ℝ) : Prop where
  ρ0 : 0 < L.ρ
  P0 : 0 < L.P
  τ0 : 0 < L.τ
  T0 : 0 < L.T
  TP : L.T * L.P = L.τ
  a0 : 0 < L.a₀
  α0 : 0 < L.α
  Z0 : 0 < L.Z
  hZ : L.Z = L.P - L.δ
  v0 : 0 < L.v
  d0 : 0 < L.Z + L.τ - L.l * L.τ
  e0 : 0 < L.eU
  U0 : 0 < L.UU
  r0 : 0 < L.r
  s1 : L.n + t ≤ 1 - L.v

namespace CaseOneFacts
variable {L : CornerFive} {t j : ℝ} (F : CaseOneFacts L t j)
include F

theorem basic : FactsBasic L t := by
  have dP : L.P = 1 - L.n := rfl
  have dZ : L.Z = 1 - (L.n + L.δ) := rfl
  have dτ : L.τ = L.ρ - L.n := rfl
  have da : L.a₀ = 1 - L.l * L.T := rfl
  have δ0 := F.δ0
  have n0 := F.n0
  have ρ0 : 0 < L.ρ := n0.trans F.nρ
  have τ0 : 0 < L.τ := sub_pos.2 F.nρ
  have P0 : 0 < L.P := by have := F.δP; linarith
  have T0 : 0 < L.T := div_pos τ0 P0
  have a0 : 0 < L.a₀ := by have := mul_le_mul_of_nonneg_right F.l1.le T0.le; have := F.T1; linarith
  have hZ : L.Z = L.P - L.δ := by rw [dZ, dP]; ring
  have Z0 : 0 < L.Z := by have := F.δP; linarith
  have d0 : 0 < L.Z + L.τ - L.l * L.τ := by have := mul_pos (sub_pos.2 F.l1) τ0; linarith
  have e0 : 0 < L.eU := n0.trans_le F.eU
  have U0 : 0 < L.UU := add_pos (mul_pos a0 Z0) e0
  exact ⟨ρ0, P0, τ0, T0, div_mul_cancel₀ _ P0.ne', a0, mul_pos a0 P0, Z0, hZ, δ0.trans_le F.δv, d0, e0, U0, div_pos F.WL0 U0,
    by have := F.tδ; have := F.vZ; linarith⟩

/-- `C + t` and `X` are positive. -/
theorem signs : 0 < L.C + t ∧ 0 < L.X := by
  obtain ⟨ρ0, P0, τ0, T0, TP, a0, α0, Z0, hZ, v0, d0, e0, U0, r0, s1⟩ := F.basic
  have t0 := F.t0
  have K := F.tK
  have du : L.u = 1 - L.v := rfl
  have dX : L.X = L.T * (L.a₀ - L.l * L.r) := rfl
  have dP : L.P = 1 - L.n := rfl
  have u0 : 0 < L.u := by have := F.vZ; have := F.δ0; have := F.n0; linarith
  have E0 : 0 < L.u + L.eU - (L.n + t) := by linarith
  have D : 0 < L.u + L.T * L.v + L.v * L.r + (1 - (L.n + t)) * L.X := by
    have h1 : (1 - (L.n + t)) * (L.l * L.T) ≤ L.v := by
      have h2 := mul_nonneg t0.le (mul_pos F.l0 T0).le
      have h3 : L.P * (L.l * L.T) = L.l * L.τ := by rw [← TP]; ring
      have h4 := F.g0
      have h5 := mul_pos a0 τ0
      rw [dP] at h3
      linarith
    have h2 := mul_nonneg r0.le (sub_nonneg.2 h1)
    have h3 := mul_nonneg (show 0 ≤ 1 - (L.n + t) by linarith) (mul_pos T0 a0).le
    have h4 := mul_pos T0 v0
    rw [dX]
    linarith
  have M := (mul_pos t0 D).trans_le K
  have Ct : 0 < L.C + t := by
    by_contra h
    have h := not_lt.1 h
    have k := F_nonneg_of_C_neg (e := L.eU) dP hZ rfl TP F.n0.le F.l0.le F.l1.le T0.le F.T1 P0.le a0 d0 F.g0 (div_mul_cancel₀ _ d0.ne')
      (show L.v - L.δ - L.l * L.T * L.Z ≤ 0 by have : L.C = L.v - L.δ - L.l * L.T * L.Z := rfl; linarith)
    have X0 : 0 ≤ L.X := by
      rw [dX]
      refine mul_nonneg T0.le ?_
      have e : L.a₀ - L.l * L.r = (L.a₀ * L.UU - L.l * L.WL) / L.UU := by
        have := U0.ne'
        rw [show L.r = L.WL / L.UU from rfl]; field_simp
      rw [e]; exact div_nonneg k U0.le
    have := mul_nonneg (mul_nonneg E0.le X0) (sub_nonneg.2 h)
    linarith
  exact ⟨Ct, pos_of_mul_pos_right (pos_of_mul_pos_left M Ct.le) E0.le⟩

open LowFCase.Cover in
/-- The letters of the cover. -/
theorem pt : ∃ q : Pt, q.m = L.n / L.ρ ∧ q.ρ = L.ρ ∧ q.k = L.δ / L.ρ ∧ q.w = L.v / L.ρ ∧ q.l = L.l := by
  obtain ⟨Ct, X0⟩ := F.signs
  obtain ⟨ρ0, P0, τ0, T0, TP, a0, α0, Z0, hZ, v0, d0, e0, U0, r0, s1⟩ := F.basic
  have dP : L.P = 1 - L.n := rfl
  have du : L.u = 1 - L.v := rfl
  have dz : L.z = L.n + L.δ := rfl
  have da : L.a₀ = 1 - L.l * L.T := rfl
  have dα : L.α = L.a₀ * L.P := rfl
  have dτ : L.τ = L.ρ - L.n := rfl
  have dH : L.H = 1 - L.h := rfl
  have dQ : L.Q = L.l * L.T := rfl
  have dT : L.T = L.τ / L.P := rfl
  have dC : L.C = L.v - L.δ - L.Q * L.Z := rfl
  have n0 := F.n0
  have δ0 := F.δ0
  have t0 := F.t0
  have rn := ρ0.ne'
  have m1 : L.ρ * (1 - L.n / L.ρ) = L.τ := by rw [dτ]; field_simp
  have m2 : 1 - L.n / L.ρ = L.τ / L.ρ := by rw [← m1]; field_simp
  have τn := τ0.ne'
  have s2 : 0 ≤ 1 - (L.n + t) := by linarith
  have D0 : 0 < L.u + L.T * L.v + L.v * L.r + (1 - (L.n + t)) * L.X := by
    have := mul_pos T0 v0; have := mul_pos v0 r0; have := mul_nonneg s2 X0.le
    have := F.vZ; linarith
  have eD : L.u + L.T * L.v + L.v * L.r = 1 - (1 - L.T) * L.v + L.v * L.r := by rw [du]; ring
  have h0 : 0 < L.h := div_pos δ0 α0
  have αP : L.α ≤ L.P := by
    have := mul_nonneg (mul_pos F.l0 T0).le P0.le
    rw [dα, da]; linarith
  have aZ := mul_pos a0 Z0
  have j0 : 0 < j := by
    refine lt_of_lt_of_le ?_ F.jL
    have := div_nonneg F.WL0.le (add_pos (mul_pos F.H0 F.WL0) (mul_pos T0 U0)).le
    have := mul_nonneg (add_pos δ0 (mul_pos n0 h0)).le this
    linarith
  have αh : L.δ = L.h * L.α := (div_mul_cancel₀ _ α0.ne').symm
  have es : (L.δ / L.ρ - t / L.ρ) * (1 + t / L.ρ) / (L.n / L.ρ + t / L.ρ) = L.step t := by
    rw [show L.step t = (L.δ - t) * (1 + t / L.ρ) / (L.n + t) from rfl]
    have : 0 < L.n + t := by linarith
    have h1 : L.n / L.ρ + t / L.ρ = (L.n + t) / L.ρ := by ring
    have h2 : L.δ / L.ρ - t / L.ρ = (L.δ - t) / L.ρ := by ring
    rw [h1, h2]; field_simp
  have eG : (L.n / L.ρ + L.δ / L.ρ) * (1 + t / L.ρ) / (L.n / L.ρ + t / L.ρ) - 1 + L.h = t / L.ρ + L.h + L.step t := by
    rw [← es]
    have : L.n / L.ρ + t / L.ρ ≠ 0 := (add_pos (div_pos n0 ρ0) (div_pos t0 ρ0)).ne'
    generalize L.n / L.ρ = m at *
    generalize L.δ / L.ρ = k at *
    generalize t / L.ρ = B at *
    field_simp; ring
  refine ⟨{
    m := L.n / L.ρ, ρ := L.ρ, k := L.δ / L.ρ, w := L.v / L.ρ, l := L.l, n := L.n, δ := L.δ, v := L.v, P := L.P, Z := L.Z, T := L.T, a := L.a₀,
    α := L.α, h := L.h, e := L.eU, u := L.UU, W := L.WL, j := j, t := t, B := t / L.ρ, X := L.X, D := L.u + L.T * L.v + L.v * L.r,
    K := (1 + L.eU - (L.v + (L.n + t))) * L.X / (L.u + L.T * L.v + L.v * L.r + (1 - (L.n + t)) * L.X), C := L.C, S := L.step t,
    G := t / L.ρ + L.h + L.step t
    hn := (div_mul_cancel₀ _ rn).symm, hδ := (div_mul_cancel₀ _ rn).symm, hv := (div_mul_cancel₀ _ rn).symm, hP := dP, hZ := hZ
    hT := ?_, hy := ?_, TP := by rw [m1]; exact TP
    ha := da, hα := ?_, hh := rfl, hu := rfl, hW := ?_, hX := rfl, hD := eD, hK := rfl, hC := by rw [dC, dQ]; ring
    hS := es.symm, hG := eG.symm, ht := (div_mul_cancel₀ _ rn).symm
    m0 := div_pos n0 ρ0, m1 := (div_lt_one ρ0).2 F.nρ, ρ0 := ρ0, ρ1 := F.ρ1, k0 := div_pos δ0 ρ0, w0 := div_pos v0 ρ0, l0 := F.l0, l1 := F.l1.le
    T0 := T0, T1 := F.T1, P0 := P0, Z0 := Z0, α0 := α0, h1 := by have := F.H0; linarith
    e0 := e0, W0 := F.WL0, X0 := X0, B0 := div_pos t0 ρ0, Bk := div_le_div_of_nonneg_right F.tδ ρ0.le, j0 := j0, Ct := Ct, δP := F.δP
    kw := div_le_div_of_nonneg_right F.δv ρ0.le, vZ := F.vZ, g := ?_, ten := ?_, e1 := ?_, e2 := ?_, jL := F.jL, tL := ?_
    jH := by have := F.jH; rw [dH, dQ] at this; exact this
    jρ := by have := F.jρ; linarith
    jt := ?_, tK := ?_, last := ?_ }, rfl, rfl, rfl, rfl, rfl⟩
  · rw [m1, dT, show 1 + (1 - L.ρ) / L.τ = L.P / L.τ by rw [dP, dτ] at *; field_simp; ring]; field_simp
  · have hP : 1 + L.n / L.ρ * (1 - L.ρ) / (1 - L.n / L.ρ) = L.ρ * L.P / L.τ := by
      rw [m2, show L.n / L.ρ * (1 - L.ρ) / (L.τ / L.ρ) = L.n * (1 - L.ρ) / L.τ by field_simp, eq_div_iff τn, add_mul, div_mul_cancel₀ _ τn, dP, dτ]; ring
    rw [hP, dT]
    have := P0.ne'
    field_simp
  · have h1 : L.ρ * (1 - (1 - L.l) * (1 - L.n / L.ρ)) = L.ρ - (1 - L.l) * (L.ρ * (1 - L.n / L.ρ)) := by ring
    have h2 : L.α = L.P - L.l * (L.T * L.P) := by rw [dα, da]; ring
    rw [h1, m1, h2, TP, dP, dτ]; ring
  · rw [show L.WL = L.u + L.T * (L.v - L.eU) from rfl, du]; ring
  · rw [m2, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ ρ0.le
    have := F.g0
    rw [da] at this; linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ ρ0]
    have h1 := F.ten
    have h2 : L.δ * (L.v / L.Z) = L.v * (L.δ / L.Z) := by ring
    rw [h2] at h1; linarith
  · refine le_of_eq ?_
    rw [show (1 - L.l) * L.ρ * (1 - L.n / L.ρ) = (1 - L.l) * (L.ρ * (1 - L.n / L.ρ)) by ring, m1,
      show L.eU = L.α * L.z / (L.Z + L.τ - L.l * L.τ) from rfl, dz]
    congr 1; ring
  · rw [show L.eU = L.α * L.z / (L.Z + L.τ - L.l * L.τ) from rfl, div_le_iff₀ d0, dz]
    have z0 : 0 < L.n + L.δ := by linarith
    have h1 := F.δP
    have h2 : L.α ≤ 2 * (L.Z + L.τ - L.l * L.τ) := by have := mul_pos (sub_pos.2 F.l1) τ0; linarith
    have := mul_le_mul_of_nonneg_right h2 z0.le
    linarith
  · have h1 := F.tL
    have y : 0 < L.ρ + L.a₀ * L.Z := by linarith
    have h2 : L.δ / L.ρ * (1 + j / L.α) * (L.ρ / (L.ρ + L.a₀ * L.Z)) = (L.δ + j * L.h) / (L.ρ + L.a₀ * L.Z) := by
      rw [show L.h = L.δ / L.α from rfl]
      have := α0.ne'
      field_simp
    rw [h2, div_le_div_iff₀ y ρ0]; linarith
  · have h1 := F.tL
    have h2 : t * (1 + L.a₀ * L.Z / L.ρ) = t * (L.ρ + L.a₀ * L.Z) / L.ρ := by field_simp
    rw [h2, le_sub_iff_add_le, le_div_iff₀ ρ0]; linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ D0]
    have := F.tK
    rw [show L.u + L.eU - (L.n + t) = 1 + L.eU - (L.v + (L.n + t)) by rw [du]; ring] at this
    exact this
  · intro h
    have := F.last h
    rw [dQ, show L.u - (L.n + t) = 1 - (L.v + (L.n + t)) by rw [du]; ring, show L.u - L.z = L.Z - L.v by rw [du, hZ, dP, dz]; ring, dH] at this
    rwa [mul_div_right_comm]

end CaseOneFacts

open LowFCase.Cover in
/-- **The system `CaseOneFacts` has no solution.** -/
theorem caseOneFacts_empty (L : CornerFive) (t j : ℝ) : ¬ CaseOneFacts L t j := by
  intro F
  obtain ⟨q, e1, e2, e3, e4, e5⟩ := F.pt
  have B := F.basic
  have ρ0 := B.ρ0
  have r := F.ρ0
  have dP : L.P = 1 - L.n := rfl
  have hZ := B.hZ
  have k1 : q.k ≤ 25 := by rw [e3, div_le_iff₀ ρ0]; have := F.δP; have := F.n0; linarith
  have w1 : q.w ≤ 50 := by rw [e4, div_le_iff₀ ρ0]; have := F.vZ; have := F.n0; have := F.δ0; linarith
  have m0 := q.m0
  have m1 := q.m1
  have k0 := q.k0
  have w0 := q.w0
  have l0 := q.l0
  have l1 := q.l1
  have ρ1 := q.ρ1
  have ρ2 : 1 / 50 ≤ q.ρ := by rw [e2]; exact r
  refine run_sound q _ _ _ cover _ (List.mem_singleton_self _) ?_
  refine ⟨?_, ⟨m0.le, ?_⟩, ?_, ⟨by linarith, ?_⟩, ?_, ⟨k0.le, ?_⟩, ?_, ⟨w0.le, ?_⟩, ?_, ⟨l0.le, ?_⟩⟩ <;>
    first | (unfold LowFGap.Cover.L; push_cast; linarith) | (push_cast; linarith)

end MinimalityExtra.PentagonalBipyramid
