module

public import MinimalityExtra.ThreeSlidesAlongABaseEdge
public import MinimalityExtra.PentagonalBipyramid.Statements2

/-!
# Two comparisons of slopes at the view along an edge

The points and the view `u = Q - R` are those of `ThreeSlidesAlongABaseEdge`. Here `x j` is the corner, `x i` is at most as high as the tip and
`0 < m`: the case where the slides of that module do not apply. The motion is chosen from the metric: `lev` gives two linear functions which vanish
on `Q`, and one free number `k₀` has to lie in an interval. Two inequalities say that the interval is not empty.

- `solve`: the ten inequalities, for a given number `k₀`.
- `of_number`: the view next to `u`.
- `signs`: at `u`, one positive determinant gives the signs which the number `k₀` needs.
- `two_comparisons`: the theorem.
- `ex_isLocallyRupert`: an example.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra.TwoComparisons

open ThreeSlides

/-- `⟪F, B⟫`, corrected by a multiple of the height `⟪W, B⟫` such that it vanishes on `Q`. -/
noncomputable def lev (W Q F B : ℝ³) : ℝ := ⟪F, B⟫ - ⟪W, B⟫ / ⟪W, Q⟫ * ⟪F, Q⟫

theorem lev_three (W Q F A B C : ℝ³) (α β γ : ℝ) :
    lev W Q F (α • A + β • B + γ • C) = α * lev W Q F A + β * lev W Q F B + γ * lev W Q F C := by
  simp only [lev, inner_add_right, real_inner_smul_right]; ring

theorem lev_form (W Q P B : ℝ³) (m : ℝ) : lev W Q (Q + m • P) B = lev W Q Q B + m * lev W Q P B := by
  simp only [lev, inner_add_left, real_inner_smul_left]; ring

/-- The difference of the two screen coordinates of the velocity, `v2 - m * v1`, with the free number `k`. -/
noncomputable def diff (W Q F Z : ℝ³) (k : ℝ) (B : ℝ³) : ℝ :=
  ⟪W, B⟫ / ⟪W, Z⟫ * lev W Q F Z - lev W Q F B + k * (⟪W, Z⟫ - ⟪W, B⟫)

/-- **The ten inequalities.** `H = lev W Q Q`, `G = lev W Q (Q + m • P)`, `V = diff`. The motion turns at unit speed, `v2 = -H`, `v1 = (v2 - V) / m`.
Then a small correction makes the three equalities strict. -/
theorem solve {A K m k : ℝ} {W P Q X Z : ℝ³} (A0 : 0 < A) (K0 : 0 < K) (m0 : 0 < m) (q0 : 0 < ⟪W, Q⟫) (z0 : 0 < ⟪W, Z⟫) (zq : ⟪W, Z⟫ < ⟪W, Q⟫)
    (k0 : k < 0) (hX : 0 < lev W Q Q X) (hZ : 0 < lev W Q Q Z) (gZ : 0 < lev W Q (Q + m • P) Z)
    (vX : 0 < diff W Q (Q + m • P) Z k X + (1 - m / A) * lev W Q Q X) (vP : diff W Q (Q + m • P) Z k P < 0)
    (vPH : diff W Q (Q + m • P) Z k P + lev W Q Q P < 0) : Solvable A K m W P Q X Z := by
  have qne := q0.ne'
  have zne := z0.ne'
  have mne := m0.ne'
  obtain ⟨F, hF⟩ : ∃ F, F = Q + m • P := ⟨_, rfl⟩
  rw [← hF] at gZ vX vP vPH
  have FB : ∀ B, ⟪F, B⟫ = ⟪Q, B⟫ + m * ⟪P, B⟫ := fun B => by rw [hF, inner_add_left, real_inner_smul_left]
  obtain ⟨e, he⟩ : ∃ e, e = -(k * ⟪W, Z⟫) / m := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (⟪Q, Q⟫ / ⟪W, Q⟫ - ⟪F, Q⟫ / ⟪W, Q⟫ - lev W Q F Z / ⟪W, Z⟫ + k) / m := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = ⟪Q, Q⟫ / ⟪W, Q⟫ := ⟨_, rfl⟩
  have a2 : ∀ B, v2 W Q 1 0 h B = -lev W Q Q B := fun B => by rw [hh]; unfold v2 lev; ring
  have a1 : ∀ B, v1 W P e g 1 B = (-lev W Q Q B - diff W Q F Z k B) / m := fun B => by
    rw [he, hg]; unfold v1 diff
    generalize lev W Q F Z = c
    unfold lev; rw [FB B]; field_simp; ring
  -- the correction
  have b1 : ∀ B, v1 W P (3 / m) 0 0 B = 3 / m := fun B => by unfold v1; ring
  have b2 : ∀ B, v2 W Q 0 2 (-1 / ⟪W, Q⟫) B = 2 - ⟪W, B⟫ / ⟪W, Q⟫ := fun B => by unfold v2; ring
  have H0 : lev W Q Q 0 = 0 := by simp [lev]
  have HQ : lev W Q Q Q = 0 := by unfold lev; field_simp; ring
  have V0 : diff W Q F Z k 0 = k * ⟪W, Z⟫ := by simp [diff, lev]
  have VQ : diff W Q F Z k Q = ⟪W, Q⟫ * lev W Q F Z / ⟪W, Z⟫ + -k * (⟪W, Q⟫ - ⟪W, Z⟫) := by
    have : lev W Q F Q = 0 := by unfold lev; field_simp; ring
    unfold diff; rw [this]; ring
  have VZ : diff W Q F Z k Z = 0 := by unfold diff; field_simp; ring
  have VQ0 : 0 < diff W Q F Z k Q := by
    rw [VQ]
    exact add_pos (div_pos (mul_pos q0 gZ) z0) (mul_pos (neg_pos.2 k0) (sub_pos.2 zq))
  have e0 : 0 < e := by rw [he]; exact div_pos (neg_pos.2 (mul_neg_of_neg_of_pos k0 z0)) m0
  refine of_correction e g 1 0 h (3 / m) 0 0 2 (-1 / ⟪W, Q⟫) fun n => ?_
  fin_cases n <;> simp only [rows, Fin.reduceFinMk, Matrix.cons_val]
  · refine .inl ?_
    rw [a1, H0, V0, neg_zero, zero_sub]
    exact div_pos (neg_pos.2 (mul_neg_of_neg_of_pos k0 z0)) m0
  · refine .inr ⟨by rw [a2, H0, neg_zero], ?_⟩
    rw [b2, inner_zero_right, zero_div, sub_zero]; exact two_pos
  · refine .inr ⟨by rw [a2, HQ, neg_zero], ?_⟩
    rw [b2, div_self qne]; norm_num
  · refine .inl (lt_of_lt_of_eq (show 0 < A / m * diff W Q F Z k Q from mul_pos (div_pos A0 m0) VQ0) ?_)
    rw [a2, a1, HQ]; ring
  · refine .inl (lt_of_lt_of_eq (mul_pos (div_pos A0 m0) vX) ?_)
    rw [a2, a1]; field_simp; ring
  · have s : 0 < diff W Q F Z k X + lev W Q Q X := by
      have := mul_pos (div_pos m0 A0) hX
      linear_combination vX + this
    refine .inl (lt_of_lt_of_eq (show 0 < K / m * (diff W Q F Z k X + lev W Q Q X) + lev W Q Q X from
      add_pos (mul_pos (div_pos K0 m0) s) hX) ?_)
    rw [a2, a1]; field_simp; ring
  · refine .inl (lt_of_lt_of_eq (show 0 < K / m * lev W Q Q Z + lev W Q Q Z from add_pos (mul_pos (div_pos K0 m0) hZ) hZ) ?_)
    rw [a2, a1, VZ]; field_simp; ring
  · refine .inr ⟨by rw [a2, a1, VZ]; field_simp; ring, ?_⟩
    rw [b1, b2]
    have : 0 < ⟪W, Z⟫ / ⟪W, Q⟫ := div_pos z0 q0
    have e3 : m * (3 / m) = 3 := by field_simp
    rw [e3]; linarith only [this]
  · refine .inl (lt_of_lt_of_eq (neg_pos.2 vP) ?_)
    rw [a2, a1]; field_simp; ring
  · refine .inl (lt_of_lt_of_eq (show 0 < -(diff W Q F Z k P + lev W Q Q P) / m from div_pos (neg_pos.2 vPH) m0) ?_)
    rw [a1]; ring

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {i j k : Fin 3} {P Q R X Z : ℝ³}

/-- **The view next to `u`.** All inequalities of `solve` are strict, so they hold at the views next to `u` if they hold at `u`. -/
theorem of_number (D : Data x q i j k P Q R) (hX : X = ![x 3, x 4, x 5] i - x 6) (hZ : Z = ![x 3, x 4, x 5] k - x 6) {κ m : ℝ}
    (hm : m = (q k i - 1) / (q k j + q k k)) (m0 : 0 < m) (z0 : 0 < ⟪Q - R, Z⟫) (zq : ⟪Q - R, Z⟫ < ⟪Q - R, Q⟫) (k0 : κ < 0)
    (HX : 0 < lev (Q - R) Q Q X) (HZ : 0 < lev (Q - R) Q Q Z) (GZ : 0 < lev (Q - R) Q (Q + m • P) Z)
    (vX : 0 < diff (Q - R) Q (Q + m • P) Z κ X + (1 - m / (q i i / (q i j + q i k - 1))) * lev (Q - R) Q Q X)
    (vP : diff (Q - R) Q (Q + m • P) Z κ P < 0) (vPH : diff (Q - R) Q (Q + m • P) Z κ P + lev (Q - R) Q Q P < 0) :
    IsLocallyRupert (Finset.univ.image x) := by
  have H := D.shape
  refine D.throughQ one_pos ?_
  -- the view and the three numbers of the shape, as functions of the size of the tilt
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ³, W = fun ε => (Q - R) - ε • ((-1 : ℝ) • ((q i j + q i k - 1 - 1) • Q + q i i • P)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, M = fun ε => (q k i + ε * (-q k k * -1 * q i i) - 1) /
      (q k j + q k k + ε * (-q k k * -1 * (q i j + q i k - 1 - 1))) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun ε => (q i i + ε * (-q i k * -1 * q i i)) /
      (q i j + q i k + ε * (-q i k * -1 * (q i j + q i k - 1 - 1)) - 1) := ⟨_, rfl⟩
  have W0 : W 0 = Q - R := by rw [hW]; simp
  have M0 : M 0 = m := by rw [hM, hm]; simp
  have A0 : A 0 = q i i / (q i j + q i k - 1) := by rw [hA]; simp
  have cW : ContinuousAt W 0 := by rw [hW]; fun_prop
  have cM : ContinuousAt M 0 := by
    rw [hM]; exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using H.st0.ne')
  have cA : ContinuousAt A 0 := by
    rw [hA]; exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using (sub_pos.2 H.bc1).ne')
  have ch : ∀ B, ContinuousAt (fun ε => ⟪W ε, B⟫) 0 := fun B => cW.inner continuousAt_const
  have q0 : 0 < ⟪Q - R, Q⟫ := z0.trans zq
  have qne : ⟪W 0, Q⟫ ≠ 0 := by rw [W0]; exact q0.ne'
  have zne : ⟪W 0, Z⟫ ≠ 0 := by rw [W0]; exact z0.ne'
  have cF : ContinuousAt (fun ε => Q + M ε • P) 0 := continuousAt_const.add (cM.smul continuousAt_const)
  have cH : ∀ B, ContinuousAt (fun ε => lev (W ε) Q Q B) 0 := fun B => by
    unfold lev; exact continuousAt_const.sub (((ch B).div (ch Q) qne).mul continuousAt_const)
  have cG : ∀ B, ContinuousAt (fun ε => lev (W ε) Q (Q + M ε • P) B) 0 := fun B => by
    unfold lev; exact (cF.inner continuousAt_const).sub (((ch B).div (ch Q) qne).mul (cF.inner continuousAt_const))
  have cV : ∀ B, ContinuousAt (fun ε => diff (W ε) Q (Q + M ε • P) Z κ B) 0 := fun B => by
    unfold diff
    exact ((((ch B).div (ch Z) zne).mul (cG Z)).sub (cG B)).add (continuousAt_const.mul ((ch Z).sub (ch B)))
  have e1 := pos_near (ch Z) (by rw [W0]; exact z0)
  have e2 := pos_near (f := fun ε => ⟪W ε, Q⟫ - ⟪W ε, Z⟫) ((ch Q).sub (ch Z)) (by rw [W0]; exact sub_pos.2 zq)
  have e3 := pos_near cM (by rw [M0]; exact m0)
  have e4 := pos_near (cH X) (by rw [W0]; exact HX)
  have e5 := pos_near (cH Z) (by rw [W0]; exact HZ)
  have e6 := pos_near (cG Z) (by rw [W0, M0]; exact GZ)
  have e7 := pos_near (f := fun ε => diff (W ε) Q (Q + M ε • P) Z κ X + (1 - M ε / A ε) * lev (W ε) Q Q X)
    ((cV X).add ((continuousAt_const.sub (cM.div cA (by rw [A0]; exact H.A0.ne'))).mul (cH X))) (by rw [W0, M0, A0]; exact vX)
  have e8 := pos_near (f := fun ε => -diff (W ε) Q (Q + M ε • P) Z κ P) (cV P).neg (by rw [W0, M0]; exact neg_pos.2 vP)
  have e9 := pos_near (f := fun ε => -(diff (W ε) Q (Q + M ε • P) Z κ P + lev (W ε) Q Q P)) ((cV P).add (cH P)).neg
    (by rw [W0, M0]; exact neg_pos.2 vPH)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9] with ε e1 e2 e3 e4 e5 e6 e7 e8 e9
  intro V hV a' bc' st' l' ha hbc hst hl _ _ S
  have eV : W ε = V := by rw [hV, hW]
  have eM : (l' - 1) / st' = M ε := by rw [hl, hst, hM]
  have eA : a' / (bc' - 1) = A ε := by rw [ha, hbc, hA]
  have eX : x (top i) - x 6 = X := by rw [x_top x, hX]
  have eZ : x (top k) - x 6 = Z := by rw [x_top x, hZ]
  rw [eM, eA, eX, eZ]
  rw [eV] at e1 e2 e4 e5 e6 e7 e8 e9
  exact solve (eA ▸ S.A0) S.K0 e3 (e1.trans (sub_pos.1 e2)) e1 (sub_pos.1 e2) k0 e4 e5 e6 e7 (neg_pos.1 e8) (neg_pos.1 e9)

/-- **The signs at `u`.** `q₀`, `p`, `z` are the heights of `Q`, `P`, `Z`. Only `0 < H Z` is a condition on the metric. Then `0 < G Z`, and
`z (G P - H P) - p (G Z) > 0` (with `G P - H P = m * lev u Q P P`). -/
theorem signs {P Q u Z : ℝ³} {l st t m : ℝ} (q0 : 0 < ⟪u, Q⟫) (p0 : ⟪u, P⟫ ≤ 0) (z0 : 0 < ⟪u, Z⟫) (hZ : Z = l • P + st • Q + (-t) • u)
    (t0 : 0 ≤ t) (l0 : 0 < l) (m0 : 0 < m) (ms : m * st = l - 1) (PQ : ∀ h : ℝ, P + h • Q ≠ 0) (HZ : 0 < lev u Q Q Z) :
    0 < lev u Q (Q + m • P) Z ∧ 0 < ⟪u, Z⟫ * (m * lev u Q P P) - ⟪u, P⟫ * lev u Q (Q + m • P) Z := by
  have qne := q0.ne'
  have u0 : u ≠ 0 := fun k => by rw [k, inner_zero_left] at q0; exact lt_irrefl 0 q0
  have uu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 u0
  have une := uu.ne'
  obtain ⟨h, hh⟩ : ∃ h, h = -⟪u, P⟫ / ⟪u, Q⟫ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ⟪u, Z⟫ / ⟪u, Q⟫ := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = t * ⟪u, u⟫ / ⟪u, Q⟫ := ⟨_, rfl⟩
  have h0 : 0 ≤ h := hh ▸ div_nonneg (neg_nonneg.2 p0) q0.le
  have v0 : 0 < v := hv ▸ div_pos z0 q0
  have τ0 : 0 ≤ τ := hτ ▸ div_nonneg (mul_nonneg t0 uu.le) q0.le
  have hq : ⟪u, P⟫ = -(h * ⟪u, Q⟫) := by rw [hh]; field_simp
  have vq : ⟪u, Z⟫ = v * ⟪u, Q⟫ := by rw [hv]; field_simp
  have stv : st = v - l * (-h) + τ := by
    have e : ⟪u, Z⟫ = l * ⟪u, P⟫ + st * ⟪u, Q⟫ + -t * ⟪u, u⟫ := by
      rw [hZ]; simp only [inner_add_right, real_inner_smul_right]
    have : (st - (v - l * (-h) + τ)) * ⟪u, Q⟫ = 0 := by
      have tq : τ * ⟪u, Q⟫ = t * ⟪u, u⟫ := by rw [hτ]; field_simp
      linear_combination vq - e - tq - l * hq
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right qne)
  -- the two vectors on the screen
  obtain ⟨C, hC⟩ : ∃ C, C = P + h • Q := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Z - v • Q := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Q - (⟪u, Q⟫ / ⟪u, u⟫) • u := ⟨_, rfl⟩
  have uC : ⟪u, C⟫ = 0 := by rw [hC, inner_add_right, real_inner_smul_right, hq]; ring
  have uE : ⟪u, E⟫ = 0 := by rw [hE, inner_sub_right, real_inner_smul_right, vq]; ring
  have UB : ∀ B, ⟪u, B⟫ = 0 → ⟪U, B⟫ = ⟪Q, B⟫ := fun B b => by rw [hU, inner_sub_left, real_inner_smul_left, b, mul_zero, sub_zero]
  have E_eq : E = l • C + τ • U := by
    have e : τ • U = τ • Q - t • u := by
      have : τ * (⟪u, Q⟫ / ⟪u, u⟫) = t := by rw [hτ]; field_simp
      rw [hU, smul_sub, smul_smul, this]
    rw [e, hE, hZ, hC, stv]; module
  have W0 : 0 ≤ ⟪Q, U⟫ := by
    have cs := real_inner_mul_inner_self_le u Q
    have e : ⟪Q, U⟫ = (⟪u, u⟫ * ⟪Q, Q⟫ - ⟪u, Q⟫ * ⟪u, Q⟫) / ⟪u, u⟫ := by
      rw [hU, inner_sub_right, real_inner_smul_right, real_inner_comm u Q]; field_simp
    rw [e]; exact div_nonneg (sub_nonneg.2 cs) uu.le
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ⟪Q, E⟫ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⟪Q, C⟫ := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = ⟪C, C⟫ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ⟪E, E⟫ := ⟨_, rfl⟩
  have N0 : 0 ≤ N := hN ▸ real_inner_self_nonneg
  have c20 : 0 < c2 := hc2 ▸ real_inner_self_pos.2 (hC ▸ PQ h)
  have HZY : lev u Q Q Z = Y := by
    rw [hY, hE, inner_sub_right, real_inner_smul_right, hv]; rfl
  have Y0 : 0 < Y := HZY ▸ HZ
  have YL : Y = l * L + τ * ⟪Q, U⟫ := by rw [hY, hL, E_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have NC : N = l * ⟪C, E⟫ + τ * Y := by
    rw [hN, hY, ← UB E uE]; nth_rw 1 [E_eq]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have PE : ⟪P, E⟫ = ⟪C, E⟫ - h * Y := by
    rw [hY, hC, inner_add_left, real_inner_smul_left]; ring
  have PC : ⟪P, C⟫ = c2 - h * L := by
    have : c2 = ⟪P, C⟫ + h * L := by
      rw [hc2, hL]; nth_rw 1 [hC]
      rw [inner_add_left, real_inner_smul_left]
    rw [this]; ring
  have HPZ : lev u Q P Z = ⟪P, E⟫ := by
    rw [hE, inner_sub_right, real_inner_smul_right, hv]; rfl
  have HPP : lev u Q P P = ⟪P, C⟫ := by
    rw [hC, inner_add_right, real_inner_smul_right, hh]; unfold lev; ring
  have G : lev u Q (Q + m • P) Z = Y + m * (⟪C, E⟫ - h * Y) := by rw [lev_form, HZY, HPZ, PE]
  have lG : l * lev u Q (Q + m • P) Z = (1 + m * v) * Y + m * N := by
    rw [G]; linear_combination -m * NC - Y * ms + m * Y * stv
  have G0 : 0 < lev u Q (Q + m • P) Z := by
    refine pos_of_mul_pos_right (a := l) (lG ▸ ?_) l0.le
    exact add_pos_of_pos_of_nonneg (mul_pos (add_pos one_pos (mul_pos m0 v0)) Y0) (mul_nonneg m0.le N0)
  refine ⟨G0, ?_⟩
  have e : l * (⟪u, Z⟫ * (m * lev u Q P P) - ⟪u, P⟫ * lev u Q (Q + m • P) Z) =
      ⟪u, Q⟫ * (v * m * l * c2 + h * (Y + m * v * τ * ⟪Q, U⟫ + m * N)) := by
    rw [HPP, PC, vq, hq]
    linear_combination h * ⟪u, Q⟫ * lG + h * ⟪u, Q⟫ * m * v * YL
  refine pos_of_mul_pos_right (a := l) (e ▸ mul_pos q0 ?_) l0.le
  refine add_pos_of_pos_of_nonneg (mul_pos (mul_pos (mul_pos v0 m0) l0) c20) (mul_nonneg h0 ?_)
  exact add_nonneg (add_nonneg Y0.le (mul_nonneg (mul_nonneg (mul_nonneg m0.le v0.le) τ0) W0)) (mul_nonneg m0.le N0)

/-- **The two comparisons.** `u = Q - R`, `z < q₀` the heights of `Z = x (3 + k) - x 6` and `Q`, `x` that of `X = x (3 + i) - x 6`, `p ≤ 0` that of
`P`. `H = lev u Q Q`, `F = Q + m • P`, `λ = 1 - m / a * (b + c - 1)`. -/
theorem two_comparisons (D : Data x q i j k P Q R) (hX : X = ![x 3, x 4, x 5] i - x 6) (hZ : Z = ![x 3, x 4, x 5] k - x 6) {F : ℝ³} {m lam : ℝ}
    (hm : m = (q k i - 1) / (q k j + q k k)) (hF : F = Q + m • P) (hlam : lam = 1 - m / (q i i / (q i j + q i k - 1)))
    (t0 : 0 ≤ q k k) (faces : q i i * q k k ≤ q i k * q k i) (l1 : 1 < q k i) (p0 : ⟪Q - R, P⟫ ≤ 0) (z0 : 0 < ⟪Q - R, Z⟫)
    (xz : ⟪Q - R, X⟫ < ⟪Q - R, Z⟫) (zq : ⟪Q - R, Z⟫ < ⟪Q - R, Q⟫) (HZ : 0 < lev (Q - R) Q Q Z)
    (cT : ⟪Q - R, Z⟫ * (⟪F, X⟫ - lam * lev (Q - R) Q Q X) < ⟪Q - R, X⟫ * ⟪F, Z⟫)
    (cP : (⟪Q - R, Z⟫ - ⟪Q - R, P⟫) * (⟪F, X - P⟫ - lam * lev (Q - R) Q Q X) < (⟪Q - R, X⟫ - ⟪Q - R, P⟫) * ⟪F, Z - P⟫ ∨
      0 ≤ ⟪F, ⟪Q - R, Z⟫ • P - ⟪Q - R, P⟫ • Z⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  -- the signs
  have H := D.shape
  have m0 : 0 < m := hm ▸ div_pos (sub_pos.2 l1) H.st0
  have q0 : 0 < ⟪Q - R, Q⟫ := z0.trans zq
  have eX : X = q i i • P + (q i j + q i k) • Q + (-q i k) • (Q - R) := hX.trans (D.inQ i)
  have eZ : Z = q k i • P + (q k j + q k k) • Q + (-q k k) • (Q - R) := hZ.trans (D.inQ k)
  have PQ : ∀ h : ℝ, P + h • Q ≠ 0 := fun h e => by
    have := (coeffs_zero D.det.2 (a := h) (b := 1) (c := 0) (by rw [← e]; module)).2.1
    exact one_ne_zero this
  have HQ : lev (Q - R) Q Q Q = 0 := by
    have := q0.ne'
    unfold lev; field_simp; ring
  have HX : 0 < lev (Q - R) Q Q X := by
    have hu : lev (Q - R) Q Q (Q - R) ≤ 0 := by
      have e : lev (Q - R) Q Q (Q - R) = (⟪Q - R, Q⟫ * ⟪Q - R, Q⟫ - ⟪Q - R, Q - R⟫ * ⟪Q, Q⟫) / ⟪Q - R, Q⟫ := by
        have := q0.ne'
        unfold lev; rw [real_inner_comm (Q - R) Q]; field_simp
      rw [e]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (real_inner_mul_inner_self_le _ _)) q0.le
    have a := lev_three (Q - R) Q Q P Q (Q - R) (q i i) (q i j + q i k) (-q i k)
    have b := lev_three (Q - R) Q Q P Q (Q - R) (q k i) (q k j + q k k) (-q k k)
    rw [← eX, HQ] at a
    rw [← eZ, HQ] at b
    have e : q k i * lev (Q - R) Q Q X = q i i * lev (Q - R) Q Q Z + (q i k * q k i - q i i * q k k) * -lev (Q - R) Q Q (Q - R) := by
      rw [a, b]; ring
    refine pos_of_mul_pos_right (a := q k i) (e ▸ ?_) H.l0.le
    exact add_pos_of_pos_of_nonneg (mul_pos H.a0 HZ) (mul_nonneg (sub_nonneg.2 faces) (neg_nonneg.2 hu))
  have ms : m * (q k j + q k k) = q k i - 1 := by rw [hm, div_mul_cancel₀ _ H.st0.ne']
  obtain ⟨GZ, N3⟩ := signs q0 p0 z0 eZ t0 H.l0 m0 ms PQ HZ
  rw [← hF] at GZ N3
  -- the interval for the number
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪Q - R, P⟫ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ⟪Q - R, Z⟫ := ⟨_, rfl⟩
  obtain ⟨xx, hxx⟩ : ∃ xx, xx = ⟪Q - R, X⟫ := ⟨_, rfl⟩
  obtain ⟨HXv, hHX⟩ : ∃ a, a = lev (Q - R) Q Q X := ⟨_, rfl⟩
  obtain ⟨GX, hGX⟩ : ∃ a, a = lev (Q - R) Q F X := ⟨_, rfl⟩
  obtain ⟨GP, hGP⟩ : ∃ a, a = lev (Q - R) Q F P := ⟨_, rfl⟩
  obtain ⟨Gz, hGz⟩ : ∃ a, a = lev (Q - R) Q F Z := ⟨_, rfl⟩
  have zz : 0 < z := hz ▸ z0
  have zx : 0 < z - xx := by rw [hz, hxx]; exact sub_pos.2 xz
  have zp : 0 < z - p := by rw [hz, hp]; exact sub_pos.2 (p0.trans_lt z0)
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = (GX - lam * HXv - xx / z * Gz) / (z - xx) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = (GP - p / z * Gz) / (z - p) := ⟨_, rfl⟩
  have FX : ⟪F, X⟫ = GX + xx / ⟪Q - R, Q⟫ * ⟪F, Q⟫ := by rw [hGX, hxx]; unfold lev; ring
  have FZ : ⟪F, Z⟫ = Gz + z / ⟪Q - R, Q⟫ * ⟪F, Q⟫ := by rw [hGz, hz]; unfold lev; ring
  have FP : ⟪F, P⟫ = GP + p / ⟪Q - R, Q⟫ * ⟪F, Q⟫ := by rw [hGP, hp]; unfold lev; ring
  have c1 : z * (GX - lam * HXv) < xx * Gz := by
    rw [← hz, ← hxx, ← hHX, FX, FZ] at cT
    linear_combination cT
  have lo0 : lo < 0 := by
    have e : GX - lam * HXv - xx / z * Gz = (z * (GX - lam * HXv) - xx * Gz) / z := by field_simp
    rw [hlo, e]; exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.2 c1) zz) zx
  have lohi : lo < hi := by
    rcases cP with c | c
    · rw [← hz, ← hxx, ← hp, ← hHX, inner_sub_right, inner_sub_right, FX, FZ, FP] at c
      rw [hlo, hhi, div_lt_div_iff₀ zx zp]
      have e : (GP - p / z * Gz) * (z - xx) - (GX - lam * HXv - xx / z * Gz) * (z - p) =
          (z - xx) * GP + (xx - p) * Gz - (z - p) * (GX - lam * HXv) := by field_simp; ring
      refine sub_pos.1 (e ▸ sub_pos.2 ?_)
      linear_combination c
    · refine lo0.trans_le (hhi ▸ div_nonneg ?_ zp.le)
      rw [← hz, ← hp, inner_sub_right, real_inner_smul_right, real_inner_smul_right, FZ, FP] at c
      have e : GP - p / z * Gz = (z * GP - p * Gz) / z := by field_simp
      rw [e]; refine div_nonneg ?_ zz.le
      linear_combination c
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (lo + min 0 hi) / 2 := ⟨_, rfl⟩
  have lom : lo < min 0 hi := lt_min lo0 lohi
  have klo : lo < κ := by rw [hκ]; linarith only [lom]
  have km : κ < min 0 hi := by rw [hκ]; linarith only [lom]
  have k0 : κ < 0 := km.trans_le (min_le_left _ _)
  have khi : κ < hi := km.trans_le (min_le_right _ _)
  have zne := zz.ne'
  have VP : diff (Q - R) Q F Z κ P = (κ - hi) * (z - p) := by
    unfold diff; rw [← hz, ← hp, ← hGz, ← hGP, hhi]
    have := zp.ne'
    field_simp; ring
  refine of_number D hX hZ (κ := κ) hm m0 z0 zq k0 HX HZ (hF ▸ GZ) ?_ ?_ ?_
  · rw [← hF, ← hlam]
    have e : diff (Q - R) Q F Z κ X + lam * lev (Q - R) Q Q X = (κ - lo) * (z - xx) := by
      unfold diff; rw [← hz, ← hxx, ← hGz, ← hGX, ← hHX, hlo]
      have := zx.ne'
      field_simp; ring
    rw [e]; exact mul_pos (sub_pos.2 klo) zx
  · rw [← hF, VP]; exact mul_neg_of_neg_of_pos (sub_neg.2 khi) zp
  · rw [← hF]
    have e : z * (diff (Q - R) Q F Z κ P + lev (Q - R) Q Q P) = κ * (z * (z - p)) - (z * (m * lev (Q - R) Q P P) - p * lev (Q - R) Q F Z) := by
      have g : lev (Q - R) Q F P = lev (Q - R) Q Q P + m * lev (Q - R) Q P P := by rw [hF, lev_form]
      unfold diff; rw [← hz, ← hp, g]
      field_simp; ring
    refine neg_of_mul_neg_right (a := z) (e ▸ sub_neg.2 ?_) zz.le
    rw [← hz, ← hp] at N3
    exact (mul_neg_of_neg_of_pos k0 (mul_pos zz zp)).trans N3

/-! ## An exact example -/

/-- The second comparison is needed here: `⟪F, z • P - p • Z⟫ < 0`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1, 6, 2], !₂[-9, -8, -5], !₂[7, -2, 7], !₂[-4, -58/5, 21/5], !₂[39/20, -39/5, 79/10], !₂[-83/10, -54/5, 2/5], !₂[0, 0, 0]]

noncomputable def exq : Fin 3 → Fin 3 → ℝ := ![![1, 9/5, 8/5], ![19/20, 5/4, 7/4], ![11/10, 19/10, 11/10]]

/-- Evaluates the coordinates of the example. -/
local macro "nums" : tactic => `(tactic|
  (simp only [ex, exq, lev, MinimalityExtra.det3, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons]
   norm_num))

theorem ex_data : Data ex exq 0 1 2 (ex 0 - ex 6) (ex 1 - ex 6) (ex 2 - ex 6) where
  ij := by decide
  jk := by decide
  ik := by decide
  coords o := by
    ext c
    fin_cases o <;> fin_cases c <;> simp [ex, exq, Fin.sum_univ_three] <;> norm_num
  indep := by nums
  hP := rfl
  hQ := rfl
  hR := rfl
  shape := by constructor <;> nums
  inside := by constructor <;> nums

theorem ex_isLocallyRupert : IsLocallyRupert (Finset.univ.image ex) := by
  refine two_comparisons ex_data (X := ex 3 - ex 6) (Z := ex 5 - ex 6) rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl ?_) <;> nums

end MinimalityExtra.TwoComparisons
