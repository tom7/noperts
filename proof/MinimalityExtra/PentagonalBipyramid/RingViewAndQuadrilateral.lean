module

public import MinimalityExtra.PentagonalBipyramid.TwoOutlines

/-!
# A bipyramid over a pentagon: a view of the ring and a view of a quadrilateral

Proofs of `BipyramidWithARingViewAndAQuadrilateralViewIsLocallyRupert` and of its limit case
`BipyramidWithARingViewAndTheLimitQuadrilateralViewIsLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace RingAndQuadrilateral

open Minimality.TricappedViews (on off off')
open SweepThroughAFace

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k R H s0 s1 G N u v F I t q : ℝ}

/-- The turns of the quadrilateral `0 5 2 6` and of the ring. -/
noncomputable def quadTurn (a b m i d f J c k : ℝ) (j : Fin 4) : ℝ → ℝ → ℝ → ℝ :=
  turnOf a b m i d f J c k (![0, 5, 2, 6] j) (![0, 5, 2, 6] (j + 1)) (![0, 5, 2, 6] (j + 2))

noncomputable def ringTurn (a b m i d f J c k : ℝ) (j : Fin 5) : ℝ → ℝ → ℝ → ℝ :=
  turnOf a b m i d f J c k (![0, 1, 2, 3, 4] j) (![0, 1, 2, 3, 4] (j + 1)) (![0, 1, 2, 3, 4] (j + 2))

/-- No turn of the quadrilateral is right at `C' + t g`. -/
theorem quad_wt (a1 : 1 < a) (b0 : 0 < b) (m0 : 0 < m) (k0 : 0 < k) (c0 : 0 < c) (J0 : 0 < J) (J1 : J < 1) (t0 : 0 < t)
    (cross : 0 < c * (1 + m + t) + b * (J + k - 1)) (j : Fin 4) : quadTurn a b m i d f J c k j 1 (-b) (m + t) < 0 := by
  have a0 : 0 < a := one_pos.trans a1
  have a0' := a0.ne'
  fin_cases j
  · have e : quadTurn a b m i d f J c k 0 1 (-b) (m + t) = -(a * (b * k + c * m) + t * (b * (1 - J) + c * (a - 1))) / a := by
      simp [quadTurn, turnOf, cp, ce, cg]; field_simp; ring
    refine e ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos (mul_pos a0 (add_pos (mul_pos b0 k0) (mul_pos c0 m0)))
      (mul_pos t0 (add_pos (mul_pos b0 (sub_pos.2 J1)) (mul_pos c0 (sub_pos.2 a1)))))) a0
  · have e : quadTurn a b m i d f J c k 1 1 (-b) (m + t) = -(b * (a + t)) / a := by
      simp [quadTurn, turnOf, cp, ce, cg]; field_simp; ring
    exact e ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos b0 (add_pos a0 t0))) a0
  · have e : quadTurn a b m i d f J c k 2 1 (-b) (m + t) = -((a + t) * (b * J + c)) / a := by
      simp [quadTurn, turnOf, cp, ce, cg]; field_simp; ring
    exact e ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (add_pos a0 t0) (add_pos (mul_pos b0 J0) c0))) a0
  · have e : quadTurn a b m i d f J c k 3 1 (-b) (m + t) = -(c * (1 + m + t) + b * (J + k - 1)) := by
      simp [quadTurn, turnOf, cp, ce, cg]; field_simp; ring
    exact e ▸ neg_neg_of_pos cross

/-- No turn of the quadrilateral is wrong at `(x 5 - x 0) + q (x 5 - x 2)`. -/
theorem quad_rq (a1 : 1 < a) (q0 : 0 ≤ q) (delta : b * (J + k - 1) ≤ c * (a - 1 - m)) (j : Fin 4) :
    quadTurn a b m i d f J c k j (1 - J + q * (1 - 1 / a)) (-c + q * (b / a)) (-k - q * (m / a)) ≤ 0 := by
  have a0 : 0 < a := one_pos.trans a1
  have a0' := a0.ne'
  have D : 0 ≤ c * (a - 1 - m) - b * (J + k - 1) := sub_nonneg.2 delta
  fin_cases j
  · refine le_of_eq ?_
    simp [quadTurn, turnOf, cp, ce, cg]; field_simp; ring
  · have e : quadTurn a b m i d f J c k 1 (1 - J + q * (1 - 1 / a)) (-c + q * (b / a)) (-k - q * (m / a)) = -(c * (a - 1 - m) - b * (J + k - 1)) / a := by
      simp [quadTurn, turnOf, cp, ce, cg]; field_simp; ring
    exact e ▸ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 D) a0.le
  · have e : quadTurn a b m i d f J c k 2 (1 - J + q * (1 - 1 / a)) (-c + q * (b / a)) (-k - q * (m / a)) = -((1 + q) * (c * (a - 1 - m) - b * (J + k - 1))) / a := by
      simp [quadTurn, turnOf, cp, ce, cg]; field_simp; ring
    exact e ▸ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg (by linarith) D)) a0.le
  · have e : quadTurn a b m i d f J c k 3 (1 - J + q * (1 - 1 / a)) (-c + q * (b / a)) (-k - q * (m / a)) = -(q * (c * (a - 1 - m) - b * (J + k - 1))) / a := by
      simp [quadTurn, turnOf, cp, ce, cg]; field_simp; ring
    exact e ▸ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg q0 D)) a0.le

/-- No turn of the ring is left at `C' + t g`. -/
theorem ring_wt (a1 : 1 < a) (b0 : 0 < b) (m0 : 0 < m) (c0 : 0 < c) (d0 : 0 < d) (J0 : 0 < J) (iJ : i < J) (di : d < i * b) (km : k ≤ J * m) (kf : k ≤ f) (t0 : 0 < t)
    (Z : 0 < c * (i * m - f) + d * (J * m - k) - b * (J * f - k * i) + t * (c * i + J * d - (c + d + b * (J - i)) / a)) (j : Fin 5) :
    ringTurn a b m i d f J c k j 1 (-b) (m + t) < 0 := by
  have a0 : 0 < a := one_pos.trans a1
  have a0' := a0.ne'
  fin_cases j
  · have e : ringTurn a b m i d f J c k 0 1 (-b) (m + t) = -(c * (i * m - f) + d * (J * m - k) - b * (J * f - k * i) + t * (c * i + J * d - (c + d + b * (J - i)) / a)) := by
      simp [ringTurn, turnOf, cp, ce, cg]; field_simp; ring
    exact e ▸ neg_neg_of_pos Z
  · have e : ringTurn a b m i d f J c k 1 1 (-b) (m + t) = -(t * (i * b - d)) / a := by
      simp [ringTurn, turnOf, cp, ce, cg]; field_simp; ring
    exact e ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos t0 (sub_pos.2 di))) a0
  · have e : ringTurn a b m i d f J c k 2 1 (-b) (m + t) = -t / a := by
      simp [ringTurn, turnOf, cp, ce, cg]; field_simp; ring
    exact e ▸ div_neg_of_neg_of_pos (neg_neg_of_pos t0) a0
  · have e : ringTurn a b m i d f J c k 3 1 (-b) (m + t) = k - J * m - t * J := by
      simp [ringTurn, turnOf, cp, ce, cg]; field_simp; ring
    rw [show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, e]; linarith [mul_pos t0 J0]
  · have e : ringTurn a b m i d f J c k 4 1 (-b) (m + t) = -(c * (i * m - f) + d * (J * m - k) - b * (J * f - k * i) + t * (c * i + J * d - (c + d + b * (J - i)) / a))
        - (f - k) - (J - i) * m - t * (J - i + (c + d + b * (J - i)) / a) := by
      simp [ringTurn, turnOf, cp, ce, cg]; field_simp; ring
    have L : 0 ≤ (c + d + b * (J - i)) / a := div_nonneg (by linarith [mul_nonneg b0.le (sub_pos.2 iJ).le]) a0.le
    rw [show (⟨4, by omega⟩ : Fin 5) = 4 from rfl, e]
    linarith [mul_nonneg (sub_pos.2 iJ).le m0.le, mul_nonneg t0.le (add_nonneg (sub_pos.2 iJ).le L)]

/-- The turn at `3` of the ring is left next to `(x 5 - x 0) + q (x 5 - x 2)`. -/
theorem ring_three (a1 : 1 < a) (m0 : 0 < m) (k0 : 0 < k) (J0 : 0 < J) (q0 : 0 ≤ q) {ε : ℝ} (ε0 : 0 < ε) :
    0 < ringTurn a b m i d f J c k 3 (1 - J + q * (1 - 1 / a) + ε) (-c + q * (b / a)) (-k - q * (m / a) - ε) := by
  have a0 : 0 < a := one_pos.trans a1
  have a0' := a0.ne'
  have e : ringTurn a b m i d f J c k 3 (1 - J + q * (1 - 1 / a) + ε) (-c + q * (b / a)) (-k - q * (m / a) - ε) =
      k + q * ((k * (a - 1) + J * m) / a) + ε * (k + J) := by
    simp [ringTurn, turnOf, cp, ce, cg]; field_simp; ring
  rw [e]
  exact add_pos (add_pos_of_pos_of_nonneg k0 (mul_nonneg q0 (div_nonneg (add_nonneg (mul_nonneg k0.le (sub_pos.2 a1).le) (mul_nonneg J0.le m0.le)) a0.le)))
    (mul_pos ε0 (add_pos k0 J0))

/-- A pentagonal outline: if the turn at one corner is positive, then all turns are. -/
theorem same_turn {u : ℝ³} {r : Fin 5 → Fin 7} (hr : Function.Injective r) (ho : HasOutline x u r)
    (h3 : 0 < det3 (x (r 4) - x (r 3)) (x (r 0) - x (r 4)) u) (j : Fin 5) : 0 < det3 (x (r (j + 1)) - x (r j)) (x (r (j + 2)) - x (r (j + 1))) u := by
  have eq : ∀ a b c : ℝ³, det3 (b - a) (c - b) u = det3 (b - a) (c - a) u := fun a b c => by simp only [det3, PiLp.sub_apply]; ring
  have ne : ∀ (i s t : Fin 5), s ≠ t → r (i + s) ≠ r (i + t) := fun i s t h e => h (add_left_cancel (hr e))
  have step : ∀ i : Fin 5, 0 < det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r i)) u →
      0 < det3 (x (r (i + 1 + 1)) - x (r (i + 1))) (x (r (i + 1 + 2)) - x (r (i + 1))) u := by
    intro i h
    have e11 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
    have e21 : i + 1 + 2 = i + 3 := by rw [add_assoc]; rfl
    obtain ⟨M, p, q, s⟩ := ho.2 (i + 1)
    have n01 : r i ≠ r (i + 1) := by simpa using ne i 0 1 (by decide)
    have n02 : r i ≠ r (i + 2) := by simpa using ne i 0 2 (by decide)
    have n31 : r (i + 3) ≠ r (i + 1) := ne i 3 1 (by decide)
    have n32 : r (i + 3) ≠ r (i + 2) := ne i 3 2 (by decide)
    have d := Minimality.QuadOutline.turn p q (s (r i) n01 (by rw [e11]; exact n02)) (by rw [e11, Minimality.QuadOutline.area_cycle]; exact h)
    rw [e11] at d q
    rw [e11, e21]
    exact Minimality.QuadOutline.flip p q (s (r (i + 3)) n31 (by rw [e11]; exact n32)) d
  have at3 : 0 < det3 (x (r (3 + 1)) - x (r 3)) (x (r (3 + 2)) - x (r 3)) u := by
    rw [← eq]; exact h3
  have at4 := step 3 at3
  have at0 := step _ at4
  have at1 := step _ at0
  have at2 := step _ at1
  rw [eq]
  fin_cases j
  exacts [at0, at1, at2, at3, at4]

end RingAndQuadrilateral

open RingAndQuadrilateral SweepThroughAFace in
open Minimality.TricappedViews (off off') in
theorem bipyramidWithARingViewAndAQuadrilateralViewIsLocallyRupert : BipyramidWithARingViewAndAQuadrilateralViewIsLocallyRupert := by
  intro x a b m i d f J c k R H s0 s1 G N u v F I t q Lt a1 delta km kf bs1 bs0 t0 Z X4 Y4 aG q0 r0 r1 r2 r4 A
  obtain ⟨U, V, W⟩ := Lt.ring
  obtain ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩ := W
  obtain ⟨-, -, -, -, -, -, -, -, es, hR, e1, e2, hG, hu, hN, hv, hF, hI⟩ := id Lt
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨-, b0, m0, k0, i0, di, L0, D0⟩ := W.pos
  have J0 : 0 < J := i0.trans iJ
  have a0 : 0 < a := one_pos.trans a1
  have U0 := f0 W es hR
  have U1 := f1 W hG hu
  have U2 := f2 W
  have U3 := f3 W
  have U4 := f4 W hF
  have V0 := g0 W e1 e2
  have V1 := g1 W hN hv
  have V2 := g2 W
  have V3 := g3 W
  have V4 := g4 W hI
  have R1 : 1 < R := by
    obtain ⟨τ, τ0, h⟩ := U0
    have := off W.a0 6 5 (by decide) (by decide)
    have e : ⟪U 0, x 6 - x 5⟫ = ⟪U 0, view x (-1) 0 1⟫ := by
      congr 1; unfold view; module
    rw [e, h] at this
    have := neg_of_mul_neg_right this τ0.le
    linarith
  have cross : 0 < c * (1 + m + t) + b * (J + k - 1) := by
    have h1 : b * s1 < R * (1 + m + t) := by
      have := mul_le_mul_of_nonneg_right R1.le (add_pos m0 t0).le
      linarith
    have h2 : R * (c * (1 + m + t) + b * (J + k - 1)) = c * (R * (1 + m + t) - b * s1) + b * (k * (R - 1)) := by
      linear_combination -b * hR
    refine pos_of_mul_pos_right (a := R) (h2 ▸ add_pos (mul_pos c0 (sub_pos.2 h1)) (mul_pos b0 (mul_pos k0 (sub_pos.2 R1)))) (one_pos.trans R1).le
  -- the view of the quadrilateral
  have p0 : 0 < R - b * s1 + m + t := by linarith
  have p5 : 0 < H + m - b * s0 + t := by linarith
  have e5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, quadTurn a b m i d f J c k j (1 + ε) (-b) (m + t) < 0 := by
    refine eventually_all.2 fun j => ?_
    have h := quad_wt (i := i) (d := d) (f := f) a1 b0 m0 k0 c0 J0 J1 t0 cross j
    have cont : Continuous fun ε : ℝ => quadTurn a b m i d f J c k j (1 + ε) (-b) (m + t) := by unfold quadTurn turnOf; fun_prop
    exact ((cont.tendsto 0).eventually_lt_const (by simpa using h)).filter_mono nhdsWithin_le_nhds
  have e6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ringTurn a b m i d f J c k j (1 + ε) (-b) (m + t) < 0 := by
    refine eventually_all.2 fun j => ?_
    have h := ring_wt a1 b0 m0 c0 d0 J0 iJ di km kf t0 Z j
    have cont : Continuous fun ε : ℝ => ringTurn a b m i d f J c k j (1 + ε) (-b) (m + t) := by unfold ringTurn turnOf; fun_prop
    exact ((cont.tendsto 0).eventually_lt_const (by simpa using h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, q1, q2, ε0, h0, h1, h4, h5, h6, h9⟩ :=
    (e5.and (e6.and ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin).and ((small _ R p0).and ((small _ 1 aG).and ((small (-(1 - b + m * F + F * t)) (-1) (neg_pos.2 X4)).and
      ((small _ H p5).and ((small (a + t) N (add_pos a0 t0)).and (small (-(I - b + m + t)) (-I) (neg_pos.2 Y4)))))))))).exists
  replace ε0 : 0 < ε := ε0
  have pU0 : 0 < ⟪U 0, view x (1 + ε) (-b) (m + t)⟫ := form_pos U0 (by linarith)
  have pU1 : 0 < ⟪U 1, view x (1 + ε) (-b) (m + t)⟫ := form_pos U1 (by
    have : 1 * (1 + ε) + u * -b + G * (m + t) = a + G * t + 1 * ε := by linear_combination -hu
    linarith)
  have pU2 : ⟪U 2, view x (1 + ε) (-b) (m + t)⟫ < 0 := form_neg U2 (by
    have : -(m / b) * -b = m := by field_simp
    linarith)
  have pU4 : ⟪U 4, view x (1 + ε) (-b) (m + t)⟫ < 0 := form_neg U4 (by linarith)
  have pV0 : 0 < ⟪V 0, view x (1 + ε) (-b) (m + t)⟫ := form_pos V0 (by linarith)
  have pV1 : 0 < ⟪V 1, view x (1 + ε) (-b) (m + t)⟫ := form_pos V1 (by
    have : N * (1 + ε) + v * -b + 1 * (m + t) = a + t + N * ε := by linear_combination -hv
    linarith)
  have pV2 : ⟪V 2, view x (1 + ε) (-b) (m + t)⟫ < 0 := form_neg V2 (by
    have : -(1 / b) * -b = 1 := by field_simp
    linarith)
  have pV4 : ⟪V 4, view x (1 + ε) (-b) (m + t)⟫ < 0 := form_neg V4 (by linarith)
  have O : HasOutline x (view x (1 + ε) (-b) (m + t)) ![0, 5, 2, 6] := by
    refine ⟨fun h => by rw [h, inner_zero_right] at pU0; exact lt_irrefl _ pU0, fun j => ?_⟩
    fin_cases j
    · exact side W.a0 W.a4 pU0 pU4
    · exact side W.a1 W.a2 pU1 pU2
    · exact side W.b1 W.b2 pV1 pV2
    · exact side W.b0 W.b4 pV0 pV4
  -- the limit of views of the ring
  set r := view x (1 - J + q * (1 - 1 / a)) (-c + q * (b / a)) (-k - q * (m / a)) with hr
  set y := fun δ : ℝ => view x (1 - J + q * (1 - 1 / a) + δ) (-c + q * (b / a)) (-k - q * (m / a) - δ) with hy
  have ye : ∀ δ, y δ = r + δ • (x 5 - x 6) := fun δ => by simp only [hy, hr, view]; module
  have re : r = (x 5 - x 0) + q • (x 5 - x 2) := by
    rw [diff W 5 0, diff W 5 2, hr]; simp only [cp, ce, cg, Matrix.cons_val, view]; module
  have rn : ∀ ve : ℝ, ve = -c + q * (b / a) → 1 - J + q * (1 - 1 / a) ≥ 0 := fun _ _ => by
    have : 1 / a ≤ 1 := (div_le_one a0).2 a1.le
    exact add_nonneg (sub_pos.2 J1).le (mul_nonneg q0 (sub_nonneg.2 this))
  have v0 : ⟪V 0, r⟫ ≤ 0 := form_nonpos V0 (by
    have : H * (1 - J + q * (1 - 1 / a)) + s0 * (-c + q * (b / a)) + 1 * (-k - q * (m / a)) = H - 1 + q * (H - (H + m - b * s0) / a) := by
      have h : H * (1 - J) - s0 * c - k = H - 1 := by linear_combination -e1
      rw [← h]; ring
    linarith)
  have v1 : ⟪V 1, r⟫ ≤ 0 := form_nonpos V1 (by
    have : N * (1 - J + q * (1 - 1 / a)) + v * (-c + q * (b / a)) + 1 * (-k - q * (m / a)) = (1 - J) * N - c * v - k + q * (N - 1) := by
      have h : v * b - m = N - a := by linear_combination hv
      have a0' := a0.ne'
      field_simp
      linear_combination q * h
    linarith)
  have v2 : ⟪V 2, r⟫ ≤ 0 := form_nonpos V2 (by
    have : (-1) * (1 - J + q * (1 - 1 / a)) + -(1 / b) * (-c + q * (b / a)) + 0 * (-k - q * (m / a)) = -(1 - J) + c / b - q := by
      have a0' := a0.ne'
      have b0' := b0.ne'
      field_simp; ring
    linarith)
  have v3 : ⟪V 3, r⟫ ≤ 0 := form_nonpos V3 (by linarith [rn _ rfl])
  have v4 : ⟪V 4, r⟫ ≤ 0 := form_nonpos V4 (by
    have : I * (1 - J + q * (1 - 1 / a)) + 1 * (-c + q * (b / a)) + 1 * (-k - q * (m / a)) = I - 1 + q * (I - (I - b + m) / a) := by
      have h : I * (1 - J) - c - k = I - 1 := by linear_combination -hI
      rw [← h]; ring
    linarith)
  have ring : ∀ δ : ℝ, 0 < δ → HasOutline x (y δ) ![0, 1, 2, 3, 4] := by
    intro δ δ0
    have pU : ∀ {s : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x s n → 5 ∈ s → 6 ∉ s → 0 < ⟪n, y δ⟫ := by
      intro s n h h5 h6
      have l0 := Minimality.TricappedViews.le h 0 5 h5
      have l2 := Minimality.TricappedViews.le h 2 5 h5
      have l6 := off h 6 5 h6 h5
      have neg : ∀ j, ⟪n, x 5 - x j⟫ = -⟪n, x j - x 5⟫ := fun j => by rw [← inner_neg_right, neg_sub]
      rw [ye, re, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, neg, neg, neg]
      linarith [mul_nonpos_of_nonneg_of_nonpos q0 l2, mul_neg_of_pos_of_neg δ0 l6]
    have nV : ∀ {s : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x s n → 6 ∈ s → 5 ∉ s → ⟪n, r⟫ ≤ 0 → ⟪n, y δ⟫ < 0 := by
      intro s n h h6 h5 h0
      have l5 := off h 5 6 h5 h6
      rw [ye, inner_add_right, real_inner_smul_right]
      linarith [mul_neg_of_pos_of_neg δ0 l5]
    have u0 := pU W.a0 (by decide) (by decide)
    have u1 := pU W.a1 (by decide) (by decide)
    have u2 := pU W.a2 (by decide) (by decide)
    have u3 := pU W.a3 (by decide) (by decide)
    have u4 := pU W.a4 (by decide) (by decide)
    have w0 := nV W.b0 (by decide) (by decide) v0
    have w1 := nV W.b1 (by decide) (by decide) v1
    have w2 := nV W.b2 (by decide) (by decide) v2
    have w3 := nV W.b3 (by decide) (by decide) v3
    have w4 := nV W.b4 (by decide) (by decide) v4
    refine ⟨fun h => by rw [h, inner_zero_right] at u0; exact lt_irrefl _ u0, fun j => ?_⟩
    fin_cases j
    · exact side W.a0 W.b0 u0 w0
    · exact side W.a1 W.b1 u1 w1
    · exact side W.a2 W.b2 u2 w2
    · exact side W.a3 W.b3 u3 w3
    · exact side W.a4 W.b4 u4 w4
  have inj4 : Function.Injective ![(0 : Fin 7), 5, 2, 6] := by decide
  have inj5 : Function.Injective ![(0 : Fin 7), 1, 2, 3, 4] := by decide
  have D2 : ∀ α β : ℝ, det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) * α * (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) * β) =
      det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ^ 2 * (α * β) := fun α β => by ring
  have quadEq : ∀ (j : Fin 4) (vp ve vg : ℝ), det3 (x (![0, 5, 2, 6] (j + 1)) - x (![0, 5, 2, 6] j)) (x (![0, 5, 2, 6] (j + 2)) - x (![0, 5, 2, 6] (j + 1))) (view x vp ve vg) =
      det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) * quadTurn a b m i d f J c k j vp ve vg := fun j vp ve vg => det_turn W _ _ _ _ _ _
  have ringEq : ∀ (j : Fin 5) (vp ve vg : ℝ), det3 (x (![0, 1, 2, 3, 4] (j + 1)) - x (![0, 1, 2, 3, 4] j)) (x (![0, 1, 2, 3, 4] (j + 2)) - x (![0, 1, 2, 3, 4] (j + 1))) (view x vp ve vg) =
      det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) * ringTurn a b m i d f J c k j vp ve vg := fun j vp ve vg => det_turn W _ _ _ _ _ _
  have left : ∀ δ : ℝ, 0 < δ → ∀ j : Fin 5, 0 < det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) * det3 (x (![0, 1, 2, 3, 4] (j + 1)) - x (![0, 1, 2, 3, 4] j))
      (x (![0, 1, 2, 3, 4] (j + 2)) - x (![0, 1, 2, 3, 4] (j + 1))) (y δ) := by
    intro δ δ0 j
    have h3 := ringEq 3 (1 - J + q * (1 - 1 / a) + δ) (-c + q * (b / a)) (-k - q * (m / a) - δ)
    have pos := ring_three (b := b) (i := i) (d := d) (f := f) (c := c) a1 m0 k0 J0 q0 δ0
    have o := ring δ δ0
    rcases lt_or_gt_of_ne (show det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 from D0) with D | D
    swap
    · exact mul_pos D (same_turn inj5 o (lt_of_lt_of_eq (mul_pos D pos) h3.symm) j)
    have neg : ∀ α β : ℝ³, det3 α β (-(y δ)) = -det3 α β (y δ) := fun α β => by simp only [det3, PiLp.neg_apply]; ring
    have o' : HasOutline x (-(y δ)) ![0, 1, 2, 3, 4] := by
      refine ⟨neg_ne_zero.2 o.1, fun l => ?_⟩
      obtain ⟨M, p, h⟩ := o.2 l
      exact ⟨M, by rw [inner_neg_right, p, neg_zero], h⟩
    have := same_turn inj5 o' (by
      refine lt_of_lt_of_eq (neg_pos.2 (mul_neg_of_neg_of_pos D pos)) ?_
      rw [neg]; exact congrArg _ h3.symm) j
    rw [neg] at this
    exact mul_pos_of_neg_of_neg D (neg_pos.1 this)
  have rw0 : r ≠ 0 := by
    intro h
    have h3 := ringEq 3 (1 - J + q * (1 - 1 / a)) (-c + q * (b / a)) (-k - q * (m / a))
    have e : ringTurn a b m i d f J c k 3 (1 - J + q * (1 - 1 / a)) (-c + q * (b / a)) (-k - q * (m / a)) = k + q * ((k * (a - 1) + J * m) / a) := by
      have a0' := a0.ne'
      simp [ringTurn, turnOf, cp, ce, cg]; field_simp; ring
    have pos : 0 < k + q * ((k * (a - 1) + J * m) / a) :=
      add_pos_of_pos_of_nonneg k0 (mul_nonneg q0 (div_nonneg (add_nonneg (mul_nonneg k0.le (sub_pos.2 a1).le) (mul_nonneg J0.le m0.le)) a0.le))
    rw [← hr, h, e] at h3
    have z : ∀ α β : ℝ³, det3 α β 0 = 0 := fun α β => by simp [det3]
    rw [z] at h3
    exact mul_ne_zero D0 pos.ne' h3.symm
  have mem : r ∈ closure {w' | HasOutline x w' ![0, 1, 2, 3, 4] ∧ ∀ j : Fin 5,
      det3 (x (![0, 1, 2, 3, 4] (j + 1)) - x (![0, 1, 2, 3, 4] j)) (x (![0, 1, 2, 3, 4] (j + 2)) - x (![0, 1, 2, 3, 4] (j + 1))) (view x (1 + ε) (-b) (m + t)) *
      det3 (x (![0, 1, 2, 3, 4] (j + 1)) - x (![0, 1, 2, 3, 4] j)) (x (![0, 1, 2, 3, 4] (j + 2)) - x (![0, 1, 2, 3, 4] (j + 1))) w' ≤ 0} := by
    have lim : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 r) := by
      have : Tendsto (fun δ : ℝ => r + δ • (x 5 - x 6)) (𝓝 0) (𝓝 r) := by
        have := (show Continuous fun δ : ℝ => r + δ • (x 5 - x 6) by fun_prop).tendsto 0
        simpa using this
      rw [show y = fun δ => r + δ • (x 5 - x 6) from funext ye]
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto lim (eventually_nhdsWithin_of_forall fun δ δ0 => ⟨ring δ δ0, fun j => ?_⟩)
    have h := left δ δ0 j
    rw [ringEq j (1 + ε)]
    have := mul_nonpos_of_nonpos_of_nonneg (q2 j).le h.le
    exact le_of_eq_of_le (by ring) this
  refine twoOutlinesWithOppositeTurnsAreLocallyRupert 7 1 2 x ![0, 5, 2, 6] ![0, 1, 2, 3, 4] (view x (1 + ε) (-b) (m + t)) r inj4 inj5 O (fun j => ?_) rw0 mem A
  change 0 ≤ det3 (x (![0, 5, 2, 6] (j + 1)) - x (![0, 5, 2, 6] j)) (x (![0, 5, 2, 6] (j + 2)) - x (![0, 5, 2, 6] (j + 1))) (view x (1 + ε) (-b) (m + t)) *
    det3 (x (![0, 5, 2, 6] (j + 1)) - x (![0, 5, 2, 6] j)) (x (![0, 5, 2, 6] (j + 2)) - x (![0, 5, 2, 6] (j + 1))) r
  rw [quadEq j, hr, quadEq j, D2]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg_of_nonpos_of_nonpos (q1 j).le (quad_rq a1 q0 delta j))

open RingAndQuadrilateral SweepThroughAFace in
open Minimality.TricappedViews (off) in
theorem bipyramidWithARingViewAndTheLimitQuadrilateralViewIsLocallyRupert : BipyramidWithARingViewAndTheLimitQuadrilateralViewIsLocallyRupert := by
  intro x a b m i d f J c k R H s0 s1 G N u v F I Lt a1 delta km kf bs1 bs0 X4 Y4 Z cb row
  obtain ⟨U, V, W⟩ := Lt.ring
  obtain ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩ := W
  obtain ⟨-, -, -, -, -, -, -, -, es, hR, e1, e2, hG, hu, hN, hv, hF, hI⟩ := id Lt
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨-, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans iJ
  have a0 : 0 < a := one_pos.trans a1
  have an := a0.ne'
  have V0 := g0 W e1 e2
  have V4 := g4 W hI
  have H1 : H < 1 := by
    have := below W V0 (off W.b0 5 6 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have I1 : I < 1 := by
    have := below W V4 (off W.b4 5 6 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have S0 : H + m - b * s0 < a := by
    have := below W V0 (off W.b0 2 6 (by decide) (by decide))
    simp [cp, ce, cg] at this
    have e : H * a⁻¹ + s0 * (-b / a) + (m / a - 1) = (H + m - b * s0 - a) / a := by field_simp; ring
    rw [e, div_lt_iff₀ a0] at this
    linarith
  have M0 : 0 < c * i + J * d := add_pos (mul_pos c0 i0) (mul_pos J0 d0)
  have L0 : 0 < c + d + b * (J - i) := add_pos (add_pos c0 d0) (mul_pos b0 (sub_pos.2 iJ))
  have key : (c * i + J * d) * (H + m - b * s0) = c * (i * m - f) + d * (J * m - k) - b * (J * f - k * i) + (c + d + b * (J - i)) := by
    linear_combination d * e1 + c * e2 + b * J * e2 - b * i * e1
  have slope : 0 < c * i + J * d - (c + d + b * (J - i)) / a := by
    have h1 : c + d + b * (J - i) ≤ (c * i + J * d) * (H + m - b * s0) := by rw [key]; linarith
    have h2 := mul_lt_mul_of_pos_left S0 M0
    rw [sub_pos, div_lt_iff₀ a0]; linarith
  obtain ⟨t, t0, h1, h2, h3⟩ := ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin).and
    ((small (-(1 - b + m * F)) (-F) (neg_pos.2 X4)).and ((small (-(I - b + m)) (-1) (neg_pos.2 Y4)).and (small a G a0)))).exists
  replace t0 : 0 < t := t0
  have c1 : -(1 - J) + c / b ≤ 0 := by
    have : c / b ≤ 1 - J := by rw [div_le_iff₀ b0]; linarith
    linarith
  exact bipyramidWithARingViewAndAQuadrilateralViewIsLocallyRupert x a b m i d f J c k R H s0 s1 G N u v F I t 0 Lt
    a1 delta km kf bs1 bs0 t0
    (add_pos_of_nonneg_of_pos (sub_nonneg.2 Z) (mul_pos t0 slope)) (by linarith) (by linarith) h3 le_rfl (by linarith) (by linarith) (by linarith) (by linarith)

/-- The inequalities of the limit statement hold (so those of the first one hold with `q = 0` and a small `t`) for the shape `J = 4/7`, `c = 7/9`, `k = 3/8`, `i = 1/9`, `d = 5/4`,
`f = 1`, `a = 30`, `b = 38`, `m = 29`. -/
example : ∃ R H s0 s1 G N u v F I : ℝ,
    (s1 * (7 / 9 * (1 - 1 / 9) + 5 / 4 * (1 - 4 / 7)) = (1 - 4 / 7) * 1 - (1 - 1 / 9) * (3 / 8) ∧ R * (1 - 4 / 7) = 7 / 9 * s1 + 3 / 8 ∧
      4 / 7 * H + 7 / 9 * s0 + 3 / 8 = 1 ∧ 1 / 9 * H - 5 / 4 * s0 + 1 = 1 ∧ G * (38 * 1 - 5 / 4 * 29) = 38 * (1 - 1 / 9) - 5 / 4 * (30 - 1) ∧
      u * 38 = 29 * G + 1 - 30 ∧ N * (1 / 9 * 38 - 5 / 4) = 38 * (1 - 1) + 5 / 4 * (29 - 30) ∧ v * 38 = N + 29 - 30 ∧
      F * (3 / 8) = 1 - 4 / 7 - 7 / 9 ∧ I * (4 / 7) = 1 - 7 / 9 - 3 / 8) ∧
    ((1 : ℝ) < 30 ∧ (38 : ℝ) * (4 / 7 + 3 / 8 - 1) ≤ 7 / 9 * (30 - 1 - 29) ∧ (3 / 8 : ℝ) ≤ 4 / 7 * 29 ∧ (3 / 8 : ℝ) ≤ 1 ∧ 38 * s1 ≤ R + 29 ∧ 38 * s0 ≤ H + 29 ∧
      1 - 38 + 29 * F < 0 ∧ I - 38 + 29 < 0) ∧
    (38 * (4 / 7 * 1 - 3 / 8 * (1 / 9)) ≤ 7 / 9 * (1 / 9 * 29 - 1) + 5 / 4 * (4 / 7 * 29 - 3 / 8) ∧ (7 / 9 : ℝ) ≤ 38 * (1 - 4 / 7) ∧
      (1 - 4 / 7) * N - 7 / 9 * v - 3 / 8 ≤ 0) := by
  have key : ∀ s0 H : ℝ, s0 = (1 / 9 * (1 - 3 / 8)) / (7 / 9 * (1 / 9) + 4 / 7 * (5 / 4)) → H = (1 - 3 / 8 - 7 / 9 * s0) / (4 / 7) →
      4 / 7 * H + 7 / 9 * s0 + 3 / 8 = 1 ∧ 1 / 9 * H - 5 / 4 * s0 + 1 = 1 ∧ 38 * s0 ≤ H + 29 := by
    intro s0 H h0 hH
    subst hH h0
    norm_num
  obtain ⟨e1, e2, b0⟩ := key _ _ rfl rfl
  refine ⟨_, _, _, _, _, _, _, _, _, _, ⟨(div_mul_cancel₀ _ (by norm_num)), (div_mul_cancel₀ _ (by norm_num)), e1, e2,
    (div_mul_cancel₀ _ (by norm_num)), (div_mul_cancel₀ _ (by norm_num)), (div_mul_cancel₀ _ (by norm_num)), (div_mul_cancel₀ _ (by norm_num)),
    (div_mul_cancel₀ _ (by norm_num)), (div_mul_cancel₀ _ (by norm_num))⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, b0, by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num⟩

end MinimalityExtra
