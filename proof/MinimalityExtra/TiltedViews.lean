module

public import MinimalityExtra
public import MinimalityExtra.BipyramidSweepRows
public import MinimalityExtra.OneLabelViews
public import MinimalityExtra.ReciprocalViews
public import MinimalityExtra.PairsOfQuadrilateralViews

/-!
# A bipyramid over a pentagon: views next to a quadrilateral view, tilted

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `rises_of`: two points of the diagonals of a quadrilateral outline, from nonnegative weights.
- `rises_apdq`, `rises_apcq`: which directions `T e - Y p - Z g` rise at a view `e - X p - Z g`.
- `meet`: the two diagonals of `0 5 2 6` cross in the view: both are in front.
- `at_bpeq`: the four height comparisons at a view in the closure of the cell of `1 5 4 6`.
- `at_e`: the face signs at the view `e` and next to it.
- `three_views`, `two_views`: the theorems for one solid.

Proofs of `BipyramidWithThreeTiltedViewsIsLocallyRupert`, `BipyramidWithTwoTiltedViewsIsLocallyRupert` and
`BipyramidWithCrossingDiagonalsIsLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace TiltedViews

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view inner_view small limit injective quad_front continuous_view view_pos view_neg ne_zero_of_pos rise)
open SweepThroughAFace (ValuesAnyG)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N X Y Z T px pz : ℝ}

/-- The four vertices `0`, `2`, `5`, `6`, seen from `3`. -/
private theorem points (W : Ring x U V a b m i d f J c k) :
    x 0 = x 3 + (J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3)) ∧
      x 2 = x 3 + a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) ∧ x 5 = x 3 + (x 5 - x 3) ∧ x 6 = x 3 + (x 6 - x 3) := by
  refine ⟨?_, ?_, by abel, by abel⟩
  · rw [← W.hA]; abel
  · have e : (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) = a • (x 2 - x 3) := by
      conv_lhs => arg 1; arg 1; rw [W.hm]
      abel
    rw [e, inv_smul_smul₀ W.pos.1.ne']; abel

/-- A quadrilateral outline, with nonnegative weights on its diagonals: positive ones for the crossing in the view `u`, and any ones for the direction `v` which rises. -/
private theorem rises_of {u v : ℝ³} {r : Fin 4 → Fin 7} (hr : Function.Injective r) (ho : HasOutline x u r)
    {α β γ δ M κ : ℝ} (α0 : 0 < α) (β0 : 0 < β) (γ0 : 0 < γ) (δ0 : 0 < δ) (s1 : α + β = M) (s2 : γ + δ = M) (κ0 : 0 ≤ κ)
    (cross : α • x (r 0) + β • x (r 2) - γ • x (r 1) - δ • x (r 3) = κ • u)
    {α' β' γ' δ' M' κ' : ℝ} (α0' : 0 ≤ α') (β0' : 0 ≤ β') (γ0' : 0 ≤ γ') (δ0' : 0 ≤ δ') (s1' : α' + β' = M') (s2' : γ' + δ' = M') (M0 : 0 < M') (κ0' : 0 < κ')
    (dir : α' • x (r 0) + β' • x (r 2) - γ' • x (r 1) - δ' • x (r 3) = κ' • v) : RisesInView x u v := by
  have M1 : 0 < M := by linarith
  have part : ∀ {p q N : ℝ}, p + q = N → 0 < N → p / N + q / N = 1 := fun h n => by rw [← add_div, h, div_self n.ne']
  have diff : ∀ (p q s t N : ℝ) (y0 y1 y2 y3 : ℝ³), (p / N) • y0 + (q / N) • y2 - ((s / N) • y1 + (t / N) • y3) = N⁻¹ • (p • y0 + q • y2 - s • y1 - t • y3) := by
    intro p q s t N y0 y1 y2 y3
    simp only [div_eq_inv_mul, mul_smul, smul_add, smul_sub]
    abel
  refine ⟨r, hr, ho, ⟨_, ⟨α / M, β / M, div_pos α0 M1, div_pos β0 M1, part s1 M1, rfl⟩, _, ⟨γ / M, δ / M, div_pos γ0 M1, div_pos δ0 M1, part s2 M1, rfl⟩,
      M⁻¹ * κ, mul_nonneg (inv_pos.2 M1).le κ0, ?_⟩,
    _, ⟨α' / M', β' / M', div_nonneg α0' M0.le, div_nonneg β0' M0.le, part s1' M0, rfl⟩, _, ⟨γ' / M', δ' / M', div_nonneg γ0' M0.le, div_nonneg δ0' M0.le, part s2' M0, rfl⟩,
      M'⁻¹ * κ', mul_pos (inv_pos.2 M0) κ0', ?_⟩
  · rw [diff, cross, smul_smul]
  · rw [diff, dir, smul_smul]

/-- **The outline `0 5 3 6`** at the view `e - px p - pz g`: the direction `T e - Y p - Z g` rises if its four weights are nonnegative. -/
private theorem rises_apdq (W : Ring x U V a b m i d f J c k) (J0 : 0 < J) (ch : 0 < c * (px + pz) + (J + k - 1)) (x0 : 0 < px) (z0 : 0 < pz)
    (S : ShowsAPDQ U V (view x (-px) 1 (-pz))) (T0 : 0 < T) (μ0 : 0 ≤ c * (Y + Z) + (J + k - 1) * T) (P0 : 0 ≤ J * T + c * Y) (Q0 : 0 ≤ k * T + c * Z) :
    RisesInView x (view x (-px) 1 (-pz)) (view x (-Y) T (-Z)) := by
  obtain ⟨-, -, -, k0, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  obtain ⟨p0, -, p2, p3, p4, p5, -, p7, p8, p9⟩ := S
  have ho : HasOutline x (view x (-px) 1 (-pz)) ![0, 5, 3, 6] := by
    refine outline_of W (ne_zero_of_pos p3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [p4, p3, p8, p9]
    · fin_cases j
      exacts [p0, p2, p7, p5]
  obtain ⟨e0, -, e5, e6⟩ := points W
  have key : ∀ T Y Z : ℝ, T • x 0 + (c * (Y + Z) + (J + k - 1) * T) • x 3 - (J * T + c * Y) • x 5 - (k * T + c * Z) • x 6 = c • view x (-Y) T (-Z) := by
    intro T Y Z
    unfold view
    rw [e0, e5, e6]
    simp only [add_sub_cancel_left]
    generalize x 5 - x 3 = p
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    match_scalars <;> ring
  refine rises_of (r := ![0, 5, 3, 6]) (by decide) ho (α := 1) (β := c * (px + pz) + (J + k - 1) * 1) (γ := J * 1 + c * px) (δ := k * 1 + c * pz)
    (M := 1 + (c * (px + pz) + (J + k - 1) * 1)) (κ := c) one_pos (by linarith) (by linarith [mul_pos c0 x0]) (by linarith [mul_pos c0 z0]) rfl (by ring) c0.le (key 1 px pz)
    (α' := T) (β' := c * (Y + Z) + (J + k - 1) * T) (γ' := J * T + c * Y) (δ' := k * T + c * Z) (M' := T + (c * (Y + Z) + (J + k - 1) * T)) (κ' := c)
    T0.le μ0 P0 Q0 rfl (by ring) (by linarith) c0 (key T Y Z)

/-- The outlines `0 5 2 6`, listed from `0` and from `5`, and the identity between the two diagonals. -/
private theorem apcq (W : Ring x U V a b m i d f J c k) (S : ShowsAPCQ U V (view x (-px) 1 (-pz))) :
    HasOutline x (view x (-px) 1 (-pz)) ![0, 5, 2, 6] ∧ HasOutline x (view x (-px) 1 (-pz)) ![5, 2, 6, 0] ∧
      ∀ T Y Z : ℝ, (T * (a - 1 - m) + b * (Y + Z)) • x 0 + (((J + k - 1) * T + c * (Y + Z)) * a) • x 2 -
          (J * (T * (a - 1 - m) + b * (Y + Z)) + ((J + k - 1) * T + c * (Y + Z)) + Y * (c * (a - 1 - m) - b * (J + k - 1))) • x 5 -
          (k * (T * (a - 1 - m) + b * (Y + Z)) + m * ((J + k - 1) * T + c * (Y + Z)) + Z * (c * (a - 1 - m) - b * (J + k - 1))) • x 6 =
        (c * (a - 1 - m) - b * (J + k - 1)) • view x (-Y) T (-Z) := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, -, p9⟩ := S
  refine ⟨?_, ?_, fun T Y Z => ?_⟩
  · refine outline_of W (ne_zero_of_pos p3) _ ![4, 2, 7, 9] ![0, 1, 6, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [p4, p2, p7, p9]
    · fin_cases j
      exacts [p0, p1, p6, p5]
  · refine outline_of W (ne_zero_of_pos p3) _ ![2, 7, 9, 4] ![1, 6, 5, 0] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [p2, p7, p9, p4]
    · fin_cases j
      exacts [p1, p6, p5, p0]
  · obtain ⟨e0, e2, e5, e6⟩ := points W
    have a0' := W.pos.1.ne'
    unfold view
    rw [e0, e2, e5, e6]
    simp only [add_sub_cancel_left]
    generalize x 5 - x 3 = p
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    match_scalars <;> field_simp <;> ring

/-- **The outline `0 5 2 6`** at the view `e - px p - pz g`, the diagonals not crossing in the view: the direction `T e - Y p - Z g` rises if its four weights are nonnegative. -/
private theorem rises_apcq (W : Ring x U V a b m i d f J c k) (S : ShowsAPCQ U V (view x (-px) 1 (-pz))) {lam mu P Q lam' mu' P' Q' : ℝ}
    (el : lam = 1 * (a - 1 - m) + b * (px + pz)) (em : mu = (J + k - 1) * 1 + c * (px + pz))
    (eP : P = J * lam + mu + px * (c * (a - 1 - m) - b * (J + k - 1))) (eQ : Q = k * lam + m * mu + pz * (c * (a - 1 - m) - b * (J + k - 1)))
    (el' : lam' = T * (a - 1 - m) + b * (Y + Z)) (em' : mu' = (J + k - 1) * T + c * (Y + Z))
    (eP' : P' = J * lam' + mu' + Y * (c * (a - 1 - m) - b * (J + k - 1))) (eQ' : Q' = k * lam' + m * mu' + Z * (c * (a - 1 - m) - b * (J + k - 1)))
    (lam0 : 0 < lam) (mu0 : 0 < mu) (P0 : 0 < P) (Q0 : 0 < Q) (l0 : 0 ≤ lam') (m0' : 0 ≤ mu') (P0' : 0 ≤ P') (Q0' : 0 ≤ Q') (M0 : 0 < lam' + mu' * a)
    (Δ0 : c * (a - 1 - m) - b * (J + k - 1) ≠ 0) : RisesInView x (view x (-px) 1 (-pz)) (view x (-Y) T (-Z)) := by
  have a0 := W.pos.1
  obtain ⟨ho, ho', key⟩ := apcq W S
  have k1 := key 1 px pz
  have k2 := key T Y Z
  rw [← el, ← em, ← eP, ← eQ] at k1
  rw [← el', ← em', ← eP', ← eQ'] at k2
  have s : P + Q = lam + mu * a := by rw [eP, eQ, el, em]; ring
  have s' : P' + Q' = lam' + mu' * a := by rw [eP', eQ', el', em']; ring
  rcases Δ0.lt_or_gt with h | h
  · have flip : ∀ (l n p q Δ : ℝ) (w : ℝ³), l • x 0 + n • x 2 - p • x 5 - q • x 6 = Δ • w → p • x 5 + q • x 6 - n • x 2 - l • x 0 = (-Δ) • w := by
      intro l n p q Δ w e
      rw [neg_smul, ← e]; abel
    exact rises_of (r := ![5, 2, 6, 0]) (by decide) ho' P0 Q0 (mul_pos mu0 a0) lam0 rfl (show mu * a + lam = P + Q by rw [s]; ring) (neg_pos.2 h).le
      (flip _ _ _ _ _ _ k1) P0' Q0' (mul_nonneg m0' a0.le) l0 rfl (show mu' * a + lam' = P' + Q' by rw [s']; ring) (s' ▸ M0) (neg_pos.2 h) (flip _ _ _ _ _ _ k2)
  · exact rises_of (r := ![0, 5, 2, 6]) (by decide) ho lam0 (mul_pos mu0 a0) P0 Q0 rfl s h.le k1 l0 (mul_nonneg m0' a0.le) P0' Q0' rfl s' M0 h k2

/-- **The two diagonals of `0 5 2 6` cross in the view.** Then both are in front, and `x 0 - x 5` and `x 5 - x 0` rise. -/
private theorem meet (W : Ring x U V a b m i d f J c k) (J0 : 0 < J) (Δ0 : c * (a - 1 - m) = b * (J + k - 1)) (ch : 0 < c * (px + pz) + (J + k - 1))
    (S : ShowsAPCQ U V (view x (-px) 1 (-pz))) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  obtain ⟨ho, ho', key⟩ := apcq W S
  have k1 := key 1 px pz
  have Δz : c * (a - 1 - m) - b * (J + k - 1) = 0 := sub_eq_zero.2 Δ0
  simp only [Δz, mul_zero, add_zero, zero_smul] at k1
  obtain ⟨mu, em⟩ : ∃ t, t = (J + k - 1) * 1 + c * (px + pz) := ⟨_, rfl⟩
  obtain ⟨lam, el⟩ : ∃ t, t = 1 * (a - 1 - m) + b * (px + pz) := ⟨_, rfl⟩
  rw [← el, ← em] at k1
  have mu0 : 0 < mu := by rw [em]; linarith
  have lam0 : 0 < lam := by
    have e : c * lam = b * mu := by rw [el, em]; linear_combination Δ0
    exact pos_of_mul_pos_right (e ▸ mul_pos b0 mu0) c0.le
  have P0 : 0 < J * lam + mu := add_pos (mul_pos J0 lam0) mu0
  have Q0 : 0 < k * lam + m * mu := add_pos (mul_pos k0 lam0) (mul_pos m0 mu0)
  have s : (J * lam + mu) + (k * lam + m * mu) = lam + mu * a := by
    rw [el, em]; linear_combination (-(px + pz)) * Δ0
  have k1' : (J * lam + mu) • x 5 + (k * lam + m * mu) • x 6 - (mu * a) • x 2 - lam • x 0 = (0 : ℝ) • view x (-px) 1 (-pz) := by
    rw [zero_smul, ← neg_eq_zero, ← k1]; abel
  have k1 : lam • x 0 + (mu * a) • x 2 - (J * lam + mu) • x 5 - (k * lam + m * mu) • x 6 = (0 : ℝ) • view x (-px) 1 (-pz) := by rw [zero_smul]; exact k1
  have r1 : RisesInView x (view x (-px) 1 (-pz)) (x 0 - x 5) :=
    rises_of (r := ![0, 5, 2, 6]) (by decide) ho lam0 (mul_pos mu0 a0) P0 Q0 rfl s le_rfl k1
      (α' := 1) (β' := 0) (γ' := 1) (δ' := 0) (M' := 1) (κ' := 1) zero_le_one le_rfl zero_le_one le_rfl (add_zero _) (add_zero _) one_pos one_pos (by
        change (1 : ℝ) • x 0 + (0 : ℝ) • x 2 - (1 : ℝ) • x 5 - (0 : ℝ) • x 6 = (1 : ℝ) • (x 0 - x 5)
        module)
  have r2 : RisesInView x (view x (-px) 1 (-pz)) (-(x 0 - x 5)) :=
    rises_of (r := ![5, 2, 6, 0]) (by decide) ho' P0 Q0 (mul_pos mu0 a0) lam0 rfl (show mu * a + lam = _ by rw [s]; ring) le_rfl k1'
      (α' := 1) (β' := 0) (γ' := 0) (δ' := 1) (M' := 1) (κ' := 1) zero_le_one le_rfl le_rfl zero_le_one (add_zero _) (zero_add _) one_pos one_pos (by
        change (1 : ℝ) • x 5 + (0 : ℝ) • x 6 - (0 : ℝ) • x 2 - (1 : ℝ) • x 0 = (1 : ℝ) • -(x 0 - x 5)
        module)
  have s05 : x 0 - x 5 ≠ 0 := sub_ne_zero.2 fun h => absurd (injective W h) (by decide)
  have a1 := r1.pos hL s05
  have a2 := r2.pos hL (neg_ne_zero.2 s05)
  rw [inner_neg_left] at a2
  linarith

/-- **The views in the closure of the cell of `1 5 4 6`.** If `T = t e + X p + Z g` shows the outline weakly, and some view `e + α p + β g` shows it strictly, then `T · (a p + b g - c e) ≥ 0` for
`a, b ≥ 0` and `c ≤ a + b`; and `T · (κ d e - q p - r g) ≥ 0` for `q ≤ κ i`, `r ≤ κ f`, `κ = (q + r) / (i + f - 1)`. -/
private theorem at_bpeq (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (fi : 1 < i + f) (fd : i + f < 1 + d)
    {α β t : ℝ} (α0 : 0 < α) (β0 : 0 < β) (S : ShowsBPEQ U V (view x α 1 β)) (t0 : 0 ≤ t) (X0 : 0 ≤ X) (Z0 : 0 ≤ Z) (Sw : ShowsBPEQWeakly U V (view x X t Z))
    (vs : ∃ s1 R H s0, ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) :
    (∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → r ≤ p + q → 0 ≤ ⟪view x X t Z, view x p (-r) q⟫) ∧
      ∀ q r κ : ℝ, κ * (i + f - 1) = q + r → q ≤ κ * i → r ≤ κ * f → 0 ≤ ⟪view x X t Z, view x (-q) (κ * d) (-r)⟫ := by
  have near : ∀ ε : ℝ, 0 < ε → 0 ≤ ⟪view x X t Z + ε • view x α 1 β, x 5 - x 1⟫ ∧ 0 ≤ ⟪view x X t Z + ε • view x α 1 β, x 6 - x 1⟫ ∧
      0 ≤ ⟪view x X t Z + ε • view x α 1 β, x 5 - x 4⟫ ∧ 0 ≤ ⟪view x X t Z + ε • view x α 1 β, x 6 - x 4⟫ := by
    intro ε ε0
    have n0 : 0 < t + ε := by linarith
    have e : view x X t Z + ε • view x α 1 β = (t + ε) • view x ((X + ε * α) / (t + ε)) 1 ((Z + ε * β) / (t + ε)) := by
      have n' := n0.ne'
      unfold view
      match_scalars <;> field_simp
      ring
    have val : ∀ n : ℝ³, ⟪n, view x ((X + ε * α) / (t + ε)) 1 ((Z + ε * β) / (t + ε))⟫ = (t + ε)⁻¹ * (⟪n, view x X t Z⟫ + ε * ⟪n, view x α 1 β⟫) := by
      intro n
      rw [← real_inner_smul_right, ← inner_add_right, e, real_inner_smul_right, inv_mul_cancel_left₀ n0.ne']
    have pos : ∀ n : ℝ³, 0 ≤ ⟪n, view x X t Z⟫ → 0 < ⟪n, view x α 1 β⟫ → 0 < ⟪n, view x ((X + ε * α) / (t + ε)) 1 ((Z + ε * β) / (t + ε))⟫ := fun n h1 h2 => by
      rw [val]; exact mul_pos (inv_pos.2 n0) (add_pos_of_nonneg_of_pos h1 (mul_pos ε0 h2))
    have neg : ∀ n : ℝ³, ⟪n, view x X t Z⟫ ≤ 0 → ⟪n, view x α 1 β⟫ < 0 → ⟪n, view x ((X + ε * α) / (t + ε)) 1 ((Z + ε * β) / (t + ε))⟫ < 0 := fun n h1 h2 => by
      rw [val]; exact mul_neg_of_pos_of_neg (inv_pos.2 n0) (add_neg_of_nonpos_of_neg h1 (mul_neg_of_pos_of_neg ε0 h2))
    obtain ⟨p0, p1, p3, p4, p5, p6, p8, p9⟩ := S
    obtain ⟨q0, q1, q4, q5, q6, q9⟩ := Sw
    obtain ⟨s1, R, H, s0, Vs⟩ := vs
    have h3 : ⟪U 3, view x X t Z⟫ ≤ 0 := by
      obtain ⟨u, u0, h⟩ := Vs.u3
      rw [h]; exact mul_nonpos_of_nonneg_of_nonpos u0.le (neg_nonpos.2 Z0)
    have h8 : ⟪V 3, view x X t Z⟫ ≤ 0 := by
      obtain ⟨u, u0, h⟩ := Vs.v3
      rw [h]; exact mul_nonpos_of_nonneg_of_nonpos u0.le (neg_nonpos.2 X0)
    have i1 : i < 1 := W.iJ.trans W.J1
    have h := RingEdgeViews.front56 W hL fi (by linarith : 0 < f) (by linarith : f < 1 - i + d) (α := (X + ε * α) / (t + ε)) (β := (Z + ε * β) / (t + ε))
      (div_nonneg (add_nonneg X0 (mul_pos ε0 α0).le) n0.le) (div_nonneg (add_nonneg Z0 (mul_pos ε0 β0).le) n0.le)
      (pos _ q0 p0) (neg _ q1 p1) (neg _ h3 p3) (pos _ q4 p4) (pos _ q5 p5) (neg _ q6 p6) (neg _ h8 p8) (pos _ q9 p9)
    obtain ⟨h1, h2, h3, h4⟩ := h
    have back : ∀ y : ℝ³, 0 ≤ ⟪view x ((X + ε * α) / (t + ε)) 1 ((Z + ε * β) / (t + ε)), y⟫ → 0 ≤ ⟪view x X t Z + ε • view x α 1 β, y⟫ := fun y hy => by
      rw [e, real_inner_smul_left]; exact mul_nonneg n0.le hy
    exact ⟨back _ h1, back _ h2, back _ h3, back _ h4⟩
  have at_T : ∀ y : ℝ³, (∀ ε : ℝ, 0 < ε → 0 ≤ ⟪view x X t Z + ε • view x α 1 β, y⟫) → 0 ≤ ⟪view x X t Z, y⟫ := by
    intro y h
    have c' : Continuous fun ε : ℝ => view x X t Z + ε • view x α 1 β := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using limit c' (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun ε h0 => h ε h0)
  have h51 := at_T _ fun ε h => (near ε h).1
  have h61 := at_T _ fun ε h => (near ε h).2.1
  have h54 := at_T _ fun ε h => (near ε h).2.2.1
  have h64 := at_T _ fun ε h => (near ε h).2.2.2
  obtain ⟨E, hE⟩ : ∃ y, y = ⟪view x X t Z, x 4 - x 3⟫ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ y, y = ⟪view x X t Z, x 5 - x 3⟫ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ y, y = ⟪view x X t Z, x 6 - x 3⟫ := ⟨_, rfl⟩
  have hB : ⟪view x X t Z, x 1 - x 3⟫ = i * P - d * E + f * Q := by
    rw [W.hB, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hE, hP, hQ]
  have sh : ∀ p q : Fin 7, ⟪view x X t Z, x p - x q⟫ = ⟪view x X t Z, x p - x 3⟫ - ⟪view x X t Z, x q - x 3⟫ := fun p q => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  rw [sh, hB, ← hP] at h51
  rw [sh, hB, ← hQ] at h61
  rw [sh, ← hP, ← hE] at h54
  rw [sh, ← hQ, ← hE] at h64
  have ev : ∀ p q r : ℝ, ⟪view x X t Z, view x p q r⟫ = p * P + q * E + r * Q := fun p q r => by
    rw [inner_view, hP, hE, hQ]
  have i1 : i < 1 := W.iJ.trans W.J1
  have i0 := W.pos.2.2.2.2.1
  have E0 : 0 ≤ E := by
    have h1 := mul_nonneg i0.le h51
    have h2 := mul_nonneg (sub_pos.2 i1).le h61
    have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ f + i - 1) h64
    have h4 : 0 ≤ (d + 1 - i - f) * E := by nlinarith only [h1, h2, h3]
    exact nonneg_of_mul_nonneg_right h4 (by linarith)
  refine ⟨fun p q r p0 q0 rpq => ?_, fun q r κ eκ qi rf => ?_⟩
  · rw [ev]
    have h1 := mul_nonneg p0 h54
    have h2 := mul_nonneg q0 h64
    have h3 := mul_nonneg (sub_nonneg.2 rpq) E0
    linarith
  · rw [ev]
    have h1 := mul_nonneg (sub_nonneg.2 qi) h51
    have h2 := mul_nonneg (sub_nonneg.2 rf) h61
    have e : -q * P + κ * d * E + -r * Q = (κ * i - q) * (P - (i * P - d * E + f * Q)) + (κ * f - r) * (Q - (i * P - d * E + f * Q)) := by
      linear_combination (i * P - d * E + f * Q) * eκ
    linarith

private theorem e_view : view x 0 1 0 = x 4 - x 3 := by simp [view]

/-- What holds in both theorems. -/
private theorem setup (W : Ring x U V a b m i d f J c k) (lab : (1 - i) * k ≤ (1 - J) * f) :
    ∃ G N s1 R H s0 : ℝ, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) ∧ N * (i * b - d) = b * (1 - f) + d * (m - a) ∧ 0 ≤ s1 ∧ 0 < s0 ∧ 1 < R ∧
      J * H + c * s0 + k = 1 ∧ ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N ∧ 0 < c + (J + k - 1) := by
  obtain ⟨-, -, -, k0, -, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have j0 : 0 < 1 - i := by linarith [W.iJ]
  have den : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
  obtain ⟨s1, es⟩ : ∃ s1, s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := ⟨_, div_mul_cancel₀ _ den.ne'⟩
  have s10 : 0 ≤ s1 := nonneg_of_mul_nonneg_left (es ▸ sub_nonneg.2 lab) den
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨N, hN⟩ : ∃ N, N * (i * b - d) = b * (1 - f) + d * (m - a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 di).ne'⟩
  obtain ⟨R, H, s0, R1, -, A2, -, Vs⟩ := RingEdgeViews.values W es hG hN
  -- the face `045` seen from the vertex `6`: `F < 1`
  have F1 : (1 - J - c) / k < 1 := by
    obtain ⟨t, t0, h⟩ := Vs.u4
    have h1 : 0 < ⟪U 4, x 5 - x 6⟫ := off' W.a4 5 6
    have e : x 5 - x 6 = view x 1 0 0 - view x 0 0 1 := by
      simp only [view, one_smul, zero_smul, add_zero, zero_add, sub_sub_sub_cancel_right]
    rw [e, inner_sub_right, h, h] at h1
    have h2 : t * ((1 - J - c) / k - 1) < 0 := by linear_combination h1
    have h3 := neg_of_mul_neg_right h2 t0.le
    linarith
  rw [div_lt_one k0] at F1
  exact ⟨G, N, s1, R, H, s0, hG, hN, s10, s10.trans_lt Vs.ss, R1, A2, Vs, by linarith⟩

/-- **The view `e`.** Next to it some view shows the outline `1 5 4 6`, and at `e` it does so weakly. -/
theorem at_e (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) (R1 : 1 < R) (s10 : 0 ≤ s1) (s00 : 0 < s0)
    (uG : (m * G + 1 - a) / b < 0) (vN : (N + m - a) / b < 0) :
    (∃ δ : ℝ, 0 < δ ∧ ShowsBPEQ U V (view x δ 1 δ)) ∧ ShowsBPEQWeakly U V (view x 0 1 0) := by
  have strict : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ShowsBPEQ U V (view x δ 1 δ) := by
    have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < R * δ + s1 * 1 + δ := by
      filter_upwards [self_mem_nhdsWithin] with δ (δ0 : 0 < δ)
      linarith [mul_pos (one_pos.trans R1) δ0]
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < -(δ + (m * G + 1 - a) / b * 1 + G * δ) := small (by fun_prop) (by linarith)
    have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ + 1 + (1 - J - c) / k * δ := small (by fun_prop) (by norm_num)
    have h5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < H * δ + s0 * 1 + δ := small (by fun_prop) (by linarith)
    have h6 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < -(N * δ + (N + m - a) / b * 1 + δ) := small (by fun_prop) (by linarith)
    have h9 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * δ + 1 + δ := small (by fun_prop) (by norm_num)
    filter_upwards [h0, h1, h4, h5, h6, h9, self_mem_nhdsWithin] with δ q0 q1 q4 q5 q6 q9 (δ0 : 0 < δ)
    exact ⟨δ0, view_pos Vs.u0 q0, view_neg Vs.u1 (by linarith), view_neg Vs.u3 (by linarith), view_pos Vs.u4 q4, view_pos Vs.v0 q5, view_neg Vs.v1 (by linarith),
      view_neg Vs.v3 (by linarith), view_pos Vs.v4 q9⟩
  refine ⟨strict.exists, ?_⟩
  have pos : ∀ {n : ℝ³} {q : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg) → 0 ≤ q 0 1 0 → 0 ≤ ⟪n, view x 0 1 0⟫ := by
    rintro n q ⟨u, u0, h⟩ hq
    rw [h]; exact mul_nonneg u0.le hq
  have neg : ∀ {n : ℝ³} {q : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg) → q 0 1 0 ≤ 0 → ⟪n, view x 0 1 0⟫ ≤ 0 := by
    rintro n q ⟨u, u0, h⟩ hq
    rw [h]; exact mul_nonpos_of_nonneg_of_nonpos u0.le hq
  exact ⟨pos Vs.u0 (by linarith), neg Vs.u1 (by linarith), pos Vs.u4 (by norm_num), pos Vs.v0 (by linarith), neg Vs.v1 (by linarith), pos Vs.v4 (by norm_num)⟩

/-- **Three views** for one solid. -/
private theorem three_views (W : Ring x U V a b m i d f J c k) (lab : (1 - i) * k ≤ (1 - J) * f) (fi : 1 < i + f) (fd : i + f < 1 + d)
    (hu : m * (1 - i) < (a - 1) * f) (hv : 1 - f < i * (a - m)) {t : ℝ}
    (S : ShowsAPDQ U V (view x (-px) 1 (-pz)) ∨ ShowsAPCQ U V (view x (-px) 1 (-pz)) ∧ 0 ≤ c * (a - 1 - m) - b * (J + k - 1))
    (xi : px * (i + f - 1) ≤ i * (px + pz)) (zf : pz * (i + f - 1) ≤ f * (px + pz))
    (t0 : 0 ≤ t) (X0 : 0 ≤ X) (Xx : X ≤ px) (Z0 : 0 ≤ Z) (Zz : Z ≤ pz) (sum : t + X + Z ≤ px + pz - 1)
    (test : 0 ≤ c * (X + Z) + (J + k - 1) * ((px + pz) * d / (i + f - 1) - 1 - t))
    (Sv : ShowsBPEQWeakly U V (view x X t Z)) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δd⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  obtain ⟨G, N, s1, R, H, s0, hG, hN, s10, s00, R1, A2, Vs, ch⟩ := setup W lab
  have M1 : 1 ≤ px + pz := by linarith
  obtain ⟨κ, eκ⟩ : ∃ κ, κ * (i + f - 1) = px + pz := ⟨_, div_mul_cancel₀ _ (by linarith : i + f - 1 ≠ 0)⟩
  have κ0 : 0 < κ := pos_of_mul_pos_left (eκ ▸ (by linarith : (0 : ℝ) < px + pz)) (by linarith)
  have ek : (px + pz) * d / (i + f - 1) = κ * d := by
    rw [div_eq_iff (by linarith : i + f - 1 ≠ 0), ← eκ]; ring
  rw [ek] at test
  have Mk : px + pz < κ * d := by
    rw [← eκ]; exact mul_lt_mul_of_pos_left (by linarith) κ0
  obtain ⟨T, hT⟩ : ∃ T, T = κ * d - 1 - t := ⟨_, rfl⟩
  rw [← hT] at test
  have T0 : 0 < T := by linarith
  have ch' : 0 < c * (px + pz) + (J + k - 1) := by
    have := mul_le_mul_of_nonneg_left M1 c0.le
    linarith
  -- the view `e`
  have uG : (m * G + 1 - a) / b < 0 := by
    have e : (b * f - d * m) * (m * G + 1 - a) = b * (m * (1 - i) - (a - 1) * f) := by linear_combination m * hG
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (sub_neg.2 hu)) L0.le
    exact div_neg_of_neg_of_pos h b0
  have vN : (N + m - a) / b < 0 := by
    have e : (i * b - d) * (N + m - a) = b * (1 - f - i * (a - m)) := by linear_combination hN
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (sub_neg.2 hv)) (sub_pos.2 di).le
    exact div_neg_of_neg_of_pos h b0
  obtain ⟨⟨δ, δ0, Sδ⟩, weak_e⟩ := at_e Vs R1 s10 s00 uG vN
  have vs : ∃ s1 R H s0, ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N := ⟨s1, R, H, s0, Vs⟩
  have Be := at_bpeq W hL fi fd δ0 δ0 Sδ zero_le_one le_rfl le_rfl weak_e vs
  have Bv := at_bpeq W hL fi fd δ0 δ0 Sδ t0 X0 Z0 Sv vs
  -- `w · (v' - v) > 0`
  have rise_w : RisesInView x (view x (-px) 1 (-pz)) (view x (-X) T (-Z)) := by
    have x0 : 0 < px ∧ 0 < pz := by
      have h3 : 0 < ⟪U 3, view x (-px) 1 (-pz)⟫ ∧ 0 < ⟪V 3, view x (-px) 1 (-pz)⟫ := by
        rcases S with S | ⟨S, -⟩
        · exact ⟨S.2.2.2.1, S.2.2.2.2.2.2.2.2.1⟩
        · exact ⟨S.2.2.2.1, S.2.2.2.2.2.2.2.2.1⟩
      obtain ⟨u, u0, h⟩ := Vs.u3
      obtain ⟨v, v0, h'⟩ := Vs.v3
      rw [h, h'] at h3
      have h1 := pos_of_mul_pos_right h3.1 u0.le
      have h2 := pos_of_mul_pos_right h3.2 v0.le
      exact ⟨by linarith, by linarith⟩
    obtain ⟨x0, z0⟩ := x0
    have μ0 : 0 ≤ c * (X + Z) + (J + k - 1) * T := test
    have P0 : 0 ≤ J * T + c * X := add_nonneg (mul_pos J0 T0).le (mul_nonneg c0.le X0)
    have Q0 : 0 ≤ k * T + c * Z := add_nonneg (mul_pos k0 T0).le (mul_nonneg c0.le Z0)
    rcases S with S | ⟨S, Δ0⟩
    · exact rises_apdq W J0 ch' x0 z0 S T0 μ0 P0 Q0
    · rcases Δ0.lt_or_eq with Δ0 | Δ0
      swap
      · exact absurd (meet W J0 (sub_eq_zero.1 Δ0.symm) ch' S) hL
      obtain ⟨mu, em⟩ : ∃ t, t = (J + k - 1) * 1 + c * (px + pz) := ⟨_, rfl⟩
      obtain ⟨lam, el⟩ : ∃ t, t = 1 * (a - 1 - m) + b * (px + pz) := ⟨_, rfl⟩
      obtain ⟨mu', em'⟩ : ∃ t, t = (J + k - 1) * T + c * (X + Z) := ⟨_, rfl⟩
      obtain ⟨lam', el'⟩ : ∃ t, t = T * (a - 1 - m) + b * (X + Z) := ⟨_, rfl⟩
      have mu0 : 0 < mu := by rw [em]; linarith
      have mu0' : 0 ≤ mu' := by rw [em']; linarith
      have lam0 : 0 < lam := by
        have e : c * lam = (c * (a - 1 - m) - b * (J + k - 1)) + b * mu := by rw [el, em]; ring
        exact pos_of_mul_pos_right (e ▸ add_pos Δ0 (mul_pos b0 mu0)) c0.le
      have lam0' : 0 < lam' := by
        have e : c * lam' = (c * (a - 1 - m) - b * (J + k - 1)) * T + b * mu' := by rw [el', em']; ring
        exact pos_of_mul_pos_right (e ▸ add_pos_of_pos_of_nonneg (mul_pos Δ0 T0) (mul_nonneg b0.le mu0')) c0.le
      exact rises_apcq W S el em rfl rfl el' em' rfl rfl lam0 mu0
        (add_pos (add_pos (mul_pos J0 lam0) mu0) (mul_pos x0 Δ0))
        (add_pos (add_pos (mul_pos k0 lam0) (mul_pos m0 mu0)) (mul_pos z0 Δ0))
        lam0'.le mu0'
        (add_nonneg (add_nonneg (mul_pos J0 lam0').le mu0') (mul_nonneg X0 Δ0.le))
        (add_nonneg (add_nonneg (mul_pos k0 lam0').le (mul_nonneg m0.le mu0')) (mul_nonneg Z0 Δ0.le))
        (add_pos_of_pos_of_nonneg lam0' (mul_nonneg mu0' a0.le)) Δ0.ne'
  have dir0 : view x (-X) T (-Z) ≠ 0 := fun h => by
    obtain ⟨u, u0, h1⟩ := Vs.u3
    obtain ⟨v, v0, h2⟩ := Vs.v3
    have hZ : Z = 0 := by
      have := h1 (-X) T (-Z)
      rw [h, inner_zero_right, neg_neg] at this
      exact (mul_eq_zero.1 this.symm).resolve_left u0.ne'
    have hX : X = 0 := by
      have := h2 (-X) T (-Z)
      rw [h, inner_zero_right, neg_neg] at this
      exact (mul_eq_zero.1 this.symm).resolve_left v0.ne'
    rw [hZ, hX, neg_zero] at h
    have e : view x 0 T 0 = T • (x 4 - x 3) := by simp [view]
    rw [e] at h
    rcases smul_eq_zero.1 h with h | h
    · exact T0.ne' h
    · exact Δd (by rw [h]; simp [det3])
  have row1 := rise_w.pos hL dir0
  -- `v' · (-w - v) ≥ 0` and `v · (v' + w) ≥ 0`
  have row2 := Be.1 (px - X) (pz - Z) (1 + t) (sub_nonneg.2 Xx) (sub_nonneg.2 Zz) (by linarith)
  have row3 := Bv.2 px pz κ eκ (le_of_mul_le_mul_right (by linear_combination xi - i * eκ) (by linarith : (0 : ℝ) < i + f - 1))
    (le_of_mul_le_mul_right (by linear_combination zf - f * eκ) (by linarith : (0 : ℝ) < i + f - 1))
  have w_eq : view x (-X) T (-Z) = (κ * d - 1) • view x 0 1 0 - view x X t Z := by
    rw [hT]; unfold view; module
  have r2_eq : view x (px - X) (-(1 + t)) (pz - Z) = -view x (-px) 1 (-pz) - view x X t Z := by
    unfold view; module
  have r3_eq : view x (-px) (κ * d) (-pz) = (κ * d - 1) • view x 0 1 0 + view x (-px) 1 (-pz) := by
    unfold view; module
  rw [w_eq] at row1
  rw [r2_eq] at row2
  rw [r3_eq] at row3
  simp only [inner_add_right, inner_sub_right, inner_sub_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right] at row1 row2 row3
  have κd : 0 ≤ κ * d - 1 := by linarith
  have row2' := mul_nonneg κd row2
  rw [real_inner_comm (view x 0 1 0) (view x X t Z)] at row3
  linarith only [row1, row2', row3]

/-- **Two views** for one solid. -/
theorem two_views (W : Ring x U V a b m i d f J c k) (lab : (1 - i) * k ≤ (1 - J) * f) (fi : 1 < i + f) (fd : i + f < 1 + d)
    (S : ShowsAPDQ U V (view x (-px) 1 (-pz)) ∨ ShowsAPCQ U V (view x (-px) 1 (-pz)) ∧ b * (X + Z) ≤ a - 1 - m)
    (xz : 1 ≤ px + pz) (X0 : 0 ≤ X) (Z0 : 0 ≤ Z) {α β : ℝ} (Sy : ShowsBPEQ U V (view x α 1 β)) (Sv : ShowsBPEQWeakly U V (view x X 1 Z))
    (hh : c * (X + Z) ≤ J + k - 1) (cX : c * X ≤ J) (cZ : c * Z ≤ k) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δd⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have J1 := W.J1
  obtain ⟨G, N, s1, R, H, s0, hG, hN, s10, s00, R1, A2, Vs, ch⟩ := setup W lab
  have h0 : 0 ≤ J + k - 1 := le_trans (mul_nonneg c0.le (add_nonneg X0 Z0)) hh
  have ch' : 0 < c * (px + pz) + (J + k - 1) := by
    have := mul_le_mul_of_nonneg_left xz c0.le
    linarith
  have αβ : 0 < α ∧ 0 < β := by
    have h3 := Sy.2.2.1
    have h8 := Sy.2.2.2.2.2.2.1
    obtain ⟨u, u0, h⟩ := Vs.u3
    obtain ⟨v, v0, h'⟩ := Vs.v3
    rw [h] at h3
    rw [h'] at h8
    have h1 := neg_of_mul_neg_right h3 u0.le
    have h2 := neg_of_mul_neg_right h8 v0.le
    exact ⟨by linarith, by linarith⟩
  have Bv := at_bpeq W hL fi fd αβ.1 αβ.2 Sy zero_le_one X0 Z0 Sv ⟨s1, R, H, s0, Vs⟩
  have x0 : 0 < px ∧ 0 < pz := by
    have h3 : 0 < ⟪U 3, view x (-px) 1 (-pz)⟫ ∧ 0 < ⟪V 3, view x (-px) 1 (-pz)⟫ := by
      rcases S with S | ⟨S, -⟩
      · exact ⟨S.2.2.2.1, S.2.2.2.2.2.2.2.2.1⟩
      · exact ⟨S.2.2.2.1, S.2.2.2.2.2.2.2.2.1⟩
    obtain ⟨u, u0, h⟩ := Vs.u3
    obtain ⟨v, v0, h'⟩ := Vs.v3
    rw [h, h'] at h3
    have h1 := pos_of_mul_pos_right h3.1 u0.le
    have h2 := pos_of_mul_pos_right h3.2 v0.le
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x0, z0⟩ := x0
  -- `w · T > 0`
  have rise_w : RisesInView x (view x (-px) 1 (-pz)) (view x (- -X) 1 (- -Z)) := by
    have μ0 : 0 ≤ c * (-X + -Z) + (J + k - 1) * 1 := by linarith
    have P0 : 0 ≤ J * 1 + c * -X := by linarith
    have Q0 : 0 ≤ k * 1 + c * -Z := by linarith
    rcases S with S | ⟨S, bτ⟩
    · exact rises_apdq W J0 ch' x0 z0 S one_pos μ0 P0 Q0
    by_cases Δ0 : c * (a - 1 - m) - b * (J + k - 1) = 0
    · exact absurd (meet W J0 (sub_eq_zero.1 Δ0) ch' S) hL
    obtain ⟨τ, hτ⟩ : ∃ t, t = a - 1 - m := ⟨_, rfl⟩
    obtain ⟨h, eh⟩ : ∃ t, t = J + k - 1 := ⟨_, rfl⟩
    obtain ⟨mu, em⟩ : ∃ t, t = (J + k - 1) * 1 + c * (px + pz) := ⟨_, rfl⟩
    obtain ⟨lam, el⟩ : ∃ t, t = 1 * (a - 1 - m) + b * (px + pz) := ⟨_, rfl⟩
    obtain ⟨mu', em'⟩ : ∃ t, t = (J + k - 1) * 1 + c * (-X + -Z) := ⟨_, rfl⟩
    obtain ⟨lam', el'⟩ : ∃ t, t = 1 * (a - 1 - m) + b * (-X + -Z) := ⟨_, rfl⟩
    have τ0 : 0 ≤ τ := by
      rw [hτ]; exact le_trans (mul_nonneg b0.le (add_nonneg X0 Z0)) bτ
    have mu0 : 0 < mu := by rw [em]; linarith
    have lam0 : 0 < lam := by
      rw [el, ← hτ]
      linarith [mul_pos b0 (by linarith : 0 < px + pz)]
    have mu0' : 0 ≤ mu' := by rw [em']; linarith
    have lam0' : 0 ≤ lam' := by rw [el']; linarith
    -- the point `0` as seen at `w`: `J (x + z) - x h > 0`
    have zH : s0 - H * px - pz < 0 := by
      have h5 : ⟪V 0, view x (-px) 1 (-pz)⟫ < 0 := S.2.2.2.2.2.1
      obtain ⟨v, v0, h⟩ := Vs.v0
      rw [h] at h5
      have := neg_of_mul_neg_right h5 v0.le
      linarith
    have key : 0 < J * (px + pz) - px * (J + k - 1) := by
      have e : J * (px + pz) - px * (J + k - 1) = J * (pz - (s0 - H * px)) + J * s0 + c * s0 * px := by
        linear_combination (-px) * A2
      rw [e]
      exact add_pos_of_pos_of_nonneg (add_pos (mul_pos J0 (by linarith)) (mul_pos J0 s00)) (mul_nonneg (mul_pos c0 s00).le x0.le)
    have P1 : 0 < J * lam + mu + px * (c * (a - 1 - m) - b * (J + k - 1)) := by
      have e : J * lam + mu + px * (c * (a - 1 - m) - b * (J + k - 1)) =
          J * τ + (J + k - 1) + c * (px + pz) + px * c * τ + b * (J * (px + pz) - px * (J + k - 1)) := by
        rw [el, em, hτ]; ring
      rw [e]
      have h1 := mul_nonneg J0.le τ0
      have h2 := mul_nonneg (mul_pos x0 c0).le τ0
      have h3 := mul_pos b0 key
      linarith
    have Q1 : 0 < k * lam + m * mu + pz * (c * (a - 1 - m) - b * (J + k - 1)) := by
      have e : k * lam + m * mu + pz * (c * (a - 1 - m) - b * (J + k - 1)) = k * τ + m * mu + pz * c * τ + b * (k * px + pz * (1 - J)) := by
        rw [el, hτ]; ring
      rw [e]
      have h1 := mul_nonneg k0.le τ0
      have h2 := mul_nonneg (mul_pos z0 c0).le τ0
      have h3 := mul_pos b0 (add_pos (mul_pos k0 x0) (mul_pos z0 (sub_pos.2 J1)))
      linarith [mul_pos m0 mu0]
    have bS : 0 ≤ τ - b * (X + Z) := by rw [hτ]; linarith
    have cS : 0 ≤ h - c * (X + Z) := by rw [eh]; linarith
    have P2 : 0 ≤ J * lam' + mu' + -X * (c * (a - 1 - m) - b * (J + k - 1)) := by
      have e : J * lam' + mu' + -X * (c * (a - 1 - m) - b * (J + k - 1)) = (τ - b * (X + Z)) * (J - c * X) + (1 + b * X) * (h - c * (X + Z)) := by
        rw [el', em', hτ, eh]; ring
      rw [e]
      exact add_nonneg (mul_nonneg bS (sub_nonneg.2 cX)) (mul_nonneg (add_nonneg zero_le_one (mul_nonneg b0.le X0)) cS)
    have Q2 : 0 ≤ k * lam' + m * mu' + -Z * (c * (a - 1 - m) - b * (J + k - 1)) := by
      have e : k * lam' + m * mu' + -Z * (c * (a - 1 - m) - b * (J + k - 1)) = (τ - b * (X + Z)) * (k - c * Z) + (m + b * Z) * (h - c * (X + Z)) := by
        rw [el', em', hτ, eh]; ring
      rw [e]
      exact add_nonneg (mul_nonneg bS (sub_nonneg.2 cZ)) (mul_nonneg (add_nonneg m0.le (mul_nonneg b0.le Z0)) cS)
    have M0 : 0 < lam' + mu' * a := by
      refine lt_of_le_of_ne (add_nonneg lam0' (mul_nonneg mu0' a0.le)) fun e => Δ0 ?_
      have h1 := mul_nonneg mu0' a0.le
      have l0 : lam' = 0 := by linarith
      have m00 : mu' = 0 := (mul_eq_zero.1 (by linarith : mu' * a = 0)).resolve_right a0.ne'
      rw [el'] at l0
      rw [em'] at m00
      linear_combination c * l0 - b * m00
    exact rises_apcq W S el em rfl rfl el' em' rfl rfl lam0 mu0 P1 Q1 lam0' mu0' P2 Q2 M0 Δ0
  rw [neg_neg, neg_neg] at rise_w
  have T0 : view x X 1 Z ≠ 0 := fun h => by
    obtain ⟨u, u0, h1⟩ := Vs.u3
    obtain ⟨v, v0, h2⟩ := Vs.v3
    have hZ : Z = 0 := by
      have := h1 X 1 Z
      rw [h, inner_zero_right] at this
      exact neg_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left u0.ne')
    have hX : X = 0 := by
      have := h2 X 1 Z
      rw [h, inner_zero_right] at this
      exact neg_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left v0.ne')
    rw [hZ, hX, e_view] at h
    exact Δd (by rw [h]; simp [det3])
  have row1 := rise_w.pos hL T0
  have row2 := Bv.1 px pz 1 x0.le z0.le xz
  have e : view x px (-1) pz = -view x (-px) 1 (-pz) := by unfold view; module
  rw [e, inner_neg_right] at row2
  linarith

/-- The outlines of the image of a solid under a linear bijection are the same, with the adjoint inverse normals. -/
private theorem signs_map (A : ℝ³ ≃ₗ[ℝ] ℝ³) {w : ℝ³} :
    let U' := fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U j)
    let V' := fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V j)
    (ShowsAPDQ U V w → ShowsAPDQ U' V' (A w)) ∧ (ShowsAPCQ U V w → ShowsAPCQ U' V' (A w)) ∧ (ShowsBPEQ U V w → ShowsBPEQ U' V' (A w)) ∧
      (ShowsBPEQWeakly U V w → ShowsBPEQWeakly U' V' (A w)) := by
  intro U' V'
  have e : ∀ n : ℝ³, ⟪LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) n, A w⟫ = ⟪n, w⟫ := fun n => by
    rw [LinearMap.adjoint_inner_left, LinearEquiv.coe_toLinearMap, A.symm_apply_apply]
  simp only [ShowsAPDQ, ShowsAPCQ, ShowsBPEQ, ShowsBPEQWeakly, U', V', e, imp_self, and_self]

end TiltedViews

open TiltedViews StoppedWall in
theorem bipyramidWithThreeTiltedViewsIsLocallyRupert : BipyramidWithThreeTiltedViewsIsLocallyRupert := by
  intro x U V a b m i d f J c k px pz t X Z U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 lab fi fd hu hv S xi zf t0 X0 Xx Z0 Zz sum test Sv A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  have ew : (A (x 4) - A (x 3)) - px • (A (x 5) - A (x 3)) - pz • (A (x 6) - A (x 3)) = A ((x 4 - x 3) - px • (x 5 - x 3) - pz • (x 6 - x 3)) := by
    simp only [map_sub, map_smul]
  have ev : t • (A (x 4) - A (x 3)) + X • (A (x 5) - A (x 3)) + Z • (A (x 6) - A (x 3)) = A (t • (x 4 - x 3) + X • (x 5 - x 3) + Z • (x 6 - x 3)) := by
    simp only [map_add, map_sub, map_smul]
  have w' : ∀ y : Fin 7 → ℝ³, (y 4 - y 3) - px • (y 5 - y 3) - pz • (y 6 - y 3) = SweepThroughAFace.view y (-px) 1 (-pz) := fun y => by
    unfold SweepThroughAFace.view; module
  have v' : ∀ y : Fin 7 → ℝ³, t • (y 4 - y 3) + X • (y 5 - y 3) + Z • (y 6 - y 3) = SweepThroughAFace.view y X t Z := fun y => by
    unfold SweepThroughAFace.view; module
  have S' := S.imp (signs_map (U := U) (V := V) A).1 (And.imp_left (signs_map (U := U) (V := V) A).2.1)
  have Sv' := (signs_map (U := U) (V := V) A).2.2.2 Sv
  rw [← ew, w' fun i => A (x i)] at S'
  rw [← ev, v' fun i => A (x i)] at Sv'
  exact three_views (W.map A) lab fi fd hu hv S' xi zf t0 X0 Xx Z0 Zz sum test Sv'

open TiltedViews StoppedWall in
theorem bipyramidWithTwoTiltedViewsIsLocallyRupert : BipyramidWithTwoTiltedViewsIsLocallyRupert := by
  intro x U V a b m i d f J c k px pz X Z α β U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 lab fi fd S xz X0 Z0 Sy Sv hh cX cZ A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  have ew : (A (x 4) - A (x 3)) - px • (A (x 5) - A (x 3)) - pz • (A (x 6) - A (x 3)) = A ((x 4 - x 3) - px • (x 5 - x 3) - pz • (x 6 - x 3)) := by
    simp only [map_sub, map_smul]
  have ev : ∀ p q : ℝ, (A (x 4) - A (x 3)) + p • (A (x 5) - A (x 3)) + q • (A (x 6) - A (x 3)) = A ((x 4 - x 3) + p • (x 5 - x 3) + q • (x 6 - x 3)) := fun p q => by
    simp only [map_add, map_sub, map_smul]
  have w' : ∀ y : Fin 7 → ℝ³, (y 4 - y 3) - px • (y 5 - y 3) - pz • (y 6 - y 3) = SweepThroughAFace.view y (-px) 1 (-pz) := fun y => by
    unfold SweepThroughAFace.view; module
  have v' : ∀ (y : Fin 7 → ℝ³) (p q : ℝ), (y 4 - y 3) + p • (y 5 - y 3) + q • (y 6 - y 3) = SweepThroughAFace.view y p 1 q := fun y p q => by
    unfold SweepThroughAFace.view; module
  have S' := S.imp (signs_map (U := U) (V := V) A).1 (And.imp_left (signs_map (U := U) (V := V) A).2.1)
  have Sy' := (signs_map (U := U) (V := V) A).2.2.1 Sy
  have Sv' := (signs_map (U := U) (V := V) A).2.2.2 Sv
  rw [← ew, w' fun i => A (x i)] at S'
  rw [← ev, v' fun i => A (x i)] at Sy' Sv'
  exact two_views (W.map A) lab fi fd S' xz X0 Z0 Sy' Sv' hh cX cZ

open TiltedViews StoppedWall in
theorem bipyramidWithCrossingDiagonalsIsLocallyRupert : BipyramidWithCrossingDiagonalsIsLocallyRupert := by
  intro x U V a b m i d f J c k px pz U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 Δ0 ch S A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  have ew : (A (x 4) - A (x 3)) - px • (A (x 5) - A (x 3)) - pz • (A (x 6) - A (x 3)) = A ((x 4 - x 3) - px • (x 5 - x 3) - pz • (x 6 - x 3)) := by
    simp only [map_sub, map_smul]
  have w' : ∀ y : Fin 7 → ℝ³, (y 4 - y 3) - px • (y 5 - y 3) - pz • (y 6 - y 3) = SweepThroughAFace.view y (-px) 1 (-pz) := fun y => by
    unfold SweepThroughAFace.view; module
  have S' := (signs_map (U := U) (V := V) A).2.1 S
  rw [← ew, w' fun i => A (x i)] at S'
  have W' := W.map A
  have J0 : 0 < J := W.pos.2.2.2.2.1.trans iJ
  exact meet W' J0 Δ0 ch S'

namespace TiltedViews
/-! ### Rational shapes which satisfy all hypotheses of the three theorems -/

private noncomputable def xa : Fin 7 → ℝ³ := ![!₂[(7/10), (13/10), (1/5)], !₂[(2/5), (-1/2), (19/20)], !₂[(5/17), (-21/34), (27/34)], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
private noncomputable def Ua : Fin 5 → ℝ³ := ![!₂[(89/62), (11/62), 1], !₂[1, (-44/43), (4/43)], !₂[0, (-9/7), -1], !₂[0, 0, -1], !₂[1, 1, -5]]
private noncomputable def Va : Fin 5 → ℝ³ := ![!₂[(31/58), (19/58), 1], !₂[(-49/68), (-23/34), 1], !₂[-1, (-10/21), 0], !₂[-1, 0, 0], !₂[(-5/7), 1, 1]]

private noncomputable def xb : Fin 7 → ℝ³ := ![!₂[(7/20), (13/20), (9/10)], !₂[(3/10), (-9/20), (21/20)], !₂[(5/7), (-29/14), (1/14)], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
private noncomputable def Ub : Fin 5 → ℝ³ := ![!₂[(435/299), (21/299), 1], !₂[1, (-7/60), (37/60)], !₂[0, (-1/29), -1], !₂[0, 0, -1], !₂[1, 1, 0]]
private noncomputable def Vb : Fin 5 → ℝ³ := ![!₂[(5/141), (19/141), 1], !₂[(-73/42), (-22/21), 1], !₂[-1, (-10/29), 0], !₂[-1, 0, 0], !₂[(-11/7), 1, 1]]

private noncomputable def xc : Fin 7 → ℝ³ := ![!₂[(7/20), (13/20), (9/10)], !₂[(3/10), (-9/20), (21/20)], !₂[(65/144), (-377/288), (13/288)], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
private noncomputable def Uc : Fin 5 → ℝ³ := ![!₂[(435/299), (21/299), 1], !₂[1, (-392/975), (482/975)], !₂[0, (-1/29), -1], !₂[0, 0, -1], !₂[1, 1, 0]]
private noncomputable def Vc : Fin 5 → ℝ³ := ![!₂[(5/141), (19/141), 1], !₂[(-713/273), (-445/273), 1], !₂[-1, (-10/29), 0], !₂[-1, 0, 0], !₂[(-11/7), 1, 1]]

local macro "face " a:ident b:ident c:ident : tactic =>
  `(tactic| (intro i hi j; fin_cases hi <;> fin_cases j <;> simp [$a:ident, $b:ident, $c:ident, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

private theorem na0 : IsOuterNormal xa {0, 1, 5} (Ua 0) := by face xa Ua Va
private theorem na1 : IsOuterNormal xa {1, 2, 5} (Ua 1) := by face xa Ua Va
private theorem na2 : IsOuterNormal xa {2, 3, 5} (Ua 2) := by face xa Ua Va
private theorem na3 : IsOuterNormal xa {3, 4, 5} (Ua 3) := by face xa Ua Va
private theorem na4 : IsOuterNormal xa {0, 4, 5} (Ua 4) := by face xa Ua Va
private theorem na5 : IsOuterNormal xa {0, 1, 6} (Va 0) := by face xa Ua Va
private theorem na6 : IsOuterNormal xa {1, 2, 6} (Va 1) := by face xa Ua Va
private theorem na7 : IsOuterNormal xa {2, 3, 6} (Va 2) := by face xa Ua Va
private theorem na8 : IsOuterNormal xa {3, 4, 6} (Va 3) := by face xa Ua Va
private theorem na9 : IsOuterNormal xa {0, 4, 6} (Va 4) := by face xa Ua Va

private theorem nb0 : IsOuterNormal xb {0, 1, 5} (Ub 0) := by face xb Ub Vb
private theorem nb1 : IsOuterNormal xb {1, 2, 5} (Ub 1) := by face xb Ub Vb
private theorem nb2 : IsOuterNormal xb {2, 3, 5} (Ub 2) := by face xb Ub Vb
private theorem nb3 : IsOuterNormal xb {3, 4, 5} (Ub 3) := by face xb Ub Vb
private theorem nb4 : IsOuterNormal xb {0, 4, 5} (Ub 4) := by face xb Ub Vb
private theorem nb5 : IsOuterNormal xb {0, 1, 6} (Vb 0) := by face xb Ub Vb
private theorem nb6 : IsOuterNormal xb {1, 2, 6} (Vb 1) := by face xb Ub Vb
private theorem nb7 : IsOuterNormal xb {2, 3, 6} (Vb 2) := by face xb Ub Vb
private theorem nb8 : IsOuterNormal xb {3, 4, 6} (Vb 3) := by face xb Ub Vb
private theorem nb9 : IsOuterNormal xb {0, 4, 6} (Vb 4) := by face xb Ub Vb

private theorem nc0 : IsOuterNormal xc {0, 1, 5} (Uc 0) := by face xc Uc Vc
private theorem nc1 : IsOuterNormal xc {1, 2, 5} (Uc 1) := by face xc Uc Vc
private theorem nc2 : IsOuterNormal xc {2, 3, 5} (Uc 2) := by face xc Uc Vc
private theorem nc3 : IsOuterNormal xc {3, 4, 5} (Uc 3) := by face xc Uc Vc
private theorem nc4 : IsOuterNormal xc {0, 4, 5} (Uc 4) := by face xc Uc Vc
private theorem nc5 : IsOuterNormal xc {0, 1, 6} (Vc 0) := by face xc Uc Vc
private theorem nc6 : IsOuterNormal xc {1, 2, 6} (Vc 1) := by face xc Uc Vc
private theorem nc7 : IsOuterNormal xc {2, 3, 6} (Vc 2) := by face xc Uc Vc
private theorem nc8 : IsOuterNormal xc {3, 4, 6} (Vc 3) := by face xc Uc Vc
private theorem nc9 : IsOuterNormal xc {0, 4, 6} (Vc 4) := by face xc Uc Vc

example : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (xa j)) := by
  refine bipyramidWithThreeTiltedViewsIsLocallyRupert xa Ua Va (17/5) (21/10) (27/10) (2/5) (1/2) (19/20) (7/10) (13/10) (1/5) 0.45 1.25 0.5 0.05 0.1
    na0 na1 na2 na3 na4 na5 na6 na7 na8 na9
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext l; fin_cases l <;> norm_num [xa]
  · ext l; fin_cases l <;> norm_num [xa]
  · ext l; fin_cases l <;> norm_num [xa]
  all_goals norm_num [ShowsAPDQ, ShowsAPCQ, ShowsBPEQ, ShowsBPEQWeakly, xa, Ua, Va, PiLp.inner_apply, Fin.sum_univ_three]

example : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (xb j)) := by
  refine bipyramidWithTwoTiltedViewsIsLocallyRupert xb Ub Vb (7/5) (29/10) (1/10) (3/10) (9/20) (21/20) (7/20) (13/20) (9/10) 0.7 1.4 0 0.1 0.05 0.05
    nb0 nb1 nb2 nb3 nb4 nb5 nb6 nb7 nb8 nb9
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext l; fin_cases l <;> norm_num [xb]
  · ext l; fin_cases l <;> norm_num [xb]
  · ext l; fin_cases l <;> norm_num [xb]
  all_goals norm_num [ShowsAPDQ, ShowsAPCQ, ShowsBPEQ, ShowsBPEQWeakly, xb, Ub, Vb, PiLp.inner_apply, Fin.sum_univ_three]

example : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (xc j)) := by
  refine bipyramidWithCrossingDiagonalsIsLocallyRupert xc Uc Vc (144/65) (29/10) (1/10) (3/10) (9/20) (21/20) (7/20) (13/20) (9/10) 0.7 1.4
    nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext l; fin_cases l <;> norm_num [xc]
  · ext l; fin_cases l <;> norm_num [xc]
  · ext l; fin_cases l <;> norm_num [xc]
  all_goals norm_num [ShowsAPDQ, ShowsAPCQ, ShowsBPEQ, ShowsBPEQWeakly, xc, Uc, Vc, PiLp.inner_apply, Fin.sum_univ_three]

end TiltedViews

end MinimalityExtra
