module

public import MinimalityExtra.ShearInThePentagon
public import MinimalityExtra.TipQuadrilateralRows

/-!
# A sweep of views from `x (3 + j) - x k`, for the type of the Septopert

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`. The indices `i`, `j`, `k` are different,
`V = x (3 + j) - x k` and `W = p i - p k`. The views are next to `V + z • W`, where `0 ≤ z` and `z` is at most the value at which the side from `x (3 + j)` to `x (3 + i)` of the shadow becomes parallel
to the side from `x 6` to `x i`.

- `face_cr`, `front_at`: the signs on the screen.
- `at_view`: velocities which point into the pentagon at its corners, at a view next to `V + z • W`, give a contradiction.
- `end_velocities`: such velocities at the end of the sweep.
- `sweep_solid`: the solid is locally Rupert, under three conditions on the shape `q` and a few products of the metric.
- `side_row`: a height comparison along `p i - p k`.
- `oneWrong`: if one product of a normal with an edge at the tip is negative, and `x (3 + j)` is higher than `x j` in the direction `V`, the solid is locally Rupert if `x (3 + i)` is not higher than
  `x j`, or if the two quotients of the rows are ordered.
- an example.

Why: the outline is the pentagon `x 6`, `x i`, `x (3 + j)`, `x (3 + i)`, `x j`. If `x (3 + j)` becomes lower than `x i` on the way, the velocities of `ShearInThePentagon.corner_velocities` move all
corners inward. Otherwise another velocity field does, next to the end of the sweep.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra.SweepInThePentagon

open Minimality TipPiercing Below AcuteBase OneWrongSign ShearInThePentagon

/-- **The turn of three points of a face on the screen.** The points are `A`, `B`, `C` in the basis of the edges at the tip,
the normal `n` has the product `1` with them, and the view is along
`ρ P + δ Q - γ R`. Why: expand the determinant. -/
theorem face_cr {A1 A2 A3 B1 B2 B3 C1 C2 C3 n1 n2 n3 ρ δ γ w : ℝ} (eA : A1 * n1 + A2 * n2 + A3 * n3 = 1) (eB : B1 * n1 + B2 * n2 + B3 * n3 = 1)
    (eC : C1 * n1 + C2 * n2 + C3 * n3 = 1) (gw : γ * w = 1) :
    cr ((B1 + B3 * (ρ * w), B2 + B3 * (δ * w)) - (A1 + A3 * (ρ * w), A2 + A3 * (δ * w)))
        ((C1 + C3 * (ρ * w), C2 + C3 * (δ * w)) - (A1 + A3 * (ρ * w), A2 + A3 * (δ * w))) =
      w * (-(n1 * ρ + n2 * δ - n3 * γ)) * (A1 * (B2 * C3 - B3 * C2) - A2 * (B1 * C3 - B3 * C1) + A3 * (B1 * C2 - B2 * C1)) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ → ℝ → ℝ × ℝ, S = fun a b c => (a + c * (ρ * w), b + c * (δ * w)) := ⟨_, rfl⟩
  have key : cr ((B1 + B3 * (ρ * w), B2 + B3 * (δ * w)) - (A1 + A3 * (ρ * w), A2 + A3 * (δ * w)))
        ((C1 + C3 * (ρ * w), C2 + C3 * (δ * w)) - (A1 + A3 * (ρ * w), A2 + A3 * (δ * w))) =
      cr (S B1 B2 B3) (S C1 C2 C3) + cr (S C1 C2 C3) (S A1 A2 A3) + cr (S A1 A2 A3) (S B1 B2 B3) := by
    simp only [hS, cr, Prod.fst_sub, Prod.snd_sub]; ring
  rw [key]
  simp only [hS, cr]
  linear_combination (-((B1 + B3 * (ρ * w)) * (C2 + C3 * (δ * w)) - (B2 + B3 * (δ * w)) * (C1 + C3 * (ρ * w)))) * eA
    + (-((C1 + C3 * (ρ * w)) * (A2 + A3 * (δ * w)) - (C2 + C3 * (δ * w)) * (A1 + A3 * (ρ * w)))) * eB
    + (-((A1 + A3 * (ρ * w)) * (B2 + B3 * (δ * w)) - (A2 + A3 * (δ * w)) * (B1 + B3 * (ρ * w)))) * eC
    + (-(n3 * (A1 * (B2 * C3 - B3 * C2) - A2 * (B1 * C3 - B3 * C1) + A3 * (B1 * C2 - B2 * C1)))) * gw

/-- The determinant of the three rows is positive. Why: expand along the last column, once with the normal `(n, m, 1)` and once with `h`. -/
theorem det_rows {a b c r d e l s t n m hi hj hk : ℝ} (k0 : a * n + b * m + c = 1) (k1 : r * n + d * m + e = 1) (k2 : l * n + s * m + t < 1)
    (hX : a * hi + b * hj + c * hk = 1) (hY : r * hi + d * hj + e * hk = 1) (hZ : l * hi + s * hj + t * hk = 1) (hk1 : hk < 1) (D0 : a * d < b * r) :
    0 < a * (d * t - e * s) - b * (r * t - e * l) + c * (r * s - d * l) := by
  refine pos_of_mul_pos_left (b := 1 - hk) ?_ (sub_pos.2 hk1).le
  have e : (a * (d * t - e * s) - b * (r * t - e * l) + c * (r * s - d * l)) * (1 - hk) = (b * r - a * d) * (1 - (l * n + s * m + t)) := by
    linear_combination (r * s - d * l) * k0 - (a * s - b * l) * k1 - (r * s - d * l) * hX + (a * s - b * l) * hY - (a * d - b * r) * hZ
  rw [e]
  exact mul_pos (sub_pos.2 D0) (sub_pos.2 k2)

/-- An affine function which is positive at `0` and not negative at `τ` is positive in between. -/
theorem affine_pos {a b τ t : ℝ} (a0 : 0 < a) (a1 : 0 ≤ a + τ * b) (t0 : 0 ≤ t) (t1 : t < τ) : 0 < a + t * b := by
  have τ0 : 0 < τ := lt_of_le_of_lt t0 t1
  refine pos_of_mul_pos_right (a := τ) ?_ τ0.le
  have e : τ * (a + t * b) = (τ - t) * a + t * (a + τ * b) := by ring
  rw [e]; exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 t1) a0) (mul_nonneg t0 a1)

/-- The same with positive ends. -/
theorem affine_pos' {a b τ t : ℝ} (a0 : 0 < a) (a1 : 0 < a + τ * b) (t0 : 0 ≤ t) (t1 : t ≤ τ) : 0 < a + t * b := by
  rcases lt_or_eq_of_le t1 with h | h
  exacts [affine_pos a0 a1.le t0 h, h ▸ a1]

/-- The screen points `X`, `Y` of `x (3 + i)`, `x (3 + j)`. -/
structure Front (X Y : ℝ × ℝ) : Prop where
  x1 : 0 < X.1
  x2 : 1 < X.2
  xy2 : X.2 < Y.2
  xy1 : X.1 < Y.1
  y1 : 1 < Y.1
  conv : 0 < cr (Y - (1, 0)) (X - (1, 0))
  atX : 0 < cr ((0, 1) - X) (Y - X)

/-- The screen point with the coordinates `a`, `b`, `c`, for the view along `ρ P + δ Q - (1 / w) R`. -/
def screenPt (a b c ρ δ w : ℝ) : ℝ × ℝ := (a + c * (ρ * w), b + c * (δ * w))

/-- **The signs on the screen before the end of the sweep.** `z = γ - (1 - e)` is the parameter. Why: after multiplication with `γ` each sign is affine in
`z`; it holds at both ends. -/
theorem front_at {a b c r d e n m z w : ℝ} (a0 : 0 < a) (c0 : 0 < c) (d0 : 0 < d) (r0 : 0 < r) (e1 : e < 1) (b1 : b < 1) (re : 1 < r + e)
    (S1 : d < b) (S2 : b * (1 - e) < d * (1 - c)) (S3 : e * (1 - b) < c * (1 - d)) (br : a * d < b * r) (k0 : a * n + b * m + c =
        1) (k1 : r * n + d * m + e = 1)
    (m1 : m < 1) (z0 : 0 ≤ z) (zK : (b - d) * (1 - e + z) < d * (e - c)) (gw : (1 - e + z) * w = 1) :
    Front (screenPt a b c (r + z) d w) (screenPt r d e (r + z) d w) ∧ 1 < (r + z) * w + d * w := by
  have g0 : 0 < 1 - e + z := by linarith
  have w0 : 0 < w := pos_of_mul_pos_right (by rw [gw]; exact one_pos) g0.le
  have D0 : 0 < b * r - a * d := sub_pos.2 br
  have bd : 0 < b - d := sub_pos.2 S1
  have ec : 0 < e - c := pos_of_mul_pos_right (lt_trans (mul_pos bd g0) zK) d0.le
  have σ : 0 < b * r - a * d + d * (1 - c) - b * (1 - e) := by linarith
  have S3' : 0 < c * (1 - d) - e * (1 - b) := sub_pos.2 S3
  have c0' : 0 < a * (1 - e - d) - r * (1 - c - b) := by
    have k : m * (b * r - a * d) = r * (1 - c) - a * (1 - e) := by linear_combination r * k0 - a * k1
    have := mul_lt_mul_of_pos_right m1 D0
    linarith
  have up : ∀ F : ℝ, 0 < F * (1 - e + z) → 0 < F := fun F h => pos_of_mul_pos_left h g0.le
  have y1 : 1 < r + e * ((r + z) * w) := by
    refine sub_pos.1 (up _ ?_)
    have : (r + e * ((r + z) * w) - 1) * (1 - e + z) = (r + e - 1) * (1 + z) := by linear_combination (e * (r + z)) * gw
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have x2 : 1 < b + c * (d * w) := by
    refine sub_pos.1 (up _ ?_)
    have : (b + c * (d * w) - 1) * (1 - e + z) = c * d - (1 - b) * (1 - e + z) := by linear_combination (c * d) * gw
    rw [this]
    refine pos_of_mul_pos_right (a := b - d) ?_ bd.le
    have := mul_lt_mul_of_pos_left zK (sub_pos.2 b1)
    have := mul_pos d0 S3'
    linarith
  have xy2 : b + c * (d * w) < d + e * (d * w) := by
    refine sub_pos.1 (up _ ?_)
    have : (d + e * (d * w) - (b + c * (d * w))) * (1 - e + z) = d * (e - c) - (b - d) * (1 - e + z) := by linear_combination (d * (e - c)) * gw
    rw [this]; exact sub_pos.2 zK
  have xy1 : a + c * ((r + z) * w) < r + e * ((r + z) * w) := by
    refine sub_pos.1 (up _ ?_)
    have : (r + e * ((r + z) * w) - (a + c * ((r + z) * w))) * (1 - e + z) = (r - a + e - c) * (1 - e + z) + (e - c) * (r - (1 - e)) := by
      linear_combination ((e - c) * (r + z)) * gw
    rw [this]
    have fg : 0 < r * (1 - c) - a * (1 - e) := by
      refine pos_of_mul_pos_right (a := d) ?_ d0.le
      have := mul_pos r0 (sub_pos.2 S2)
      have := mul_nonneg (sub_pos.2 e1).le D0.le
      linarith
    rcases le_or_gt 0 (r - a + e - c) with k | k
    · have := mul_nonneg k z0
      linarith
    · refine pos_of_mul_pos_right (a := b - d) ?_ bd.le
      have := mul_lt_mul_of_neg_left zK k
      have := mul_pos ec σ
      linarith
  have conv : 0 < cr (screenPt r d e (r + z) d w - (1, 0)) (screenPt a b c (r + z) d w - (1, 0)) := by
    refine up _ ?_
    have : cr (screenPt r d e (r + z) d w - (1, 0)) (screenPt a b c (r + z) d w - (1,
        0)) * (1 - e + z) = (b * r - a * d + d * (1 - c) - b * (1 - e)) * (1 + z) := by
      simp only [screenPt, cr, Prod.fst_sub, Prod.snd_sub]
      linear_combination (d * (e - c - e * a + c * r) + (r + z) * (e * b - c * d)) * gw
    rw [this]; exact mul_pos σ (by linarith)
  have atX : 0 < cr ((0, 1) - screenPt a b c (r + z) d w) (screenPt r d e (r + z) d w - screenPt a b c (r + z) d w) := by
    refine up _ ?_
    have : cr ((0, 1) - screenPt a b c (r + z) d w) (screenPt r d e (r + z) d w - screenPt a b c (r + z) d w) * (1 - e + z) =
        a * (1 - e - d) - r * (1 - c - b) + z * ((a + c) * (1 - d) - (r + e) * (1 - b)) := by
      simp only [screenPt, cr, Prod.fst_sub, Prod.snd_sub]
      linear_combination ((r + z) * (c - e + e * b - c * d) + d * (c * r - e * a)) * gw
    rw [this]
    rcases le_or_gt 0 ((a + c) * (1 - d) - (r + e) * (1 - b)) with k | k
    · have := mul_nonneg z0 k
      linarith
    · refine pos_of_mul_pos_right (a := b - d) ?_ bd.le
      have zK' : (b - d) * z < d * (1 - c) - b * (1 - e) := by linarith
      have := mul_lt_mul_of_neg_left zK' k
      have := mul_pos S3' σ
      linarith
  have rd : 1 < (r + z) * w + d * w := by
    refine sub_pos.1 (up _ ?_)
    have : ((r + z) * w + d * w - 1) * (1 - e + z) = r + d + e - 1 := by linear_combination (r + z + d) * gw
    rw [this]; linarith
  exact ⟨⟨add_pos a0 (mul_pos c0 (mul_pos (by linarith) w0)), x2, xy2, xy1, y1, conv, atX⟩, rd⟩

/-- The velocity on the screen of the point `B`: the data `a1`, `b2`, `s`, `M`, `τ` of `hasMotionForScreen`. -/
noncomputable def vel (P Q u : ℝ³) (a1 b2 s M τ : ℝ) (B : ℝ³) : ℝ × ℝ := (a1 - M * ⟪B, u⟫ - s * ⟪Q, B⟫, τ + b2 * ⟪B, u⟫ + s * ⟪P, B⟫)

/-- The velocities point into the pentagon at its corners `x 6`, `x i`, `x (3 + j)`, `x (3 + i)`, `x j`. -/
def Corners (X Y vT vP vQ vY vX : ℝ × ℝ) : Prop :=
  (0 < vT.2 ∧ 0 < vT.1) ∧ (0 < cr (Y - (1, 0)) vP ∧ 0 < vP.2) ∧ (0 < cr (X - Y) vY ∧ 0 < cr (Y - (1, 0)) vY) ∧
    (0 < cr ((0, 1) - X) vX ∧ 0 < cr (X - Y) vX) ∧ (0 < vQ.1 ∧ 0 < cr ((0, 1) - X) vQ)

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-- **The view next to `u₀ = V + z • W`.** Velocities which point inward for all small `ε > 0` at the view `u₀ - ε • p 2` give a contradiction. The indices
are `i = 0`, `j = 1`, `k = 2`. -/
theorem at_view (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (h1 : ⟪h, x 4 - x 6⟫ = 1)
    (e1 : q 1 2 < 1) (b1 : q 0 1 < 1) (S1 : q 1 1 < q 0 1) (S2 : q 0 1 * (1 - q 1 2) < q 1 1 * (1 - q 0 2)) (S3 : q 1 2 * (1 - q 0 1) < q 0 2 * (1 - q 1 1))
    {z : ℝ} (z0 : 0 ≤ z) (zK : (q 0 1 - q 1 1) * (1 - q 1 2 + z) < q 1 1 * (q 1 2 - q 0 2)) {P Q R u0 : ℝ³} (hP : P = x 0 - x 6) (hQ : Q = x 1 - x 6)
    (hR : R = x 2 - x 6) (hu0 : u0 = (q 1 0 + z) • P + q 1 1 • Q - (1 - q 1 2 + z) • R) (Gz : 0 < ⟪g 1, u0⟫) (Hz : 0 < ⟪h, u0⟫)
    (hv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ a1 b2 s M τ : ℝ, Corners (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) (1 - q 1 2 + z + ε)⁻¹)
      (screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + z) (q 1 1) (1 - q 1 2 + z + ε)⁻¹) (vel P Q (u0 - ε • R) a1 b2 s M τ 0) (vel P Q (u0 - ε • R) a1 b2 s M τ
          (x 0 - x 6))
      (vel P Q (u0 - ε • R) a1 b2 s M τ (x 1 - x 6)) (vel P Q (u0 - ε • R) a1 b2 s M τ (x 4 - x 6)) (vel P Q (u0 - ε • R) a1 b2 s M τ (x 3 - x 6))) :
    False := by
  have re : 1 < q 1 0 + q 1 2 := by
    have : 1 < q 1 2 + q 1 0 := Cap.one (H.perm (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)).toCap (by rwa [image_perm (by decide)
        (by decide) (by decide)])
    linarith only [this]
  have ls : 1 < q 2 0 + q 2 1 := Cap.one (H.perm (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)).toCap (by rwa [image_perm (by decide)
      (by decide) (by decide)])
  obtain ⟨br, es, cl⟩ := excess_signs H.toCap
  obtain ⟨⟨a0, b0, c0⟩, ⟨r0, d0, e0⟩, l0, s0, t0⟩ := H.pos
  have X0 : x 3 - x 6 = q 0 0 • (x 0 - x 6) + q 0 1 • (x 1 - x 6) + q 0 2 • (x 2 - x 6) := H.a0
  have Y0 : x 4 - x 6 = q 1 0 • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + q 1 2 • (x 2 - x 6) := H.a1
  have Z0 : x 5 - x 6 = q 2 0 • (x 0 - x 6) + q 2 1 • (x 1 - x 6) + q 2 2 • (x 2 - x 6) := H.a2
  have on {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) {i j : Fin 7} (hi : i ∈ s) (hj : j ∈ s) (one : ⟪m, x i - x 6⟫ = 1) : ⟪m,
      x j - x 6⟫ = 1 := (same h hi hj).trans one
  have k0 := on H.g2 (i := 2) (j := 3) (by decide) (by decide) H.ng2
  have k1 := on H.g2 (i := 2) (j := 4) (by decide) (by decide) H.ng2
  have M1 := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
  have i1 := on H.g0 (i := 0) (j := 4) (by decide) (by decide) H.ng0
  have i2 := on H.g0 (i := 0) (j := 5) (by decide) (by decide) H.ng0
  have m1 := (less H.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H.ng0
  have j1 := on H.g1 (i := 1) (j := 3) (by decide) (by decide) H.ng1
  have j2 := on H.g1 (i := 1) (j := 5) (by decide) (by decide) H.ng1
  have hX1 := on hh (i := 4) (j := 3) (by decide) (by decide) h1
  have hZ1 := on hh (i := 4) (j := 5) (by decide) (by decide) h1
  have hR1 := (less hh (i := 4) (j := 2) (by decide) (by decide)).trans_eq h1
  have P1 := H.ng0
  have Q1 := H.ng1
  have R1 := H.ng2
  rw [← hP] at P1
  rw [← hQ] at Q1
  rw [← hR] at R1 m1 hR1
  rw [← hP, ← hQ, ← hR] at X0 Y0 Z0
  rw [X0, comb, R1, mul_one] at k0
  rw [Y0, comb, R1, mul_one] at k1
  rw [Y0, comb, P1, mul_one] at i1
  rw [Z0, comb, P1, mul_one] at i2
  rw [X0, comb, Q1, mul_one] at j1
  rw [Z0, comb, Q1, mul_one] at j2
  rw [X0, comb] at hX1
  rw [Y0, comb] at h1
  rw [Z0, comb] at hZ1
  rw [← hQ] at M1
  have hD : Minimality.det3 P Q R ≠ 0 := by rw [hP, hQ, hR, ← det_eq]; exact H.toCap.det_ne
  have g0' : 0 < 1 - q 1 2 + z := by linarith
  obtain ⟨F0, rd0⟩ := front_at a0 c0 d0 r0 e1 b1 re S1 S2 S3 br k0 k1 M1 z0 zK (mul_inv_cancel₀ g0'.ne')
  -- the strict signs stay for small `ε`
  have cf : ContinuousAt (fun ε : ℝ => (1 - q 1 2 + z + ε)⁻¹) 0 := (continuousAt_const.add continuousAt_id).inv₀ (by simpa using g0'.ne')
  have ev : ∀ F G : ℝ → ℝ, Continuous F → Continuous G → F (1 - q 1 2 + z)⁻¹ < G (1 - q 1 2 + z)⁻¹ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (1 - q 1 2 + z + ε)⁻¹ < G (1 - q 1 2 + z + ε)⁻¹ := fun F G hF hG k =>
    ((hF.continuousAt.comp cf).eventually_lt (hG.continuousAt.comp cf) (by simpa using k)).filter_mono nhdsWithin_le_nhds
  have E1 := ev (fun _ => 0) (fun w => (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) w).1) (by fun_prop) (by unfold screenPt; fun_prop) F0.x1
  have E2 := ev (fun _ => 1) (fun w => (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) w).2) (by fun_prop) (by unfold screenPt; fun_prop) F0.x2
  have E3 := ev (fun w => (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) w).2) (fun w => (screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + z) (q 1 1) w).2)
    (by unfold screenPt; fun_prop) (by unfold screenPt; fun_prop) F0.xy2
  have E4 := ev (fun w => (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) w).1) (fun w => (screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + z) (q 1 1) w).1)
    (by unfold screenPt; fun_prop) (by unfold screenPt; fun_prop) F0.xy1
  have E5 := ev (fun _ => 1) (fun w => (screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + z) (q 1 1) w).1) (by fun_prop) (by unfold screenPt; fun_prop) F0.y1
  have E6 := ev (fun _ => 0) (fun w => cr (screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + z) (q 1 1) w - (1,
      0)) (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) w - (1, 0)))
    (by fun_prop) (by unfold cr screenPt; fun_prop) F0.conv
  have E7 := ev (fun _ => 0) (fun w => cr ((0, 1) - screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) w)
    (screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + z) (q 1 1) w - screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) w)) (by fun_prop)
        (by unfold cr screenPt; fun_prop) F0.atX
  have E8 := ev (fun _ => 1) (fun w => (q 1 0 + z) * w + q 1 1 * w) (by fun_prop) (by fun_prop) rd0
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < q 1 0 + q 1 1 + q 1 2 - 1 := (eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
  have zp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  -- the faces next to `x 5` see the view from the right side
  have view : ∀ n : ℝ³, ⟪n, u0⟫ = (q 1 0 + z) * ⟪n, P⟫ + q 1 1 * ⟪n, Q⟫ - (1 - q 1 2 + z) * ⟪n, R⟫ := fun n => by
    rw [hu0]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  have near : ∀ n : ℝ³, 0 < ⟪n, u0⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (q 1 0 + z) * ⟪n, P⟫ + q 1 1 * ⟪n, Q⟫ - (1 - q 1 2 + z + ε) * ⟪n, R⟫ := fun n k => by
    have c : Continuous fun ε : ℝ => (q 1 0 + z) * ⟪n, P⟫ + q 1 1 * ⟪n, Q⟫ - (1 - q 1 2 + z + ε) * ⟪n, R⟫ := by fun_prop
    exact (c.continuousAt.eventually_const_lt (by rw [view] at k; simpa using k)).filter_mono nhdsWithin_le_nhds
  have Fi : 0 < ⟪g 0, u0⟫ := by
    rw [view, P1]
    have : (q 1 0 + z) * 1 + q 1 1 * ⟪g 0, Q⟫ - (1 - q 1 2 + z) * ⟪g 0, R⟫ = (1 + z) * (1 - ⟪g 0, R⟫) := by linear_combination i1
    rw [this]; exact mul_pos (by linarith) (sub_pos.2 m1)
  have E := (((((E1.and E2).and (E3.and E4)).and ((E5.and E6).and (E7.and E8))).and (small.and zp)).and ((near _ Fi).and ((near _ Gz).and
      (near _ Hz)))).and hv
  obtain ⟨ε, ⟨⟨⟨⟨⟨h1x, h2x⟩, h3x, h4x⟩, ⟨h5x, h6x⟩, h7x, h8x⟩, sm, ε0⟩, Ni, Nj, Nh⟩, a1, b2, s, M, τ, V⟩ := E.exists
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 1 - q 1 2 + z + ε := ⟨_, rfl⟩
  rw [← hγ] at h1x h2x h3x h4x h5x h6x h7x h8x Ni Nj Nh V
  obtain ⟨w, hw⟩ : ∃ w, w = γ⁻¹ := ⟨_, rfl⟩
  rw [← hw] at h1x h2x h3x h4x h5x h6x h7x h8x V
  have γ0 : 0 < γ := by rw [hγ]; linarith
  have w0 : 0 < w := by rw [hw]; exact inv_pos.2 γ0
  have gw : γ * w = 1 := by rw [hw, mul_inv_cancel₀ γ0.ne']
  obtain ⟨u, hu⟩ : ∃ u, u = u0 - ε • R := ⟨_, rfl⟩
  rw [← hu] at V
  have uPQR : u = (q 1 0 + z) • P + q 1 1 • Q + (-γ) • R := by rw [hu, hu0, hγ]; module
  have hDu : Minimality.det3 P Q u ≠ 0 := by
    rw [uPQR, det_view]; exact mul_ne_zero (neg_ne_zero.2 γ0.ne') hD
  obtain ⟨α, hα⟩ : ∃ α : Fin 7 → ℝ, α = ![1, 0, 0, q 0 0, q 1 0, q 2 0, 0] := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin 7 → ℝ, β = ![0, 1, 0, q 0 1, q 1 1, q 2 1, 0] := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 7 → ℝ, c = ![0, 0, 1, q 0 2, q 1 2, q 2 2, 0] := ⟨_, rfl⟩
  have coord : ∀ n, x n - x 6 = α n • P + β n • Q + c n • R := by
    intro n; rw [hα, hβ, hc]
    fin_cases n <;> simp [hP, hQ, hR] <;> rw [← hP, ← hQ, ← hR] <;> assumption
  obtain ⟨S, hS⟩ : ∃ S : Fin 7 → ℝ × ℝ, S = fun n => screenPt (α n) (β n) (c n) (q 1 0 + z) (q 1 1) w := ⟨_, rfl⟩
  have chart : ∀ n, x n - x 6 = (S n).1 • P + (S n).2 • Q + (-(c n * w)) • u := fun n => by
    have k : c n • R = (c n * w * γ) • R := by rw [mul_assoc, mul_comm w, gw, mul_one]
    rw [coord, k, hS, uPQR]; simp only [screenPt]; module
  have S0' : S 0 = (1, 0) := by simp [hS, screenPt, hα, hβ, hc]
  have S1' : S 1 = (0, 1) := by simp [hS, screenPt, hα, hβ, hc]
  have S2' : S 2 = ((q 1 0 + z) * w, q 1 1 * w) := by simp [hS, screenPt, hα, hβ, hc]
  have S3' : S 3 = screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) w := by simp [hS, hα, hβ, hc]
  have S4 : S 4 = screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + z) (q 1 1) w := by simp [hS, hα, hβ, hc]
  have S5 : S 5 = screenPt (q 2 0) (q 2 1) (q 2 2) (q 1 0 + z) (q 1 1) w := by simp [hS, hα, hβ, hc]
  have S6 : S 6 = (0, 0) := by simp [hS, screenPt, hα, hβ, hc]
  have pos2 : 0 < q 1 1 + q 1 2 * (q 1 1 * w) := add_pos d0 (mul_pos e0 (mul_pos d0 w0))
  refine hN (pentagon_motion P Q u hDu S (fun k => vel P Q u a1 b2 s M τ (x k - x 6)) (fun n => -(c n * w)) chart a1 b2 s M τ (fun _ => rfl)
      (fun _ => rfl) S0' S1' S6
    (by rw [S4]; exact pos2) (by rw [S3']; exact h1x) (by rw [S3', S4]; exact h6x) (by rw [S3', S4]; exact h7x) ?_ ?_ ?_)
  · rw [sub_self, S3', S4]; exact V
  · -- `x 2` is inside the triangle of `x i`, `x (3 + j)`, `x j`
    refine ⟨0, 4, 1, ?_, ?_, ?_⟩
    · have : cr (S 4 - S 0) (S 2 - S 0) = q 1 1 * w * ε := by
        rw [S0', S2', S4]; simp only [screenPt, cr, Prod.fst_sub, Prod.snd_sub]
        rw [hγ] at gw; linear_combination (-(q 1 1)) * gw
      rw [this]; exact mul_pos (mul_pos d0 w0) ε0
    · have : cr (S 1 - S 4) (S 2 - S 4) = w * (z * (q 1 0 + q 1 1 + q 1 2 - 1) + q 1 0 * ε) := by
        rw [S1', S2', S4]; simp only [screenPt, cr, Prod.fst_sub, Prod.snd_sub]
        rw [hγ] at gw; linear_combination (-(q 1 0)) * gw
      rw [this]; exact mul_pos w0 (add_pos_of_nonneg_of_pos (mul_nonneg z0 (by linarith)) (mul_pos r0 ε0))
    · have : cr (S 0 - S 1) (S 2 - S 1) = w * (q 1 0 + q 1 1 + q 1 2 - 1 - ε) := by
        rw [S0', S1', S2']; simp only [cr, Prod.fst_sub, Prod.snd_sub]
        rw [hγ] at gw; linear_combination gw
      rw [this]; exact mul_pos w0 (sub_pos.2 sm)
  · -- `x 5` is inside the quadrilateral
    have area : 0 < (S 3).1 + (S 3).2 - 1 := by
      have a := mul_pos c0 (mul_pos (show 0 < q 1 0 + z by linarith) w0)
      have b := mul_pos c0 (mul_pos d0 w0)
      have bc : 1 < q 0 1 + q 0 2 := Cap.one H.toCap hN
      rw [S3'] ; simp only [screenPt]
      have := mul_lt_mul_of_pos_left h8x c0
      linarith
    refine inside_pentagon S 6 0 1 3 4 5 S6 S0' S1' (by rw [S3']; exact zero_lt_one.trans h2x) (by rw [S4]; exact h5x) (by rw [S3', S4]; exact h4x)
      ?_ ?_ ?_ ?_ area
    · rw [S0', S4, S5]
      have k := face_cr (A1 := 1) (A2 := 0) (A3 := 0) (B1 := q 1 0) (B2 := q 1 1) (B3 := q 1 2) (C1 := q 2 0) (C2 := q 2 1) (C3 := q 2 2) (n1 := 1) (n2 :=
          ⟪g 0, Q⟫)
        (n3 := ⟪g 0, R⟫) (ρ := q 1 0 + z) (δ := q 1 1) (by ring) (by linear_combination i1) (by linear_combination i2) gw
      simp only [zero_mul, add_zero] at k
      simp only [screenPt]; rw [k]
      have p : 0 < -((1 : ℝ) * (q 1 0 + z) + ⟪g 0, Q⟫ * q 1 1 - ⟪g 0, R⟫ * γ) * -1 := by
        rw [P1] at Ni; linarith
      have := mul_pos (mul_pos w0 (show 0 < (q 1 0 + z) * ⟪g 0, P⟫ + q 1 1 * ⟪g 0, Q⟫ - γ * ⟪g 0, R⟫ from Ni)) (sub_pos.2 es)
      rw [P1] at this; linear_combination this
    · rw [S3', S4, S5]
      have k := face_cr (A1 := q 1 0) (A2 := q 1 1) (A3 := q 1 2) (B1 := q 0 0) (B2 := q 0 1) (B3 := q 0 2) (C1 := q 2 0) (C2 := q 2 1) (C3 :=
          q 2 2) (n1 := ⟪h, P⟫)
        (n2 := ⟪h, Q⟫) (n3 := ⟪h, R⟫) (ρ := q 1 0 + z) (δ := q 1 1) (by linear_combination h1) (by linear_combination hX1) (by linear_combination hZ1) gw
      simp only [screenPt]; rw [k]
      have dq := det_rows k0 k1 (l := q 2 0) (s := q 2 1) (t := q 2 2)
        ((less H.g2 (i := 2) (j := 5) (by decide) (by decide)).trans_eq H.ng2 |> fun k => by rw [Z0, comb, R1, mul_one] at k; exact k)
        (hi := ⟪h, P⟫) (hj := ⟪h, Q⟫) (hk := ⟪h, R⟫) hX1 h1 hZ1 hR1 br
      have := mul_pos (mul_pos w0 Nh) dq
      linear_combination this
    · rw [S1', S3', S5]
      have k := face_cr (A1 := q 0 0) (A2 := q 0 1) (A3 := q 0 2) (B1 := 0) (B2 := 1) (B3 := 0) (C1 := q 2 0) (C2 := q 2 1) (C3 := q 2 2) (n1 :=
          ⟪g 1, P⟫) (n2 := 1)
        (n3 := ⟪g 1, R⟫) (ρ := q 1 0 + z) (δ := q 1 1) (by linear_combination j1) (by ring) (by linear_combination j2) gw
      simp only [zero_mul, add_zero] at k
      simp only [screenPt]; rw [k]
      have := mul_pos (mul_pos w0 Nj) (sub_pos.2 cl)
      rw [Q1] at this; linear_combination this
    · have e : cr (S 0 - S 1) (S 5 - S 1) = (S 5).1 + (S 5).2 - 1 := by
        rw [S0', S1']; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
      rw [e, S5]; simp only [screenPt]
      have a := mul_lt_mul_of_pos_left h8x t0
      have m := mul_pos t0 (mul_pos (show 0 < q 1 0 + z by linarith) w0)
      have l1 : 0 < q 2 0 + q 2 1 + q 2 2 - 1 := by linarith
      linarith

/-- **Velocities at the end of the sweep**, where `x (3 + j)` is not lower than `x i` and `x (3 + j)`,
`x (3 + i)` have the same second coordinate on the screen. Why: the second coordinate of the velocity is
`ε - D B`, where `D B = ⟪P, P⟫ * ⟪B, u⟫ - ⟪P, B⟫ * ⟪P, u⟫` vanishes at `x i` and `ε` is below its values at `x (3 + j)`,
`x (3 + i)`. The first one is large, with the sign of `th - ⟪B, u⟫`. -/
theorem end_velocities {X Y : ℝ × ℝ} {P Q u A B : ℝ³} (x1 : 0 < X.1) (x2 : 1 < X.2) (flat : X.2 = Y.2) (xy1 : X.1 < Y.1)
    (p0 : 0 < ⟪P, u⟫) (qP : ⟪Q, u⟫ < ⟪P, u⟫) (aP : ⟪A, u⟫ < ⟪P, u⟫) (bP : ⟪P, u⟫ ≤ ⟪B, u⟫)
    (DB : 0 < ⟪P, P⟫ * ⟪B, u⟫ - ⟪P, B⟫ * ⟪P, u⟫) (DA : 0 < ⟪P, P⟫ * ⟪A, u⟫ - ⟪P, A⟫ * ⟪P, u⟫) :
    ∃ th ε M : ℝ, Corners X Y (vel P Q u (M * th) (-⟪P, P⟫) ⟪P, u⟫ M ε 0) (vel P Q u (M * th) (-⟪P, P⟫) ⟪P, u⟫ M ε P)
      (vel P Q u (M * th) (-⟪P, P⟫) ⟪P, u⟫ M ε Q) (vel P Q u (M * th) (-⟪P, P⟫) ⟪P, u⟫ M ε B) (vel P Q u (M * th) (-⟪P, P⟫) ⟪P, u⟫ M ε A) := by
  obtain ⟨m, hm⟩ : ∃ m, m = max (max ⟪Q, u⟫ ⟪A, u⟫) 0 := ⟨_, rfl⟩
  have mP : m < ⟪P, u⟫ := by rw [hm]; exact max_lt (max_lt qP aP) p0
  obtain ⟨th, hth⟩ : ∃ th, th = (m + ⟪P, u⟫) / 2 := ⟨_, rfl⟩
  have mth : m < th := by rw [hth]; linarith
  have thP : th < ⟪P, u⟫ := by rw [hth]; linarith
  have th0 : 0 < th := lt_of_le_of_lt (hm ▸ le_max_right _ _) mth
  have thQ : ⟪Q, u⟫ < th := lt_of_le_of_lt (hm ▸ le_trans (le_max_left _ _) (le_max_left _ _)) mth
  have thA : ⟪A, u⟫ < th := lt_of_le_of_lt (hm ▸ le_trans (le_max_right _ _) (le_max_left _ _)) mth
  obtain ⟨DBv, hDB⟩ : ∃ D, D = ⟪P, P⟫ * ⟪B, u⟫ - ⟪P, B⟫ * ⟪P, u⟫ := ⟨_, rfl⟩
  obtain ⟨DAv, hDA⟩ : ∃ D, D = ⟪P, P⟫ * ⟪A, u⟫ - ⟪P, A⟫ * ⟪P, u⟫ := ⟨_, rfl⟩
  rw [← hDB] at DB
  rw [← hDA] at DA
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min DBv DAv / 2 := ⟨_, rfl⟩
  have mn : 0 < min DBv DAv := lt_min DB DA
  have ε0 : 0 < ε := by rw [hε]; linarith
  have εB : ε < DBv := by rw [hε]; linarith [min_le_left DBv DAv]
  have εA : ε < DAv := by rw [hε]; linarith [min_le_right DBv DAv]
  have Y2 : 0 < Y.2 := by linarith
  have X2' : 0 < X.2 - 1 := sub_pos.2 x2
  have E : ∀ᶠ M in atTop, 0 < M ∧
      -(Y.1 - 1) * ε < Y.2 * (⟪P, u⟫ * ⟪Q, P⟫ + M * (⟪P, u⟫ - th)) ∧
      -(Y.1 - 1) * (ε - DBv) < Y.2 * (⟪P, u⟫ * ⟪Q, B⟫ + M * (⟪B, u⟫ - th)) ∧
      0 < 1 * (-(⟪P, u⟫ * ⟪Q, A⟫) + M * (th - ⟪A, u⟫)) ∧
      0 < 1 * (-(⟪P, u⟫ * ⟪Q, Q⟫) + M * (th - ⟪Q, u⟫)) ∧
      X.1 * (ε - ⟪P, P⟫ * ⟪Q, u⟫ + ⟪P, u⟫ * ⟪P, Q⟫) < (X.2 - 1) * (-(⟪P, u⟫ * ⟪Q, Q⟫) + M * (th - ⟪Q, u⟫)) :=
    (eventually_gt_atTop 0).and ((eventually_large Y2 (sub_pos.2 thP)).and ((eventually_large Y2 (sub_pos.2 (lt_of_lt_of_le thP bP))).and
      ((eventually_large one_pos (sub_pos.2 thA)).and ((eventually_large one_pos (sub_pos.2 thQ)).and (eventually_large X2' (sub_pos.2 thQ))))))
  obtain ⟨M, M0, mP', mB, mA, mQ, mQ'⟩ := E.exists
  have vT : vel P Q u (M * th) (-⟪P, P⟫) ⟪P, u⟫ M ε 0 = (M * th, ε) := by simp [vel]
  have vP : vel P Q u (M * th) (-⟪P, P⟫) ⟪P, u⟫ M ε P = (-(⟪P, u⟫ * ⟪Q, P⟫ + M * (⟪P, u⟫ - th)), ε) := by
    simp only [vel, Prod.mk.injEq]; constructor <;> ring
  have vQ : vel P Q u (M * th) (-⟪P, P⟫) ⟪P, u⟫ M ε Q = (-(⟪P, u⟫ * ⟪Q, Q⟫) + M * (th - ⟪Q, u⟫), ε - ⟪P, P⟫ * ⟪Q, u⟫ + ⟪P, u⟫ * ⟪P, Q⟫) := by
    simp only [vel, Prod.mk.injEq]; constructor <;> ring
  have vB : vel P Q u (M * th) (-⟪P, P⟫) ⟪P, u⟫ M ε B = (-(⟪P, u⟫ * ⟪Q, B⟫ + M * (⟪B, u⟫ - th)), ε - DBv) := by
    simp only [vel, Prod.mk.injEq, hDB]; constructor <;> ring
  have vA : vel P Q u (M * th) (-⟪P, P⟫) ⟪P, u⟫ M ε A = (-(⟪P, u⟫ * ⟪Q, A⟫) + M * (th - ⟪A, u⟫), ε - DAv) := by
    simp only [vel, Prod.mk.injEq, hDA]; constructor <;> ring
  refine ⟨th, ε, M, ?_⟩
  rw [Corners, vT, vP, vQ, vB, vA]
  simp only [cr, Prod.fst_sub, Prod.snd_sub, flat]
  have XY : 0 < Y.1 - X.1 := sub_pos.2 xy1
  refine ⟨⟨ε0, mul_pos M0 th0⟩, ⟨?_, ε0⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination mP'
  · have := mul_pos XY (sub_pos.2 εB); linear_combination this
  · linear_combination mB
  · have := mul_pos X2' (show 0 < -(⟪P, u⟫ * ⟪Q, A⟫) + M * (th - ⟪A, u⟫) by linarith)
    have := mul_pos x1 (sub_pos.2 εA)
    rw [flat] at *; linarith
  · have := mul_pos XY (sub_pos.2 εA); linear_combination this
  · linarith
  · rw [flat] at mQ'; linear_combination mQ'

set_option maxHeartbeats 800000 in
/-- **The sweep**, for `i = 0`, `j = 1`, `k = 2`. -/
theorem sweep_solid (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (h1 : ⟪h, x 4 - x 6⟫ = 1)
    (e1 : q 1 2 < 1) (b1 : q 0 1 < 1) (S1 : q 1 1 < q 0 1) (S2 : q 0 1 * (1 - q 1 2) < q 1 1 * (1 - q 0 2)) (S3 : q 1 2 * (1 - q 0 1) < q 0 2 * (1 - q 1 1))
    {V W : ℝ³} (hV : V = x 4 - x 2) (hW : W = x 0 - x 2) {τ : ℝ} (τ0 : 0 < τ) (τ1 : τ * (q 0 1 - q 1 1) ≤ q 1 1 * (1 - q 0 2) - q 0 1 * (1 - q 1 2))
    (G0 : 0 < ⟪g 1, V⟫) (G1 : 0 < ⟪g 1, V + τ • W⟫) (H1 : 0 ≤ ⟪h, V + τ • W⟫) (YP : 0 ≤ ⟪x 4 - x 0, V⟫) (PY : 0 < ⟪x 0 - x 6, x 0 - x 4⟫)
    (m0 : 0 < ⟪x 0 - x 6, V⟫ ∧ ⟪x 1 - x 6, V⟫ < ⟪x 0 - x 6, V⟫ ∧ ⟪x 3 - x 6, V⟫ < ⟪x 0 - x 6, V⟫)
    (m1 : 0 < ⟪x 0 - x 6, V + τ • W⟫ ∧ ⟪x 1 - x 6, V + τ • W⟫ < ⟪x 0 - x 6, V + τ • W⟫ ∧ ⟪x 3 - x 6, V + τ • W⟫ < ⟪x 0 - x 6, V + τ • W⟫)
    (fin : τ * (q 0 1 - q 1 1) = q 1 1 * (1 - q 0 2) - q 0 1 * (1 - q 1 2) ∨ ⟪x 4 - x 0, V + τ • W⟫ < 0) :
    IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  obtain ⟨P, hP⟩ : ∃ P, P = x 0 - x 6 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = x 1 - x 6 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = x 2 - x 6 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = x 4 - x 6 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = x 3 - x 6 := ⟨_, rfl⟩
  have YPQR : Y = q 1 0 • P + q 1 1 • Q + q 1 2 • R := by rw [hY, hP, hQ, hR]; exact H.a1
  have XPQR : X = q 0 0 • P + q 0 1 • Q + q 0 2 • R := by rw [hX, hP, hQ, hR]; exact H.a0
  have VY : V = Y - R := by rw [hV, hY, hR, sub_sub_sub_cancel_right]
  have WP : W = P - R := by rw [hW, hP, hR, sub_sub_sub_cancel_right]
  have ux : ∀ z : ℝ, V + z • W = (q 1 0 + z) • P + q 1 1 • Q - (1 - q 1 2 + z) • R := fun z => by rw [VY, WP, YPQR]; module
  have d40 : x 4 - x 0 = Y - P := by rw [hY, hP, sub_sub_sub_cancel_right]
  have d04 : x 0 - x 4 = P - Y := by rw [hY, hP, sub_sub_sub_cancel_right]
  rw [d40] at YP fin
  rw [d04, ← hP] at PY
  rw [← hP, ← hQ, ← hX] at m0 m1
  obtain ⟨⟨-, -, -⟩, ⟨-, d0, -⟩, -, -, -⟩ := H.pos
  have bd : 0 < q 0 1 - q 1 1 := sub_pos.2 S1
  -- the sweep stays before its end
  have zK : ∀ z : ℝ, z < τ → (q 0 1 - q 1 1) * (1 - q 1 2 + z) < q 1 1 * (q 1 2 - q 0 2) := fun z hz => by
    have := mul_lt_mul_of_pos_left hz bd
    linarith
  have height : ∀ A B : ℝ³, ∀ z : ℝ, ⟪A, V + z • W⟫ - ⟪B, V + z • W⟫ = (⟪A, V⟫ - ⟪B, V⟫) + z * (⟪A, W⟫ - ⟪B, W⟫) := fun A B z => by
    simp only [inner_add_right, real_inner_smul_right]; ring
  have one : ∀ A : ℝ³, ∀ z : ℝ, ⟪A, V + z • W⟫ = ⟪A, V⟫ + z * ⟪A, W⟫ := fun A z => by
    simp only [inner_add_right, real_inner_smul_right]
  have between : ∀ A B : ℝ³, ⟪B, V⟫ < ⟪A, V⟫ → ⟪B, V + τ • W⟫ < ⟪A, V + τ • W⟫ → ∀ z : ℝ, 0 ≤ z → z ≤ τ → ⟪B, V + z • W⟫ < ⟪A, V + z • W⟫ :=
      fun A B k0 k1 z z0 z1 => by
    rw [← sub_pos, height] at k1 ⊢
    exact affine_pos' (sub_pos.2 k0) k1 z0 z1
  have Ppos : ∀ z : ℝ, 0 ≤ z → z ≤ τ → 0 < ⟪P, V + z • W⟫ := fun z z0 z1 => by
    rw [one]; exact affine_pos' m0.1 (by rw [← one]; exact m1.1) z0 z1
  have Gpos : ∀ z : ℝ, 0 ≤ z → z ≤ τ → 0 < ⟪g 1, V + z • W⟫ := fun z z0 z1 => by
    rw [one]; exact affine_pos' G0 (by rw [← one]; exact G1) z0 z1
  have Hpos : ∀ z : ℝ, 0 ≤ z → z < τ → 0 < ⟪h, V + z • W⟫ := fun z z0 z1 => by
    have at0 : 0 < ⟪h, V⟫ := by
      rw [hV, ← sub_sub_sub_cancel_right (x 4) (x 2) (x 6), inner_sub_right, h1]
      exact sub_pos.2 ((less hh (i := 4) (j := 2) (by decide) (by decide)).trans_eq h1)
    rw [one]; exact affine_pos at0 (by rw [← one]; exact H1) z0 z1
  have DY : ∀ z : ℝ, 0 < ⟪P, V + z • W⟫ → ⟪P, V + z • W⟫ ≤ ⟪Y, V + z • W⟫ → 0 < ⟪P, P⟫ * ⟪Y, V + z • W⟫ - ⟪P, Y⟫ * ⟪P, V + z • W⟫ := fun z p0 le => by
    have n : (0 : ℝ) ≤ ⟪P, P⟫ := real_inner_self_nonneg
    have a := mul_le_mul_of_nonneg_left le n
    have b := mul_pos p0 PY
    rw [inner_sub_right] at b
    linarith
  rcases lt_or_ge (⟪Y, V + τ • W⟫) (⟪P, V + τ • W⟫) with low | high
  · -- `x (3 + j)` becomes lower than `x i`
    obtain ⟨A, hA⟩ : ∃ A, A = ⟪Y, V⟫ - ⟪P, V⟫ := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = ⟪Y, W⟫ - ⟪P, W⟫ := ⟨_, rfl⟩
    have A0 : 0 ≤ A := by rw [hA, ← inner_sub_left]; exact YP
    have AB : A + τ * B < 0 := by rw [hA, hB, ← height]; exact sub_neg.2 low
    have B0 : B < 0 := by
      by_contra k
      linarith [mul_nonneg τ0.le (not_lt.1 k)]
    obtain ⟨z0, hz0⟩ : ∃ z0, z0 = A / -B := ⟨_, rfl⟩
    have z00 : 0 ≤ z0 := by rw [hz0]; exact div_nonneg A0 (neg_pos.2 B0).le
    have zero : A + z0 * B = 0 := by rw [hz0]; field_simp [B0.ne]; ring
    have z0τ : z0 < τ := by
      rw [hz0, div_lt_iff₀ (neg_pos.2 B0)]; linarith
    have eq : ⟪Y, V + z0 • W⟫ = ⟪P, V + z0 • W⟫ := by
      rw [← sub_eq_zero, height, ← hA, ← hB, zero]
    have c : ∀ A : ℝ³, Continuous fun z : ℝ => ⟪A, V + z • W⟫ := fun A => by fun_prop
    have lt : ∀ F G : ℝ → ℝ, Continuous F → Continuous G → F z0 < G z0 → ∀ᶠ z in 𝓝[>] z0, F z < G z := fun F G hF hG k =>
      (hF.continuousAt.eventually_lt hG.continuousAt k).filter_mono nhdsWithin_le_nhds
    have E1 := lt (fun _ => 0) (fun z => ⟪P, P⟫ * ⟪Y, V + z • W⟫ - ⟪P, Y⟫ * ⟪P, V + z • W⟫) (by fun_prop) (by fun_prop) (DY z0 (Ppos z0 z00 z0τ.le) eq.ge)
    have E2 := lt (fun _ => 0) (fun z => ⟪Y, V + z • W⟫) (by fun_prop) (c Y) (eq ▸ Ppos z0 z00 z0τ.le)
    have E3 := lt (fun z => ⟪Q, V + z • W⟫) (fun z => ⟪Y, V + z • W⟫) (c Q) (c Y) (eq ▸ between P Q m0.2.1 m1.2.1 z0 z00 z0τ.le)
    have E4 := lt (fun z => ⟪X, V + z • W⟫) (fun z => ⟪Y, V + z • W⟫) (c X) (c Y) (eq ▸ between P X m0.2.2 m1.2.2 z0 z00 z0τ.le)
    have E5 : ∀ᶠ z in 𝓝[>] z0, z < τ := (eventually_lt_nhds z0τ).filter_mono nhdsWithin_le_nhds
    have E6 : ∀ᶠ z in 𝓝[>] z0, z0 < z := self_mem_nhdsWithin
    obtain ⟨z, ⟨⟨⟨k1, k2⟩, k3, k4⟩, k5, k6⟩⟩ := (((E1.and E2).and (E3.and E4)).and (E5.and E6)).exists
    have z0' : 0 ≤ z := by linarith
    have yP : ⟪Y, V + z • W⟫ < ⟪P, V + z • W⟫ := by
      rw [← sub_neg, height, ← hA, ← hB]
      have := mul_lt_mul_of_neg_right k6 B0
      linarith
    refine at_view H hN hh h1 e1 b1 S1 S2 S3 z0' (zK z k5) hP hQ hR (ux z) (Gpos z z0' k5.le) (Hpos z z0' k5) ?_
    have ev : ∀ F G : ℝ → ℝ, Continuous F → Continuous G → F 0 < G 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε < G ε := fun F G hF hG k =>
      (hF.continuousAt.eventually_lt hG.continuousAt k).filter_mono nhdsWithin_le_nhds
    have cu : ∀ A : ℝ³, Continuous fun ε : ℝ => ⟪A, V + z • W - ε • R⟫ := fun A => by fun_prop
    have F1 := ev (fun _ => 0) (fun ε => ⟪P, P⟫ * ⟪Y, V + z • W - ε • R⟫ - ⟪P, Y⟫ * ⟪P, V + z • W - ε • R⟫) (by fun_prop) (by fun_prop) (by simpa using k1)
    have F2 := ev (fun _ => 0) (fun ε => ⟪Y, V + z • W - ε • R⟫) (by fun_prop) (cu Y) (by simpa using k2)
    have F3 := ev (fun ε => ⟪Q, V + z • W - ε • R⟫) (fun ε => ⟪Y, V + z • W - ε • R⟫) (cu Q) (cu Y) (by simpa using k3)
    have F4 := ev (fun ε => ⟪X, V + z • W - ε • R⟫) (fun ε => ⟪Y, V + z • W - ε • R⟫) (cu X) (cu Y) (by simpa using k4)
    have F5 := ev (fun ε => ⟪Y, V + z • W - ε • R⟫) (fun ε => ⟪P, V + z • W - ε • R⟫) (cu Y) (cu P) (by simpa using yP)
    have g0 : 0 < 1 - q 1 2 + z := by linarith
    -- the screen signs, for the corner velocities
    obtain ⟨⟨-, b0, -⟩, ⟨r0, -, e0⟩, -, -, -⟩ := H.pos
    obtain ⟨⟨a0, -, c0⟩, -, -, -, -⟩ := H.pos
    have re : 1 < q 1 0 + q 1 2 := by
      have : 1 < q 1 2 + q 1 0 := Cap.one (H.perm (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)).toCap (by rwa [image_perm (by decide)
          (by decide) (by decide)])
      linarith only [this]
    have k0 := (same H.g2 (i := 2) (j := 3) (by decide) (by decide)).trans H.ng2
    have k1' := (same H.g2 (i := 2) (j := 4) (by decide) (by decide)).trans H.ng2
    have M1 := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
    rw [H.a0, comb, H.ng2, mul_one] at k0
    rw [H.a1, comb, H.ng2, mul_one] at k1'
    obtain ⟨F0, -⟩ := front_at a0 c0 d0 r0 e1 b1 re S1 S2 S3 (excess_signs H.toCap).1 k0 k1' M1 z0' (zK z k5) (mul_inv_cancel₀ g0.ne')
    have cf : ContinuousAt (fun ε : ℝ => (1 - q 1 2 + z + ε)⁻¹) 0 := (continuousAt_const.add continuousAt_id).inv₀ (by simpa using g0.ne')
    have evw : ∀ F G : ℝ → ℝ, Continuous F → Continuous G → F (1 - q 1 2 + z)⁻¹ < G (1 - q 1 2 + z)⁻¹ →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (1 - q 1 2 + z + ε)⁻¹ < G (1 - q 1 2 + z + ε)⁻¹ := fun F G hF hG k =>
      ((hF.continuousAt.comp cf).eventually_lt (hG.continuousAt.comp cf) (by simpa using k)).filter_mono nhdsWithin_le_nhds
    have W1 := evw (fun _ => 1) (fun w => (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) w).2) (by fun_prop) (by unfold screenPt; fun_prop) F0.x2
    have W2 := evw (fun w => (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) w).2) (fun w => (screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + z) (q 1 1) w).2)
      (by unfold screenPt; fun_prop) (by unfold screenPt; fun_prop) F0.xy2
    have W3 := evw (fun _ => 0) (fun w => cr (screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + z) (q 1 1) w - (1,
        0)) (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) w - (1, 0)))
      (by fun_prop) (by unfold cr screenPt; fun_prop) F0.conv
    filter_upwards [F1, F2, F3, F4, F5, W1, W2, W3] with ε u1 u2 u3 u4 u5 w1 w2 w3
    obtain ⟨u, hu⟩ : ∃ u, u = V + z • W - ε • R := ⟨_, rfl⟩
    rw [← hu] at u1 u2 u3 u4 u5 ⊢
    obtain ⟨Xs, hXs⟩ : ∃ Xs, Xs = screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + z) (q 1 1) (1 - q 1 2 + z + ε)⁻¹ := ⟨_, rfl⟩
    obtain ⟨Ys, hYs⟩ : ∃ Ys, Ys = screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + z) (q 1 1) (1 - q 1 2 + z + ε)⁻¹ := ⟨_, rfl⟩
    rw [← hXs] at w1 w2 w3 ⊢
    rw [← hYs] at w2 w3 ⊢
    have conv : (Ys.2 - Xs.2) * (Ys.1 - 1) < (Ys.1 - Xs.1) * Ys.2 := by
      simp only [cr, Prod.fst_sub, Prod.snd_sub] at w3; linear_combination w3
    obtain ⟨a1, b2, s, M, V'⟩ := corner_velocities Xs Ys ⟪P, u⟫ ⟪Y, u⟫ ⟪Q, u⟫ ⟪X, u⟫ ⟪P, P⟫ ⟪P, Y⟫ ⟪P, Q⟫ ⟪P, X⟫ ⟪Q, P⟫ ⟪Q, Y⟫ ⟪Q, Q⟫ ⟪Q,
        X⟫ w1 w2 conv u2 u5 u3 u4 u1.ne'
    refine ⟨a1, b2, s, M, 1, V' _ _ _ _ _ ?_ ?_ ?_ ?_ ?_⟩
    · simp [vel]
    · rw [vel, ← hP]
    · rw [vel, ← hQ]
    · rw [vel, ← hY]
    · rw [vel, ← hX]
  · -- the end of the sweep
    have last : τ * (q 0 1 - q 1 1) = q 1 1 * (1 - q 0 2) - q 0 1 * (1 - q 1 2) := fin.resolve_right (by rw [inner_sub_left, sub_neg]; exact not_lt.2 high)
    obtain ⟨⟨a0, -, c0⟩, ⟨r0, -, e0⟩, -, -, -⟩ := H.pos
    obtain ⟨br, -, -⟩ := excess_signs H.toCap
    have g0 : 0 < 1 - q 1 2 + τ := by linarith
    have flatK : (q 0 1 - q 1 1) * (1 - q 1 2 + τ) = q 1 1 * (q 1 2 - q 0 2) := by linear_combination last
    have ec : 0 < q 1 2 - q 0 2 := pos_of_mul_pos_right (flatK ▸ mul_pos bd g0) d0.le
    have σ : 0 < q 1 0 - q 0 0 + (q 0 1 - q 1 1) / q 1 1 * (q 1 0 + τ) := by
      have e : (q 1 0 - q 0 0 + (q 0 1 - q 1 1) / q 1 1 * (q 1 0 + τ)) * q 1 1 = (q 0 1 * q 1 0 - q 0 0 * q 1 1) + (q 1 1 * (1 - q 0 2) - q 0 1 *
          (1 - q 1 2)) := by
        field_simp
        linear_combination last
      refine pos_of_mul_pos_left (e ▸ ?_) d0.le
      linarith
    have XY : X - Y = (-(q 1 0 - q 0 0 + (q 0 1 - q 1 1) / q 1 1 * (q 1 0 + τ))) • P + ((q 0 1 - q 1 1) / q 1 1) • (V + τ • W) := by
      rw [ux, XPQR, YPQR]
      match_scalars
      · field_simp; ring
      · field_simp
      · field_simp; linear_combination flatK
    obtain ⟨u, hu⟩ : ∃ u, u = V + τ • W := ⟨_, rfl⟩
    have Pu := Ppos τ τ0.le le_rfl
    have DYu := DY τ Pu high
    have PQu := m1.2.1
    have PXu := m1.2.2
    rw [← hu] at XY Pu DYu PQu PXu high
    have DXu : 0 < ⟪P, P⟫ * ⟪X, u⟫ - ⟪P, X⟫ * ⟪P, u⟫ := by
      have eX : X = Y + (-(q 1 0 - q 0 0 + (q 0 1 - q 1 1) / q 1 1 * (q 1 0 + τ))) • P + ((q 0 1 - q 1 1) / q 1 1) • u := by
        rw [add_assoc, ← XY]; abel
      have cs := real_inner_mul_inner_self_le P u
      have k := mul_nonneg (div_pos bd d0).le (sub_nonneg.2 cs)
      rw [eX]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      linear_combination DYu + k
    have gi : (1 - q 1 2 + τ) * (1 - q 1 2 + τ)⁻¹ = 1 := mul_inv_cancel₀ g0.ne'
    obtain ⟨w, hw⟩ : ∃ w, w = (1 - q 1 2 + τ)⁻¹ := ⟨_, rfl⟩
    rw [← hw] at gi
    have w0 : 0 < w := by rw [hw]; exact inv_pos.2 g0
    have x1 : 0 < (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + τ) (q 1 1) w).1 := add_pos a0 (mul_pos c0 (mul_pos (by linarith) w0))
    have flat : (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + τ) (q 1 1) w).2 = (screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + τ) (q 1 1) w).2 := by
      simp only [screenPt]; linear_combination w * flatK - (q 0 1 - q 1 1) * gi
    have x2 : 1 < (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + τ) (q 1 1) w).2 := by
      refine sub_pos.1 (pos_of_mul_pos_left (b := 1 - q 1 2 + τ) ?_ g0.le)
      have e : ((screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + τ) (q 1 1) w).2 - 1) * (1 - q 1 2 + τ) * (q 0 1 - q 1 1) =
          q 1 1 * (q 0 2 * (1 - q 1 1) - q 1 2 * (1 - q 0 1)) := by
        simp only [screenPt]; linear_combination (q 0 2 * q 1 1 * (q 0 1 - q 1 1)) * gi + (q 0 1 - 1) * flatK
      exact pos_of_mul_pos_left (e ▸ mul_pos d0 (sub_pos.2 S3)) bd.le
    have xy1 : (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + τ) (q 1 1) w).1 < (screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + τ) (q 1 1) w).1 := by
      have e : (screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + τ) (q 1 1) w).1 - (screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + τ) (q 1 1) w).1 =
          q 1 0 - q 0 0 + (q 0 1 - q 1 1) / q 1 1 * (q 1 0 + τ) := by
        have k : (q 0 1 - q 1 1) / q 1 1 = (q 1 2 - q 0 2) * w := by
          rw [div_eq_iff d0.ne']; linear_combination w * flatK - (q 0 1 - q 1 1) * gi
        simp only [screenPt, k]; ring
      exact sub_pos.1 (e ▸ σ)
    obtain ⟨th, ε0, M, V0⟩ := end_velocities (P := P) (Q := Q) (u := u) (A := X) (B := Y) x1 x2 flat xy1 Pu PQu PXu high DYu DXu
    -- the ten inequalities hold next to the end
    obtain ⟨Xf, hXf⟩ : ∃ F : ℝ × ℝ → ℝ × ℝ, F = fun p => screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + p.1) (q 1 1) (1 - q 1 2 + p.1 + p.2)⁻¹ := ⟨_, rfl⟩
    obtain ⟨Yf, hYf⟩ : ∃ F : ℝ × ℝ → ℝ × ℝ, F = fun p => screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + p.1) (q 1 1) (1 - q 1 2 + p.1 + p.2)⁻¹ := ⟨_, rfl⟩
    obtain ⟨U, hU⟩ : ∃ F : ℝ × ℝ → ℝ³, F = fun p => V + p.1 • W - p.2 • R := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ³ → ℝ × ℝ → ℝ × ℝ, v = fun B p => vel P Q (U p) (M * th) (-⟪P, P⟫) ⟪P, U p⟫ M ε0 B := ⟨_, rfl⟩
    have U0 : U (τ, 0) = u := by rw [hU, hu]; simp
    have X0 : Xf (τ, 0) = screenPt (q 0 0) (q 0 1) (q 0 2) (q 1 0 + τ) (q 1 1) w := by rw [hXf, hw]; simp
    have Y0 : Yf (τ, 0) = screenPt (q 1 0) (q 1 1) (q 1 2) (q 1 0 + τ) (q 1 1) w := by rw [hYf, hw]; simp
    have v0 : ∀ B, v B (τ, 0) = vel P Q u (M * th) (-⟪P, P⟫) ⟪P, u⟫ M ε0 B := fun B => by rw [hv]; simp only [U0]
    have cf : ContinuousAt (fun p : ℝ × ℝ => (1 - q 1 2 + p.1 + p.2)⁻¹) (τ, 0) :=
      ((continuousAt_const.add continuousAt_fst).add continuousAt_snd).inv₀ (by simpa using g0.ne')
    have cX1 : ContinuousAt (fun p => (Xf p).1) (τ, 0) := by rw [hXf]; unfold screenPt; fun_prop
    have cX2 : ContinuousAt (fun p => (Xf p).2) (τ, 0) := by rw [hXf]; unfold screenPt; fun_prop
    have cY1 : ContinuousAt (fun p => (Yf p).1) (τ, 0) := by rw [hYf]; unfold screenPt; fun_prop
    have cY2 : ContinuousAt (fun p => (Yf p).2) (τ, 0) := by rw [hYf]; unfold screenPt; fun_prop
    have cv1 : ∀ B, ContinuousAt (fun p => (v B p).1) (τ, 0) := fun B => by rw [hv, hU]; unfold vel; fun_prop
    have cv2 : ∀ B, ContinuousAt (fun p => (v B p).2) (τ, 0) := fun B => by rw [hv, hU]; unfold vel; fun_prop
    obtain ⟨⟨T2, T1⟩, ⟨P1, P2⟩, ⟨Y1, Y2⟩, ⟨X1, X2⟩, Q1, Q2⟩ := V0
    simp only [← v0, ← X0, ← Y0, cr, Prod.fst_sub, Prod.snd_sub] at T2 T1 P1 P2 Y1 Y2 X1 X2 Q1 Q2
    have pos : ∀ F : ℝ × ℝ → ℝ, ContinuousAt F (τ, 0) → 0 < F (τ, 0) → ∀ᶠ p in 𝓝 ((τ, 0) : ℝ × ℝ), 0 < F p := fun F hF k => hF.eventually_const_lt k
    have E : ∀ᶠ p in 𝓝 ((τ, 0) : ℝ × ℝ), Corners (Xf p) (Yf p) (v 0 p) (v P p) (v Q p) (v Y p) (v X p) := by
      unfold Corners
      simp only [cr, Prod.fst_sub, Prod.snd_sub]
      exact ((pos _ (cv2 0) T2).and (pos _ (cv1 0) T1)).and
        (((pos _ (((cY1.sub continuousAt_const).mul (cv2 P)).sub ((cY2.sub continuousAt_const).mul (cv1 P))) P1).and (pos _ (cv2 P) P2)).and
        (((pos _ (((cX1.sub cY1).mul (cv2 Y)).sub ((cX2.sub cY2).mul (cv1 Y))) Y1).and
          (pos _ (((cY1.sub continuousAt_const).mul (cv2 Y)).sub ((cY2.sub continuousAt_const).mul (cv1 Y))) Y2)).and
        (((pos _ (((continuousAt_const.sub cX1).mul (cv2 X)).sub ((continuousAt_const.sub cX2).mul (cv1 X))) X1).and
          (pos _ (((cX1.sub cY1).mul (cv2 X)).sub ((cX2.sub cY2).mul (cv1 X))) X2)).and
        ((pos _ (cv1 Q) Q1).and (pos _ (((continuousAt_const.sub cX1).mul (cv2 Q)).sub ((continuousAt_const.sub cX2).mul (cv1 Q))) Q2)))))
    have E' := E.curry_nhds
    have F1 : ∀ᶠ z in 𝓝[<] τ, ∀ᶠ ε in 𝓝 (0 : ℝ), Corners (Xf (z, ε)) (Yf (z, ε)) (v 0 (z, ε)) (v P (z, ε)) (v Q (z, ε)) (v Y (z, ε)) (v X (z, ε)) :=
      E'.filter_mono nhdsWithin_le_nhds
    have F2 : ∀ᶠ z in 𝓝[<] τ, z < τ := self_mem_nhdsWithin
    have F3 : ∀ᶠ z in 𝓝[<] τ, 0 < z := (eventually_gt_nhds τ0).filter_mono nhdsWithin_le_nhds
    obtain ⟨z, ⟨Ez, zτ⟩, z0⟩ := ((F1.and F2).and F3).exists
    refine at_view H hN hh h1 e1 b1 S1 S2 S3 z0.le (zK z zτ) hP hQ hR (ux z) (Gpos z z0.le zτ.le) (Hpos z z0.le zτ) ?_
    filter_upwards [Ez.filter_mono nhdsWithin_le_nhds] with ε k
    simp only [hXf, hYf, hv, hU] at k
    refine ⟨M * th, -⟪P, P⟫, ⟪P, V + z • W - ε • R⟫, M, ε0, ?_⟩
    rw [← hP, ← hQ, ← hY, ← hX]; exact k

/-- **The rows next to the side `P - R`** of the tip: `(P - X) · (P - R) > 0`, in the letters `L = P · P`, `K = R · R`, `u = -P · Q`, `v = -P · R`,
`w = -Q · R`,
and `m = l + t - 1` for the third row `(l, s, t)`. Why: `w` is at most `m K / s` by an altitude, and the inner face at `x 0`, `x 1`,
`x 5` bounds `(a + b - 1) m`. -/
theorem side_row {a b c s m L K u v w : ℝ} (a1 : a < 1) (b0 : 0 < b) (c0 : 0 < c) (L0 : 0 < L) (K0 : 0 < K) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (acute : 0 < L + v + u - w) (alt : s * w ≤ m * K) (s0 : 0 < s) (face : (a + b - 1) * m ≤ c * s) :
    0 < (1 - a) * (L + v) + b * (u - w) + c * (K + v) := by
  have A := mul_pos (sub_pos.2 a1) (add_pos_of_pos_of_nonneg L0 v0)
  have C := mul_pos c0 (add_pos_of_pos_of_nonneg K0 v0)
  rcases le_or_gt w u with h | h
  · have := mul_nonneg b0.le (sub_nonneg.2 h)
    linarith
  have B := mul_pos (sub_pos.2 a1) (show 0 < L + v - (w - u) by linarith)
  rcases le_or_gt (a + b - 1) 0 with k | k
  · have := mul_nonneg (neg_nonneg.2 k) (sub_pos.2 h).le
    linarith
  have e : (a + b - 1) * w ≤ c * K := by
    refine le_of_mul_le_mul_left ?_ s0
    have h1 := mul_le_mul_of_nonneg_left alt k.le
    have h2 := mul_le_mul_of_nonneg_right face K0.le
    linarith
  have := mul_le_mul_of_nonneg_left (show w - u ≤ w by linarith) k.le
  have := mul_nonneg c0.le v0
  linarith

/-- **The sweep from `x (3 + j) - x k` for one wrong sign.** `F`, `G`, `K` are the normals of the faces next to the tip with `x i`, `x j`, `x k`,
and `h` is the normal of the face `x 3`, `x 4`, `x 5`.
The solid is locally Rupert if `x (3 + j)` is higher than `x j` in the direction `V`, and either `x (3 + i)` is not higher than `x j`,
or the quotients of the rows are ordered. -/
theorem oneWrong (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4,
        5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (de : 1 ≤ q j j + q j k) (F G K h : ℝ³)
    (hF : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F) (hG : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) G)
    (hK : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) K) (hh : IsOuterNormal x {3, 4, 5} h)
    (Fj : 0 < ⟪F, ![x 0, x 1, x 2] j - x 6⟫) (Fk : 0 ≤ ⟪F, ![x 0, x 1, x 2] k - x 6⟫) (Gi : 0 ≤ ⟪G, ![x 0, x 1, x 2] i - x 6⟫)
    (Gk : 0 ≤ ⟪G, ![x 0, x 1, x 2] k - x 6⟫) (Kj : 0 < ⟪K, ![x 0, x 1, x 2] j - x 6⟫) (Ki : ⟪K, ![x 0, x 1, x 2] i - x 6⟫ < 0)
    (Hi : 0 ≤ ⟪h, ![x 0, x 1, x 2] i - x 6⟫) (V : ℝ³) (hV : V = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k)
    (two : ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j, V⟫ ≤ 0 ∨ (q i i + q i j - 1) / q i k ≤ (q j i + q j j - 1) / q j k)
    (YQ : 0 < ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] j, V⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have nine := nine_of_ten faces
  obtain ⟨t, f, g0, H0⟩ := exists_solid nine hq
  obtain ⟨G3, hG3⟩ : ∃ G3 : Fin 3 → ℝ³, G3 = fun l => if l = i then F else if l = j then G else K := ⟨_, rfl⟩
  have Gi3 : G3 i = F := by simp [hG3]
  have Gj3 : G3 j = G := by simp [hG3, hij.symm]
  have Gk3 : G3 k = K := by simp [hG3, hik.symm, hjk.symm]
  have hG3' : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G3 l) := by
    intro l
    have all3 : ∀ i j k l : Fin 3, i ≠ j → j ≠ k → i ≠ k → l = i ∨ l = j ∨ l = k := by decide
    have := all3 i j k l hij hjk hik
    rcases this with rfl | rfl | rfl
    · rw [Gi3]; exact hF
    · rw [Gj3]; exact hG
    · rw [Gk3]; exact hK
  obtain ⟨pos, H⟩ := normalize H0 hG3'
  have Hp := H.perm hij hjk hik
  have hhp := top_perm hh i j k hij hjk hik
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ³, n = fun l => (⟪G3 l, ![x 0, x 1, x 2] l - x 6⟫)⁻¹ • G3 l := ⟨_, rfl⟩
  have Hn : Solid x q t f n := by rw [hn]; exact H
  replace Hp := Hn.perm hij hjk hik
  have sc : ∀ l v, ⟪n l, v⟫ = (⟪G3 l, ![x 0, x 1, x 2] l - x 6⟫)⁻¹ * ⟪G3 l, v⟫ := fun l v => by rw [hn]; exact real_inner_smul_left _ _ _
  have npos : ∀ l, 0 < (⟪G3 l, ![x 0, x 1, x 2] l - x 6⟫)⁻¹ := fun l => inv_pos.2 (pos l)
  obtain ⟨P, hP⟩ : ∃ P, P = ![x 0, x 1, x 2] i - x 6 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ![x 0, x 1, x 2] j - x 6 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ![x 0, x 1, x 2] k - x 6 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ![x 3, x 4, x 5] i - x 6 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ![x 3, x 4, x 5] j - x 6 := ⟨_, rfl⟩
  -- the signs
  have nij : 0 < ⟪n i, Q⟫ := by rw [sc, Gi3, hQ]; exact mul_pos (Gi3 ▸ npos i) Fj
  have nik : 0 ≤ ⟪n i, R⟫ := by rw [sc, Gi3, hR]; exact mul_nonneg (Gi3 ▸ npos i).le Fk
  have nji : 0 ≤ ⟪n j, P⟫ := by rw [sc, Gj3, hP]; exact mul_nonneg (Gj3 ▸ npos j).le Gi
  have njk : 0 ≤ ⟪n j, R⟫ := by rw [sc, Gj3, hR]; exact mul_nonneg (Gj3 ▸ npos j).le Gk
  have nkj : 0 < ⟪n k, Q⟫ := by rw [sc, Gk3, hQ]; exact mul_pos (Gk3 ▸ npos k) Kj
  have nki : ⟪n k, P⟫ < 0 := by rw [sc, Gk3, hP]; exact mul_neg_of_pos_of_neg (Gk3 ▸ npos k) Ki
  -- the rows
  have re : 1 < q j i + q j k := by
    have : 1 < q j k + q j i := Cap.one (H.perm hjk hik.symm hij.symm).toCap (not_perm hjk hik.symm hij.symm hN)
    linarith only [this]
  have bc : 1 < q i j + q i k := Cap.one (H.perm hij hjk hik).toCap (not_perm hij hjk hik hN)
  obtain ⟨br, -, -⟩ := excess_signs Hp.toCap
  have ex := Hp.toCap.excess.2.1.2
  obtain ⟨⟨a0, b0, c0⟩, ⟨r0, d0, e0⟩, -, s0, -⟩ := Hp.pos
  change q i i * q j j < q i j * q j i at br
  change (q i i + q i j + q i k - 1) * q k k < q i k * (q k i + q k j + q k k - 1) at ex
  change 0 < q i i at a0
  change 0 < q i j at b0
  change 0 < q i k at c0
  change 0 < q j i at r0
  change 0 < q j j at d0
  change 0 < q j k at e0
  change 0 < q k j at s0
  have PQR : ∀ {a b c : ℝ} {m : ℝ³}, ⟪m, a • P + b • Q + c • R⟫ = a * ⟪m, P⟫ + b * ⟪m, Q⟫ + c * ⟪m, R⟫ := fun {a b c m} => comb m P Q R a b c
  have XPQR : X = q i i • P + q i j • Q + q i k • R := by rw [hX, hP, hQ, hR]; exact Hp.a0
  have YPQR : Y = q j i • P + q j j • Q + q j k • R := by rw [hY, hP, hQ, hR]; exact Hp.a1
  have NP : ⟪n i, P⟫ = 1 := by rw [hP]; exact Hp.ng0
  have NQ : ⟪n j, Q⟫ = 1 := by rw [hQ]; exact Hp.ng1
  have NR : ⟪n k, R⟫ = 1 := by rw [hR]; exact Hp.ng2
  have Xi : ⟪n i, X⟫ < 1 := by
    rw [hX]; exact (less Hp.g0 (i := 0) (j := 3) (by decide) (by decide)).trans_eq Hp.ng0
  have Xj : ⟪n j, X⟫ = 1 := by
    rw [hX]; exact (same Hp.g1 (i := 1) (j := 3) (by decide) (by decide)).trans Hp.ng1
  have Xk : ⟪n k, X⟫ = 1 := by
    rw [hX]; exact (same Hp.g2 (i := 2) (j := 3) (by decide) (by decide)).trans Hp.ng2
  have Yk : ⟪n k, Y⟫ = 1 := by
    rw [hY]; exact (same Hp.g2 (i := 2) (j := 4) (by decide) (by decide)).trans Hp.ng2
  have Yj : ⟪n j, Y⟫ < 1 := by
    rw [hY]; exact (less Hp.g1 (i := 1) (j := 4) (by decide) (by decide)).trans_eq Hp.ng1
  have nik1 : ⟪n j, R⟫ < 1 := by
    rw [hR]; exact (less Hp.g1 (i := 1) (j := 2) (by decide) (by decide)).trans_eq Hp.ng1
  have nkj1 : ⟪n k, Q⟫ < 1 := by
    rw [hQ]; exact (less Hp.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq Hp.ng2
  have h0Y : 0 < ⟪h, Y⟫ := by
    rw [hY, inner_sub_right]; exact sub_pos.2 ((hhp 4 (by decide) 6).2 (by decide))
  have h0X : ⟪h, X⟫ = ⟪h, Y⟫ := by
    rw [hX, hY]; exact same hhp (i := 4) (j := 3) (by decide) (by decide)
  have Xk' := Xk
  have Yk' := Yk
  have Xj' := Xj
  have Yj' := Yj
  have Xi' := Xi
  rw [XPQR, PQR, NR, mul_one] at Xk'
  rw [YPQR, PQR, NR, mul_one] at Yk'
  rw [XPQR, PQR, NQ, mul_one] at Xj'
  rw [YPQR, PQR, NQ, mul_one] at Yj'
  rw [XPQR, PQR, NP, mul_one] at Xi'
  have c1 : q i k < 1 := B i k hik
  have e1 : q j k < 1 := B j k hjk
  have b1 : q i j < 1 := B i j hij
  have r1 : q j i < 1 := B j i hij.symm
  have D0 : 0 < q i j * q j i - q i i * q j j := sub_pos.2 br
  have S2 : q i j * (1 - q j k) < q j j * (1 - q i k) := by
    have e : ⟪n k, P⟫ * (q i j * q j i - q i i * q j j) = q i j * (1 - q j k) - q j j * (1 - q i k) := by
      linear_combination q i j * Yk' - q j j * Xk'
    have := mul_neg_of_neg_of_pos nki D0
    linarith
  have S1 : q j j < q i j := by
    by_contra k0
    have k0 := not_lt.1 k0
    have h1 := mul_le_mul_of_nonneg_left Yj'.le b0.le
    have h2 : q j j * (q i i * ⟪n j, P⟫ + q i j + q i k * ⟪n j, R⟫) = q j j := by rw [Xj', mul_one]
    have h3 := mul_nonneg nji D0.le
    have h4 : q i j * q j j + q i j * q j k * ⟪n j, R⟫ + q j j - q i j < q j j * q i j + q j j * q i k * ⟪n j, R⟫ + q i j - q i j + q j j * 0 + 0 ∨
        0 < ⟪n j, R⟫ * (q j j * q i k - q i j * q j k) - (q j j - q i j) := by
      right
      have h5 : q i j * (q j i * ⟪n j, P⟫ + q j j + q j k * ⟪n j, R⟫) < q i j := by
        have := mul_lt_mul_of_pos_left Yj' b0; linarith
      linarith
    have h6 : 0 < ⟪n j, R⟫ * (q j j * q i k - q i j * q j k) - (q j j - q i j) := by
      have h5 : q i j * (q j i * ⟪n j, P⟫ + q j j + q j k * ⟪n j, R⟫) < q i j := by
        have := mul_lt_mul_of_pos_left Yj' b0; linarith
      linarith
    have h7 : 0 < q j j * q i k - q i j * q j k := by
      refine pos_of_mul_pos_right (a := ⟪n j, R⟫) ?_ njk
      linarith
    have h8 := mul_le_mul_of_nonneg_right nik1.le h7.le
    linarith
  have S3 : q j k * (1 - q i j) < q i k * (1 - q j j) := by
    by_contra k0
    have k0 := not_lt.1 k0
    have m : ⟪n k, Q⟫ * (q i j * q j i - q i i * q j j) = q j i * (1 - q i k) - q i i * (1 - q j k) := by
      linear_combination q j i * Xk' - q i i * Yk'
    have big : 0 < q j i * (q i j + q i k - 1) - q i i * (q j j + q j k - 1) := by
      have := mul_lt_mul_of_pos_right nkj1 D0
      linarith
    have d1 : q j j < 1 := lt_trans S1 b1
    have h5 : q j k * (q i i * ⟪n j, P⟫ + q i j + q i k * ⟪n j, R⟫) - q i k * (q j i * ⟪n j, P⟫ + q j j + q j k * ⟪n j, R⟫) > q j k - q i k := by
      have := mul_lt_mul_of_pos_left Yj' c0
      rw [Xj']; linarith
    have h6 : ⟪n j, P⟫ * (q i k * q j i - q i i * q j k) < 0 := by linarith
    have h7 : q i k * q j i - q i i * q j k < 0 := by
      by_contra k1
      exact absurd h6 (not_lt.2 (mul_nonneg nji (not_lt.1 k1)))
    have h8 : q j i * (1 - q i j) < q i i * (1 - q j j) := by linarith
    have al : 0 < q i j + q i k - 1 := by linarith
    have h9 := mul_lt_mul_of_pos_right h8 al
    have h10 : q j i * (q i j + q i k - 1) * (1 - q j j) ≤ q j i * (1 - q i j) * (q j j + q j k - 1) := by
      have := mul_le_mul_of_nonneg_left (show (q i j + q i k - 1) * (1 - q j j) ≤ (q j j + q j k - 1) * (1 - q i j) by linarith) r0.le
      linarith
    have h11 := mul_lt_mul_of_pos_right big (sub_pos.2 d1)
    have be : 0 < q j j + q j k - 1 := by
      by_contra k1
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 k1) (sub_pos.2 b1).le
      have := mul_pos al (sub_pos.2 d1)
      linarith
    have h12 := mul_lt_mul_of_pos_right h8 be
    linarith
  -- the end of the sweep
  have bd : 0 < q i j - q j j := sub_pos.2 S1
  have num : 0 < q j j * (1 - q i k) - q i j * (1 - q j k) := sub_pos.2 S2
  have ec : 0 < q j k - q i k := by
    have := mul_lt_mul_of_pos_right S1 (sub_pos.2 e1)
    refine pos_of_mul_pos_right (a := q j j) ?_ d0.le
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (q j j * (1 - q i k) - q i j * (1 - q j k)) / (q i j - q j j) := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; exact div_pos num bd
  have τe : τ * (q i j - q j j) = q j j * (1 - q i k) - q i j * (1 - q j k) := by rw [hτ, div_mul_cancel₀ _ bd.ne']
  have σ : 0 < q j i - q i i + (q i j - q j j) / q j j * (q j i + τ) := by
    have e : (q j i - q i i + (q i j - q j j) / q j j * (q j i + τ)) * q j j =
        (q i j * q j i - q i i * q j j) + (q j j * (1 - q i k) - q i j * (1 - q j k)) := by
      field_simp
      linear_combination τe
    refine pos_of_mul_pos_left (e ▸ ?_) d0.le
    linarith
  obtain ⟨W, hW⟩ : ∃ W, W = ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] k := ⟨_, rfl⟩
  have WP : W = P - R := by rw [hW, hP, hR, sub_sub_sub_cancel_right]
  have VY : V = Y - R := by rw [hV, hY, hR, sub_sub_sub_cancel_right]
  have XY : X - Y = (-(q j i - q i i + (q i j - q j j) / q j j * (q j i + τ))) • P + ((q i j - q j j) / q j j) • (V + τ • W) := by
    rw [VY, WP, XPQR, YPQR]
    match_scalars
    · field_simp; ring
    · field_simp
    · field_simp; linear_combination τe
  have η0 : 0 < (q i j - q j j) / q j j := div_pos bd d0
  have far : ∀ m : ℝ³, ⟪m, X⟫ - ⟪m, Y⟫ + (q j i - q i i + (q i j - q j j) / q j j * (q j i + τ)) * ⟪m, P⟫ = (q i j - q j j) / q j j * ⟪m, V + τ • W⟫ :=
      fun m => by
    rw [← inner_sub_right, XY, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have GV : 0 < ⟪n j, V⟫ := by
    rw [VY, inner_sub_right, YPQR, PQR, NQ, mul_one]
    have h1 := mul_nonneg r0.le nji
    have h2 := mul_nonneg (sub_pos.2 e1).le (sub_pos.2 nik1).le
    have h3 := mul_pos (sub_pos.2 e1) (sub_pos.2 nik1)
    linarith
  have GV1 : 0 < ⟪n j, V + τ • W⟫ := by
    refine pos_of_mul_pos_right (a := (q i j - q j j) / q j j) ?_ η0.le
    rw [← far, Xj]
    have := mul_nonneg σ.le nji
    linarith
  have HV1 : 0 ≤ ⟪h, V + τ • W⟫ := by
    refine nonneg_of_mul_nonneg_right (a := (q i j - q j j) / q j j) ?_ η0
    rw [← far, h0X, sub_self, zero_add]
    exact mul_nonneg σ.le (hP ▸ Hi)
  -- the heights
  have P0 : 0 < ⟪P, V⟫ := by
    rw [hP, hV]; exact heightAtADirectedCornerOfSolidThatIsNotLocallyRupert x q faces hq B hN k i j hik.symm hij hjk.symm
  have PQ : ⟪P, Q⟫ ≤ 0 := by rw [hP, hQ]; exact no_acute_perm hij hjk hik H hh hN B
  have PR : ⟪P, R⟫ ≤ 0 := by rw [hP, hR]; exact no_acute_perm hik hjk.symm hij H hh hN B
  have QR : ⟪Q, R⟫ ≤ 0 := by rw [hQ, hR]; exact no_acute_perm hjk hik.symm hij.symm H hh hN B
  have ne : ∀ l : Fin 3, ![x 0, x 1, x 2] l - x 6 ≠ 0 := fun l => by
    refine sub_ne_zero.2 ?_
    fin_cases l <;> exact H.injective.ne (by decide)
  have PP : 0 < ⟪P, P⟫ := by rw [hP]; exact real_inner_self_pos.2 (ne i)
  have RR : 0 < ⟪R, R⟫ := by rw [hR]; exact real_inner_self_pos.2 (ne k)
  have acute : 0 < ⟪P - Q, P - R⟫ := by
    have := (baseIsAcuteForCoordinatesBelowOne x q faces hq B hN i j k hij hjk hik).2
    have e : ∀ l m : Fin 3, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = (![x 0, x 1, x 2] l - x 6) - (![x 0, x 1, x 2] m - x 6) := fun _ _ => by abel
    rw [e, e, ← hP, ← hQ, ← hR, ← neg_sub P Q, ← neg_sub P R, inner_neg_neg] at this
    exact this
  have PQV : 0 < ⟪P - Q, V⟫ := by
    have side := piercingNumberAndSideForCoordinatesBelowOne x q (fun l => ∑ m, q l m - 1) (fun l => q l l / (∑ m, q l m - 1)) faces hq
      (fun _ => rfl) (fun _ => rfl) B hN j i hij.symm
    have Rj : ∑ m, q j m - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
    have Rj0 : 0 < q j i + q j j + q j k - 1 := by linarith
    have e : ∀ l m : Fin 3, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = (![x 0, x 1, x 2] l - x 6) - (![x 0, x 1, x 2] m - x 6) := fun _ _ => by abel
    rw [Rj, div_mul_eq_mul_div, div_le_iff₀ Rj0, ← real_inner_self_eq_norm_sq, e, e, ← hP, ← hQ] at side
    have eV : V = (q j i + q j j + q j k - 1) • P - q j j • (P - Q) + (1 - q j k) • (P - R) := by rw [VY, YPQR]; module
    have ePP : ⟪Q - P, Q - P⟫ = ⟪P - Q, P - Q⟫ := by rw [← neg_sub P Q, inner_neg_neg]
    rw [ePP] at side
    have k := mul_pos (sub_pos.2 e1) acute
    rw [eV, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm P (P - Q)]
    linarith
  have PY : 0 < ⟪P, P - Y⟫ := by
    rw [YPQR, inner_sub_right, PQR]
    have h1 := mul_pos (sub_pos.2 r1) PP
    have h2 := mul_nonpos_of_nonneg_of_nonpos d0.le PQ
    have h3 := mul_nonpos_of_nonneg_of_nonpos e0.le PR
    linarith
  have PW : 0 < ⟪P, P - R⟫ := by rw [inner_sub_right]; linarith
  have PXW : 0 < ⟪P - X, P - R⟫ := by
    have alt := row_altitude x q faces hq B hN k i j hik.symm hij hjk.symm (fun l => ![x 0, x 1, x 2] l - x 6) (fun _ => rfl) F hF Fk
      _ _ _ _ _ rfl rfl rfl rfl rfl
    simp only [← hP, ← hQ, ← hR] at alt
    obtain ⟨alt, D, -, -, v0, w0, u0⟩ := alt
    rw [real_inner_comm P R] at alt D v0
    have s0' : 0 < q k j := s0
    have al : 0 ≤ q k k + q k i - 1 := by
      refine nonneg_of_mul_nonneg_left (b := ⟪R, R⟫ * ⟪P, P⟫ - (-⟪P, R⟫) ^ 2) ?_ D
      have h1 := mul_nonneg (add_nonneg PP.le v0) w0
      have h2 := mul_nonneg (add_nonneg RR.le v0) u0
      have := mul_nonneg s0'.le (add_nonneg h1 h2)
      linarith
    have wK : q k j * -⟪Q, R⟫ ≤ (q k k + q k i - 1) * ⟪R, R⟫ := by
      have w0' : 0 ≤ -⟪Q, R⟫ := by linarith
      refine le_of_mul_le_mul_right (a := ⟪P, P⟫ + -⟪P, R⟫) ?_ (add_pos_of_pos_of_nonneg PP v0)
      have h1 := mul_nonneg al (add_nonneg (mul_nonneg RR.le v0) (sq_nonneg (-⟪P, R⟫)))
      have h2 := mul_nonneg s0'.le (mul_nonneg (add_nonneg RR.le v0) u0)
      rw [real_inner_comm Q R] at alt
      linarith
    have face : (q i i + q i j - 1) * (q k k + q k i - 1) ≤ q i k * q k j := by
      rcases le_or_gt (q i i + q i j - 1) 0 with k0 | k0
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg k0 al) (mul_nonneg c0.le s0'.le)
      have h1 := mul_le_mul_of_nonneg_left (show q k k + q k i - 1 ≤ q k k by linarith [B k i hik.symm]) k0.le
      have h2 := mul_lt_mul_of_pos_left (show q k i + q k j - 1 < q k j by linarith [B k i hik.symm]) c0
      linarith
    have a1 : q i i < 1 := by
      have h1 := mul_pos b0 nij
      have h2 := mul_nonneg c0.le nik
      linarith
    have acute' : 0 < ⟪P, P⟫ + -⟪P, R⟫ + -⟪P, Q⟫ - -⟪Q, R⟫ := by
      have := acute
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm P Q] at this
      linarith
    have key := side_row a1 b0 c0 PP RR (by linarith : 0 ≤ -⟪P, Q⟫) v0 acute' wK s0' face
    have e : ⟪P - X, P - R⟫ = (1 - q i i) * (⟪P, P⟫ + -⟪P, R⟫) + q i j * (-⟪P, Q⟫ - -⟪Q, R⟫) + q i k * (⟪R, R⟫ + -⟪P, R⟫) := by
      rw [XPQR]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_comm P Q, real_inner_comm P R]
      ring
    rw [e]; exact key
  have eXQ : ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j = X - Q := by rw [hX, hQ, sub_sub_sub_cancel_right]
  have eYQ : ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] j = Y - Q := by rw [hY, hQ, sub_sub_sub_cancel_right]
  have eYP : ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i = Y - P := by rw [hY, hP, sub_sub_sub_cancel_right]
  have ePY : ![x 0, x 1, x 2] i - ![x 3, x 4, x 5] j = P - Y := by rw [hY, hP, sub_sub_sub_cancel_right]
  rw [eXQ] at two
  rw [eYQ, inner_sub_left] at YQ
  by_cases S : ⟪X - Q, V⟫ ≤ 0
  swap
  · -- `x (3 + i)` is higher than `x j`: a directed corner
    have le := two.resolve_left S
    rw [div_le_div_iff₀ c0 e0] at le
    have S' := not_le.1 S
    rw [inner_sub_left] at S' PQV
    have XY' : ⟪X, V⟫ < ⟪Y, V⟫ := by
      have eA : q j k * (⟪Y, V⟫ - ⟪X, V⟫) - (q j k - q i k) * (⟪Y, V⟫ - ⟪Q, V⟫) =
          (q i k * q j i - q i i * q j k) * ⟪P, V⟫ - (q i k * (1 - q j j) - q j k * (1 - q i j)) * ⟪Q, V⟫ := by
        have e : q j k • (Y - X) - (q j k - q i k) • (Y - Q) =
            (q i k * q j i - q i i * q j k) • P - (q i k * (1 - q j j) - q j k * (1 - q i j)) • Q := by
          rw [XPQR, YPQR]; module
        have := congrArg (fun m => ⟪m, V⟫) e
        simpa only [inner_sub_left, real_inner_smul_left] using this
      have h1 := mul_nonneg (show 0 ≤ (q i k * q j i - q i i * q j k) - (q i k * (1 - q j j) - q j k * (1 - q i j)) by linarith) P0.le
      have h2 := mul_lt_mul_of_pos_left (show ⟪Q, V⟫ < ⟪P, V⟫ by linarith) (sub_pos.2 S3)
      have h3 := mul_pos ec YQ
      exact sub_pos.1 (pos_of_mul_pos_right (a := q j k) (by linarith) e0.le)
    refine hN (locallyRupertForAViewAtADirectedCorner x q faces hq B j k i hjk hij.symm hik.symm G hG V hV ?_ ?_ ?_)
    · have := GV
      rw [sc, Gj3] at this
      exact pos_of_mul_pos_right this (Gj3 ▸ npos j).le
    · rw [← hQ, ← hX]; linarith
    · rw [← hX, ← hY]; exact XY'
  rcases le_or_gt 0 ⟪Y - P, V⟫ with YP | YP
  · -- the sweep
    have PQW : 0 < ⟪P - Q, W⟫ := by rw [WP]; exact acute
    have PXV : 0 < ⟪P - X, V⟫ := by
      rw [inner_sub_left] at S PQV ⊢
      linarith
    have row : ∀ A : ℝ³, 0 < ⟪P - A, V⟫ → 0 < ⟪P - A, W⟫ → ⟪A, V⟫ < ⟪P, V⟫ ∧ ⟪A, V + τ • W⟫ < ⟪P, V + τ • W⟫ := fun A h1 h2 => by
      rw [inner_sub_left] at h1 h2
      have := mul_pos τ0 (sub_pos.2 h2)
      simp only [inner_add_right, real_inner_smul_right]
      exact ⟨by linarith, by linarith⟩
    have rq := row Q PQV PQW
    have rx := row X PXV (by rw [WP]; exact PXW)
    have P1 : 0 < ⟪P, V + τ • W⟫ := by
      rw [inner_add_right, real_inner_smul_right, WP]; exact add_pos P0 (mul_pos τ0 PW)
    have Hs : IsOuterNormal (perm x i j k) {3, 4, 5} ((⟪h, Y⟫)⁻¹ • h) := fun a ha b => by
      obtain ⟨eq, lt⟩ := hhp a ha b
      simp only [real_inner_smul_left]
      exact ⟨fun k => congrArg _ (eq k), fun k => mul_lt_mul_of_pos_left (lt k) (inv_pos.2 h0Y)⟩
    have h1 : ⟪(⟪h, Y⟫)⁻¹ • h, perm x i j k 4 - perm x i j k 6⟫ = 1 := by
      change ⟪(⟪h, Y⟫)⁻¹ • h, ![x 3, x 4, x 5] j - x 6⟫ = 1
      rw [← hY, real_inner_smul_left, inv_mul_cancel₀ h0Y.ne']
    refine not_perm hij hjk hik hN (sweep_solid Hp Hs h1 e1 b1 S1 S2 S3 (V := V) (W := W) hV hW τ0 τe.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inl τe))
    · exact GV
    · exact GV1
    · rw [real_inner_smul_left]; exact mul_nonneg (inv_pos.2 h0Y).le HV1
    · change 0 ≤ ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i, V⟫
      rw [eYP]; exact YP
    · change 0 < ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - ![x 3, x 4, x 5] j⟫
      rw [← hP, ePY]; exact PY
    · change 0 < ⟪![x 0, x 1, x 2] i - x 6, V⟫ ∧ ⟪![x 0, x 1, x 2] j - x 6, V⟫ < ⟪![x 0, x 1, x 2] i - x 6, V⟫ ∧
        ⟪![x 3, x 4, x 5] i - x 6, V⟫ < ⟪![x 0, x 1, x 2] i - x 6, V⟫
      rw [← hP, ← hQ, ← hX]; exact ⟨P0, rq.1, rx.1⟩
    · change 0 < ⟪![x 0, x 1, x 2] i - x 6, V + τ • W⟫ ∧ ⟪![x 0, x 1, x 2] j - x 6, V + τ • W⟫ < ⟪![x 0, x 1, x 2] i - x 6, V + τ • W⟫ ∧
        ⟪![x 3, x 4, x 5] i - x 6, V + τ • W⟫ < ⟪![x 0, x 1, x 2] i - x 6, V + τ • W⟫
      rw [← hP, ← hQ, ← hX]; exact ⟨P1, rq.2, rx.2⟩
  · -- the shear at `V`
    obtain ⟨m, hm⟩ : ∃ m : Fin 3 → Fin 3 → ℝ, m = fun l o => ⟪n l, ![x 0, x 1, x 2] o - x 6⟫ := ⟨_, rfl⟩
    have mone : ∀ l, m l l = 1 := fun l => by
      rw [hm]; fin_cases l
      exacts [Hn.ng0, Hn.ng1, Hn.ng2]
    have mrow : ∀ l o, o ≠ l → ∑ a, q o a * m l a = 1 := fun l o hlo => by
      have e : ∑ a, q o a * m l a = ⟪n l, ![x 3, x 4, x 5] o - x 6⟫ := by
        rw [hq o, inner_sum, hm]; simp only [real_inner_smul_right]
      rw [e]
      fin_cases l <;> fin_cases o
      all_goals first
        | exact absurd rfl hlo
        | exact (same Hn.g0 (i := 0) (j := 4) (by decide) (by decide)).trans Hn.ng0
        | exact (same Hn.g0 (i := 0) (j := 5) (by decide) (by decide)).trans Hn.ng0
        | exact (same Hn.g1 (i := 1) (j := 3) (by decide) (by decide)).trans Hn.ng1
        | exact (same Hn.g1 (i := 1) (j := 5) (by decide) (by decide)).trans Hn.ng1
        | exact (same Hn.g2 (i := 2) (j := 3) (by decide) (by decide)).trans Hn.ng2
        | exact (same Hn.g2 (i := 2) (j := 4) (by decide) (by decide)).trans Hn.ng2
    have mQ : ∀ l, m l j = ⟪n l, Q⟫ := fun l => by rw [hm, hQ]
    have mP : ∀ l, m l i = ⟪n l, P⟫ := fun l => by rw [hm, hP]
    have mR : ∀ l, m l k = ⟪n l, R⟫ := fun l => by rw [hm, hR]
    have row := quadrilateralRowsNextToTheTipOfSolidThatIsNotLocallyRupert x q m nine hq mone mrow hN j k i hjk hik.symm hij.symm
      (by rw [mQ]; exact nkj) (by rw [mQ]; exact nij) 0 (m i j) (Q - m i j • P) le_rfl (by rw [mQ]; exact nij.le)
      (by have := mul_neg_of_pos_of_neg nij nki; simp only [mQ, mP, sub_zero]; linarith) (by simp) (by rw [← hP, ← hQ, ← hR, zero_smul, sub_zero])
    rw [← hR, ← hY, mQ] at row
    have QV : 0 ≤ ⟪Q, V⟫ := by
      have k1 : ⟪V, Q - ⟪n i, Q⟫ • P⟫ = ⟪Y, Q - ⟪n i, Q⟫ • P⟫ - ⟪R, Q - ⟪n i, Q⟫ • P⟫ := by rw [VY, inner_sub_left]
      have k2 : ⟪V, Q - ⟪n i, Q⟫ • P⟫ = ⟪Q, V⟫ - ⟪n i, Q⟫ * ⟪P, V⟫ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_comm Q V, real_inner_comm P V]
      have := mul_nonneg nij.le P0.le
      linarith [row.2]
    rw [inner_sub_left] at S YP
    refine hN (shearInThePentagonForOneWrongSign x q nine hq i j k hij hjk hik c1 e1 de G K hG hK Ki V hV ?_ ?_ ?_ ?_ ?_)
    · have := GV
      rw [sc, Gj3] at this
      exact pos_of_mul_pos_right this (Gj3 ▸ npos j).le
    · rw [← hY, ← hP]; linarith
    · rw [← hY]; linarith
    · rw [← hQ, ← hY]; linarith
    · rw [← hX, ← hY]; linarith

/-! ## An example -/

/-- A solid for `oneWrong` with `i = 2`, `j = 1`, `k = 0`: the normal of the face with only `x 0` has a negative product with `p 2`. -/
noncomputable def sweepExample : Fin 7 → ℝ³ := ![!₂[14, 0, 0], !₂[-1, 19/2, 0], !₂[-1, -1, 11], !₂[-19/150, 4943/600, 3223/300], !₂[3527/300, 544/75,
    121/12], !₂[1019/100, 5183/600, 143/50], !₂[0, 0, 0]]

/-- The rows of `sweepExample`. -/
noncomputable def sweepExampleQ : Fin 3 → Fin 3 → ℝ := ![![13/100, 97/100, 293/300], ![29/30, 43/50, 11/12], ![61/75, 281/300, 13/50]]

theorem sweepExample_face0 : IsOuterNormal sweepExample {1, 2, 6} !₂[-1/14, -1/133, -3/418] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem sweepExample_face1 : IsOuterNormal sweepExample {0, 2, 6} !₂[0, -2/19, -2/209] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem sweepExample_face2 : IsOuterNormal sweepExample {0, 1, 6} !₂[0, 0, -1/11] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem sweepExample_face3 : IsOuterNormal sweepExample {1, 2, 3} !₂[-142/273, 262/5187, 131/2717] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem sweepExample_face4 : IsOuterNormal sweepExample {0, 2, 4} !₂[1/14, -1726/17157, 4759/53922] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem sweepExample_face5 : IsOuterNormal sweepExample {0, 1, 5} !₂[1/14, 15/133, -667/2717] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem sweepExample_face6 : IsOuterNormal sweepExample {0, 4, 5} !₂[1/14, 261831/7601083, -19301/2171738] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem sweepExample_face7 : IsOuterNormal sweepExample {1, 3, 5} !₂[139/27380, 27519/260110, 68737/5722420] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem sweepExample_face8 : IsOuterNormal sweepExample {2, 3, 4} !₂[1823/346864, 20239/9885624, 2845091/31069104] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem sweepExample_face9 : IsOuterNormal sweepExample {3, 4, 5} !₂[41490/4520999, 8529180/85898981, 2301210/134984113] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- The hypotheses of `oneWrong` are satisfied by `sweepExample`, with both alternatives: `x (3 + 2)` is lower than `x 1`, and the quotients are ordered. -/
theorem sweepExample_isLocallyRupert : IsLocallyRupert (Finset.univ.image sweepExample) ∧
    ⟪![sweepExample 3, sweepExample 4, sweepExample 5] 2 - ![sweepExample 0, sweepExample 1, sweepExample 2] 1,
      ![sweepExample 3, sweepExample 4, sweepExample 5] 1 - ![sweepExample 0, sweepExample 1, sweepExample 2] 0⟫ ≤ 0 ∧
    (sweepExampleQ 2 2 + sweepExampleQ 2 1 - 1) / sweepExampleQ 2 0 ≤ (sweepExampleQ 1 2 + sweepExampleQ 1 1 - 1) / sweepExampleQ 1 0 := by
  have faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4,
      5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal sweepExample s m := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, sweepExample_face0⟩, ⟨_, sweepExample_face1⟩, ⟨_, sweepExample_face2⟩, ⟨_, sweepExample_face3⟩, ⟨_, sweepExample_face4⟩, ⟨_,
        sweepExample_face5⟩, ⟨_, sweepExample_face6⟩, ⟨_, sweepExample_face7⟩, ⟨_, sweepExample_face8⟩, ⟨_, sweepExample_face9⟩]
  have hq : ∀ i, ![sweepExample 3, sweepExample 4, sweepExample 5] i - sweepExample 6 =
      ∑ j, sweepExampleQ i j • (![sweepExample 0, sweepExample 1, sweepExample 2] j - sweepExample 6) := fun i => by
    ext k
    fin_cases i <;> fin_cases k <;> simp [sweepExample, sweepExampleQ, Fin.sum_univ_three] <;> norm_num
  have B : ∀ i l : Fin 3, i ≠ l → sweepExampleQ i l < 1 := fun i l h => by
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [sweepExampleQ]; norm_num)
  have two : ⟪![sweepExample 3, sweepExample 4, sweepExample 5] 2 - ![sweepExample 0, sweepExample 1, sweepExample 2] 1,
      ![sweepExample 3, sweepExample 4, sweepExample 5] 1 - ![sweepExample 0, sweepExample 1, sweepExample 2] 0⟫ ≤ 0 := by
    simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have quot : (sweepExampleQ 2 2 + sweepExampleQ 2 1 - 1) / sweepExampleQ 2 0 ≤ (sweepExampleQ 1 2 + sweepExampleQ 1 1 - 1) / sweepExampleQ 1 0 := by
    simp [sweepExampleQ]; norm_num
  refine ⟨?_, two, quot⟩
  refine oneWrong sweepExample sweepExampleQ faces hq B 2 1 0 (by decide) (by decide) (by decide) (by simp [sweepExampleQ]; norm_num)
    !₂[1823/346864, 20239/9885624, 2845091/31069104] !₂[139/27380, 27519/260110, 68737/5722420]
    !₂[1/14, 261831/7601083, -19301/2171738] !₂[41490/4520999, 8529180/85898981, 2301210/134984113]
    sweepExample_face8 sweepExample_face7 sweepExample_face6 sweepExample_face9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ rfl (Or.inl two) ?_
  all_goals simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end MinimalityExtra.SweepInThePentagon
