module

public import MinimalityExtra.BipyramidWithAPositivePolynomialAtAnApexEdge
public import MinimalityExtra.BipyramidWithTwoHeightTestsAtAShortEdge
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# A bipyramid over a pentagon: two outlines and the short edge at the same metric

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`, `o = C - D`.

- `shortRow`: two rows of `ShortHeights.shortEdgeRows` and three comparisons of lengths as one inequality.
- `no_point`: the quadratic test at the short edge excludes every point of that inequality.
- `signs`, `slope`: what the third and the fifth inequality of the full system say about `v`.

The criterion with these rows is in `BipyramidWithTwoRowsAtAFaceView`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace OutlinesAndShortEdge

open StoppedWall (Ring ring_rows apices_v)
open SweepThroughAFace (Core view continuous_view small limit)
open BipyramidOutlineRows (faces back)
open FlatOutlines (rowsAPCQ rowsAtTheRim rowU)
open PolynomialAtAnApexEdge (rowsAtTheSecondView excess)
open Minimality.TricappedViews (on off off')

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R p : ℝ}

/-- The two rows as one inequality: `t = b s`, `v = b S - t`. -/
theorem shortRow {X S M Y P b m s R p : ℝ} (b0 : 0 < b) (s0 : 0 < s) (R0 : 0 < R) (p0 : 0 < p) (sR : b * s ≤ R) (YM : Y ≤ M) (MS : M ≤ S * X)
    (r2 : 0 ≤ (P + p * b * M - (R + p * (b * s)) * X) - b * (M + p * b * Y - (R + p * (b * s)) * S) + m * (X + p * b * S - (R + p * (b * s))))
    (r3 : 0 ≤ b * (M + p * b * Y - (R + p * (b * s)) * S) - b * s / R * (P + p * b * M - (R + p * (b * s)) * X)) :
    b * s * m * (R - p * (b * S - b * s) - X) ≤ (R - b * s) * (b * s + (b * S - b * s)) * ((1 + p * b) * X - (R + p * (b * s))) := by
  obtain ⟨A, hA⟩ : ∃ A, A = P + p * b * M - (R + p * (b * s)) * X := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = b * (M + p * b * Y - (R + p * (b * s)) * S) := ⟨_, rfl⟩
  rw [← hA, ← hF] at r2 r3
  have t0 : 0 < b * s := mul_pos b0 s0
  have h1 : b * s * A ≤ R * F := by
    have h := mul_nonneg R0.le r3
    have e : R * (F - b * s / R * A) = R * F - b * s * A := by field_simp
    linarith
  have h2 : -(b * s * m * (X + p * b * S - (R + p * (b * s)))) ≤ (R - b * s) * F := by
    have := mul_nonneg t0.le r2
    linarith
  have h3 : F ≤ b * S * ((1 + p * b) * X - (R + p * (b * s))) := by
    have pb : 0 < p * b := mul_pos p0 b0
    have h4 := mul_le_mul_of_nonneg_left YM pb.le
    have h5 := mul_le_mul_of_nonneg_left MS (show 0 ≤ 1 + p * b by linarith)
    have h6 : M + p * b * Y - (R + p * (b * s)) * S ≤ S * ((1 + p * b) * X - (R + p * (b * s))) := by linarith
    rw [hF, mul_assoc b S]
    exact mul_le_mul_of_nonneg_left h6 b0.le
  have h7 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 sR)
  rw [add_sub_cancel]
  linarith

/-- The quadratic test at `v` excludes every `X` with `beta X ≤ n - v` which satisfies the inequality of the two rows. -/
theorem no_point {X b m t R p beta n v : ℝ} (b0 : 0 < b) (m0 : 0 < m) (t0 : 0 < t) (tR : t ≤ R) (p0 : 0 < p) (v0 : 0 ≤ v) (beta0 : 0 < beta) (au : beta * X ≤ n - v)
    (row : t * m * (R - p * v - X) ≤ (R - t) * (t + v) * ((1 + p * b) * X - (R + p * t)))
    (test : (R - t) * (t + v) * ((1 + p * b) * (n - v) - beta * (R + p * t)) < t * m * (beta * (R - p * v) - (n - v))) : False := by
  have K : 0 ≤ (R - t) * (t + v) * (1 + p * b) + t * m :=
    add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 tR) (by linarith)) (by linarith [mul_pos p0 b0])) (mul_pos t0 m0).le
  have h1 := mul_le_mul_of_nonneg_right au K
  have h2 := mul_le_mul_of_nonneg_left row beta0.le
  linarith

/-- The point of the view has `beta X ≤ n - v`. -/
theorem below {X l beta n v : ℝ} (beta0 : 0 < beta) (l0 : 0 ≤ l) (vn : v < n) (h : X * (beta + l) = (1 - l) * (n - v)) : beta * X ≤ n - v := by
  rcases le_or_gt 0 X with X0 | X0
  · have h1 := mul_nonneg l0 X0
    have h2 := mul_nonneg l0 (sub_pos.2 vn).le
    linarith
  · have := mul_neg_of_pos_of_neg beta0 X0
    linarith

/-- The quadratic test on the whole interval gives the condition of the theorem with two outlines. -/
theorem of_quadratic {a b m s1 s0 R p l v X : ℝ} (a1 : 1 < a) (b0 : 0 < b) (m0 : 0 < m) (s10 : 0 < s1) (sR : b * s1 ≤ R) (p0 : 0 < p)
    (test : ∀ v : ℝ, 0 ≤ v → v ≤ b * (s0 - s1) → (R - b * s1) * (b * s1 + v) * ((1 + p * b) * (m - b * s1 - v) - (a - 1) * (R + p * (b * s1))) <
      b * s1 * m * ((a - 1) * (R - p * v) - (m - b * s1 - v)))
    (l0 : 0 ≤ l) (v0 : 0 ≤ v) (vz : v ≤ b * (s0 - s1)) (vn : v < m - b * s1) (hx : X * (a - 1 + l) = (1 - l) * (m - b * s1 - v))
    (row : b * s1 * m * (R - p * v - X) ≤ (R - b * s1) * (b * s1 + v) * ((1 + p * b) * X - (R + p * (b * s1)))) : False :=
  no_point b0 m0 (mul_pos b0 s10) sR p0 v0 (sub_pos.2 a1) (below (sub_pos.2 a1) l0 vn hx) row (test v v0 vz)

/-- The short edge for one solid. -/
theorem quadratic (W : Core x U V a b m i d f J c k s1 R) (er : p * (b * (1 - i)) = d) (s10 : 0 < s1) (n0 : b * s1 < m) (sR : b * s1 ≤ R) (km : J * m < k) (Jc : 1 ≤ J + c)
    (bJ : 1 ≤ b * J + c) (fd : (1 - i) * (1 - c - k) < J * (f - d)) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1)
    (test : ∀ v : ℝ, 0 ≤ v → v ≤ b * (s0 - s1) → (R - b * s1) * (b * s1 + v) * ((1 + p * b) * (m - b * s1 - v) - (a - 1) * (R + p * (b * s1))) <
      b * s1 * m * ((a - 1) * (R - p * v) - (m - b * s1 - v))) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨-, b0, m0, -, -, -, -, Δ⟩ := W.toRing.pos
  have d0 := W.d0
  have i1 : i < 1 := W.iJ.trans W.J1
  have p0 : 0 < p := pos_of_mul_pos_left (er.symm ▸ d0) (mul_pos b0 (sub_pos.2 i1)).le
  obtain ⟨R1, an, -⟩ := W.values
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 fun h => Δ (by rw [h]; simp [det3])
  have q : ∀ v : ℝ, ∃ z : ℝ, v = z * ⟪x 6 - x 3, x 6 - x 3⟫ := fun v => ⟨_, (div_mul_cancel₀ v G0.ne').symm⟩
  obtain ⟨X, hX⟩ := q ⟪x 5 - x 3, x 6 - x 3⟫
  obtain ⟨S, hS⟩ := q ⟪x 4 - x 3, x 6 - x 3⟫
  obtain ⟨M, hM⟩ := q ⟪x 5 - x 3, x 4 - x 3⟫
  obtain ⟨Y, hY⟩ := q ⟪x 4 - x 3, x 4 - x 3⟫
  obtain ⟨P, hP⟩ := q ⟪x 5 - x 3, x 5 - x 3⟫
  obtain ⟨-, -, au, -, sS, Ss, YM, MS, -, -⟩ := ShortHeights.lengths W s10 n0 sR km Jc bJ fd hA hH hL hX hS hM hY hP
  obtain ⟨r2, r3, -⟩ := ShortHeights.shortEdgeRows W er s10 n0 sR km Jc bJ fd hL hX hS hM hY hP
  have row := shortRow b0 s10 (one_pos.trans R1) p0 sR YM MS r2 r3
  have v0 : 0 ≤ b * S - b * s1 := sub_nonneg.2 (mul_le_mul_of_nonneg_left sS b0.le)
  have vz : b * S - b * s1 ≤ b * (s0 - s1) := by
    have := mul_le_mul_of_nonneg_left Ss b0.le
    linarith
  exact no_point b0 m0 (mul_pos b0 s10) sR p0 v0 ((sub_pos.2 n0).trans an) (by linarith) row (test _ v0 vz)

/-- The signs of the letters. -/
theorem signs {ell ep : ℝ} (W : Ring x U V a b m i d f J c k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s1)
    (K : 0 < b * (1 - i) - d * (a - 1)) (hl : ell * (c + k - 1) = (b - m) * J) (er : p * (b * (1 - i)) = d) (ck : 1 < c + k) (mb : m ≤ b)
    (uR : R * ell + b * s1 < m)
    (hep : ep * b = c * (a - 1 - m) - b * (J + k - 1)) (ep1 : 0 < ep) : 1 < a ∧ 0 < b ∧ 0 < m ∧ 1 < R ∧ 0 ≤ ell ∧ 0 < p := by
  obtain ⟨-, b0, m0, -, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans W.J1
  have ell0 : 0 ≤ ell := nonneg_of_mul_nonneg_left (hl ▸ mul_nonneg (sub_nonneg.2 mb) J0.le) (by linarith)
  have C : SweepThroughAFace.Core x U V a b m i d f J c k s1 R := ShortHeights.core W es hR (by linarith) (by
    have := mul_pos ep1 b0
    linarith)
  obtain ⟨R1, an, -⟩ := C.values
  have n0 : b * s1 < m := by
    have := mul_nonneg (one_pos.trans R1).le ell0
    linarith
  exact ⟨by linarith, b0, m0, R1, ell0, pos_of_mul_pos_left (er.symm ▸ C.d0) (mul_pos b0 (sub_pos.2 i1)).le⟩

/-- The third and the fifth inequality give a lower bound for `v`. -/
theorem slope {a t ell R q sig l n v : ℝ} (a0 : 0 < a) (t0 : 0 < t) (ell0 : 0 ≤ ell) (R0 : 0 < R) (q0 : 0 ≤ q) (s1 : sig < 1) (v0 : 0 ≤ v)
    (h3 : (1 + ell) * (1 - l) * (n - v) ≤ a * ell * (1 + q - sig))
    (h5 : t * a * (1 + q - sig) ≤ (1 + ell) * R * (t + v) * (1 - l)) : t * (n - v) ≤ R * ell * (t + v) := by
  have Q : 0 < 1 + q - sig := by linarith
  have e1 : 0 < 1 + ell := by linarith
  have L : 0 < 1 - l := pos_of_mul_pos_right ((mul_pos (mul_pos t0 a0) Q).trans_le h5) (mul_nonneg (mul_nonneg e1.le R0.le) (add_nonneg t0.le v0))
  have h1 := mul_le_mul_of_nonneg_left h3 (mul_pos t0 a0).le
  have h2 := mul_le_mul_of_nonneg_left h5 (mul_nonneg a0.le ell0)
  refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos a0 e1) L)
  linarith

end OutlinesAndShortEdge

open OutlinesAndShortEdge in
theorem bipyNegativeQuadraticAtShortEdgeLocally : BipyNegativeQuadraticAtShortEdgeLocally := by
  intro x U V a b m i d f J c k s1 R H s0 p u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hm hA hB c0 d0 iJ J1 es hR hH1 hH2 er s10 n0 sR km Jc bJ K last fd test A
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨u0, u1, u2, u3, u4, v0, v1, v2, v3, v4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact quadratic (ShortHeights.core (W.map A) es hR K last) er s10 n0 sR km Jc bJ fd hH1 hH2 test

end MinimalityExtra
