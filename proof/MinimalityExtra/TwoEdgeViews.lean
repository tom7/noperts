module

public import MinimalityExtra
public import MinimalityExtra.ThreeWalls
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# A bipyramid, seen along the edges `15` and `46`

Proof of `BipyramidWithTwoEdgeViewsLocally`. The views are `TwoWalls.view x r`, as in `TwoWalls.lean`.

- `acute_real`, `no_top_real`, `five_real`: The inequalities, for numbers. `heights`: The heights in the view along `46`, for vectors in any inner product space.
- `Room`: The exact inequality for the case that `1` is a top. `room_of_le`: The simple inequality is enough.
- `Solid`: The hypotheses. `Solid.map`: They do not change under a linear bijection.
- `Solid.signs`: The signs that follow. For example, `045` is visible in the view `v`, and `4` is closer to the face `125` than `6`.
- `row_after`, `Solid.row_w`, `Solid.row_01`: The comparisons of heights from the quadrilateral outlines. `six_left`: The position of `6` along the edge `15`.
- `unimodal_15`, `unimodal_46`: Unimodal in the two views.
- `Solid.finish`: The theorem with the exact inequality.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoEdgeViews

open Minimality.TricappedViews (on off off')
open Minimality.SideWall (Edge Low cycle4 cycle5)
open Minimality (det3_expand)
open PlaneThroughTwoEdges (Bip left outer_of)
open TwoWalls (view inner_view near rows outline4 outline_a edge_53 edge_36 orient coordinates neg_side neg_side' same)
open EdgeViewOfABipyramid (adjoint_inner)
open AnglesOfABipyramid (bip_of cross_inner)
open WallsInTheOtherOrder (Walls)
open ThreeWalls (turns not_both)

variable {x : Fin 7 → ℝ³} {s : ℝ} {U V : Fin 5 → ℝ³} {v w : ℝ³} {a b p q m j e f α γ k σ r : ℝ}

/-! ### The inequalities for numbers -/

/-- The angle at `4` between `0` and `6` is acute. The edge `15` has the length `1`.
Example: `p = 1`, `h = 1 / 10`, `ρ = J = 9 / 10`, `F = 1`, `z = y = 1 / 2`, `cc = cp = pp = 1 / 4`. -/
theorem acute_real {h ρ F J cc cp pp z y : ℝ} (p0 : 0 < p) (h0 : 0 < h) (hρ : h + ρ = 1) (ρ0 : 0 < ρ) (hF : ρ < F) (J0 : 0 < J) (J1 : J ≤ 1) (size : (1 - J) * (p + 2) ≤ ρ ^ 2)
    (z0 : 0 < z) (z1 : z < 1) (y0 : 0 ≤ y) (yz : y ≤ z) (c1 : z ^ 2 ≤ cc) (c2 : cc ≤ cp) (angle : pp ≤ p * cp - (p * z - y) * y) :
    (h * cc + F * z - cp) - (h * cp + F * y - pp) < J * (h * (h * cc + F * z - cp) + F * (h * z + F - y) - (h * cp + F * y - pp)) := by
  obtain rfl : h = 1 - ρ := by linarith
  have F0 : 0 < F := ρ0.trans hF
  have sq : 0 < (F - ρ * z) ^ 2 := pow_pos (by linarith [mul_pos ρ0 (sub_pos.2 z1)]) 2
  obtain ⟨E, rfl⟩ : ∃ E, J = 1 - E := ⟨1 - J, by ring⟩
  have E0 : 0 ≤ E := by linarith
  have size' : E * p + 2 * E ≤ ρ ^ 2 := by linarith
  have ρ1 : ρ < 1 := by linarith
  have ρρ : ρ ^ 2 ≤ ρ := by linarith [mul_pos ρ0 (sub_pos.2 ρ1)]
  have Ep := mul_nonneg E0 p0.le
  have Eh := mul_nonneg E0 h0.le
  have k1 : 0 ≤ (ρ - E * (p - 2 * (1 - ρ))) * (cp - cc) := mul_nonneg (by linarith) (sub_nonneg.2 c2)
  have k2 : 0 ≤ (ρ ^ 2 - E * (p - 2 * (1 - ρ) + (1 - ρ) ^ 2)) * (cc - z ^ 2) := by
    refine mul_nonneg ?_ (sub_nonneg.2 c1)
    linarith [mul_nonneg Eh ρ0.le]
  have k3 := mul_nonneg E0 (sub_nonneg.2 angle)
  have k4 : 0 ≤ (z - y) * ((1 - 2 * E) * F - E * (p - 1) * z + E * y) := by
    refine mul_nonneg (sub_nonneg.2 yz) ?_
    have i1 : 0 ≤ (1 - 2 * E) * (F - ρ) := mul_nonneg (by linarith) (by linarith)
    have i2 := mul_nonneg E0 (sub_pos.2 ρ1).le
    linarith [mul_nonneg Ep (sub_pos.2 z1).le, mul_nonneg E0 z0.le, mul_nonneg E0 y0]
  have k5 := mul_pos J0 sq
  linarith

/-- If `1` is at least as high as `0` and `2` in the view along `46`, then the inequality `size` is false. The edge `15` has the length `1`.
The other hypotheses are possible: `p = 2`, `e = 1 / 10`, `j = F = m = z = cc = 1 / 2`, `y = 0`, `c = -1 / 2`, `cp = 2`, `pp = 4`. -/
theorem no_top_real {F c cc cp pp z y : ℝ} (p0 : 0 < p) (e0 : 0 < e) (j0 : 0 < j) (c1 : cc ≤ z) (hc : m - p * z + y = c)
    (angle : pp ≤ p * cp - (p * z - y) * y)
    (h0 : p * e * cc + F * z - (j + e) * cp ≤ 0) (h2 : (p * e * cp + F * y - (j + e) * pp) - p * (p * e * cc + F * z - (j + e) * cp) + m * (p * e * z + F - (j + e) * y) ≤ 0)
    (size : p ^ 2 * j * e * (z * (1 - z)) < ((j + e) * c + p * e * z) * (p * e * z + F - (j + e) * y)) : False := by
  subst hc
  have J0 : 0 < j + e := by linarith
  have pe := mul_pos p0 e0
  have k1 : ((j + e) * (m - p * z + y) + p * e * z) * (p * e * z + F - (j + e) * y) ≤ p ^ 2 * j * e * (cc - z ^ 2) := by
    have i1 := mul_le_mul_of_nonneg_left h2 J0.le
    have i2 := mul_le_mul_of_nonneg_left angle (mul_nonneg J0.le J0.le)
    have i3 := mul_le_mul_of_nonneg_left h0 pe.le
    linarith
  have k2 := mul_le_mul_of_nonneg_left c1 (mul_pos (mul_pos (pow_pos p0 2) j0) e0).le
  linarith

/-- `6` and `5` in the view along `46`: If `2` is at least as high as `1` and `3`, then `5` is not higher than `1`.
Example: `α = k = σ = l6 = l2 = 1`, `γ = l5 = 0`. -/
theorem five_real {l5 l6 l2 : ℝ} (α0 : 0 < α) (k0 : 0 < k) (σ0 : 0 < σ) (h : (1 - γ) * σ ≤ α) (h2 : 0 ≤ l2) (h23 : α * l6 + γ * l2 + k * l5 ≤ l2) (hw : 0 ≤ σ * l6 - l2) : l5 ≤ 0 := by
  have l60 : 0 ≤ l6 := by
    by_contra! g
    linarith [mul_neg_of_pos_of_neg σ0 g]
  by_contra! g
  have k1 := mul_pos k0 g
  rcases le_total γ 1 with c | c
  · linarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.2 c), mul_le_mul_of_nonneg_right h l60]
  · linarith [mul_nonneg (sub_nonneg.2 c) h2, mul_nonneg α0.le l60]

/-! ### The inequalities for vectors -/

/-- The heights in the view `L`. `C`, `P`, `E`, `g` are the positions of `0`, `6`, `2`, `5` relative to `1`, and `L` is the position of `4` relative to `6`. The view `E - c • g` is perpendicular to the edge. -/
theorem heights {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {C P E g L : Y} {c : ℝ} (g0 : g ≠ 0) (C0 : C ≠ 0) (Cg : C ≠ g)
    (hP : P = p • C + q • E - m • g) (hL : L = f • g - j • P - (e * q) • E) (p0 : 0 < p) (j0 : 0 < j) (e0 : 0 < e) (J1 : j + e ≤ 1) (K0 : 0 < j - (p - 1) * e) (hF : j - (p - 1) * e < f - e * m)
    (perp : ⟪E - c • g, g⟫ = 0) (angle : q * ⟪E - c • g, P⟫ ≤ 0) (x0 : 0 ≤ ⟪P, g⟫) (low : ⟪P, g⟫ ≤ ⟪C, g⟫) (ball : 0 ≤ ⟪C, g - C⟫) (row : 0 ≤ ⟪C, P - C⟫) :
    0 < ⟪L, g⟫ ∧
    ((1 - (j + e)) * (p + 2) * (j + e) ^ 2 ≤ (j - (p - 1) * e) ^ 2 → ⟪L, C⟫ < ⟪L, P + L⟫) ∧
    ((∀ z, 0 < z → z < 1 → 0 ≤ m - q * c - (p - 1) * z → m - q * c - (p - 1) * z ≤ z →
      p ^ 2 * j * e * (z * (1 - z)) < ((j + e) * (q * c) + p * e * z) * ((j + e) * (m - q * c - (p - 1) * z) + (f - e * m) - (j - (p - 1) * e) * z)) →
      0 < ⟪L, C⟫ ∨ 0 < q * ⟪L, E⟫) := by
  have G0 := real_inner_self_pos.2 g0
  obtain ⟨i, i0, iG⟩ : ∃ i : ℝ, 0 < i ∧ i * ⟪g, g⟫ = 1 := ⟨⟪g, g⟫⁻¹, inv_pos.2 G0, inv_mul_cancel₀ G0.ne'⟩
  have J0 : 0 < j + e := by linarith
  have pe := mul_pos p0 e0
  have PC := real_inner_comm C P
  have gC := real_inner_comm C g
  have gP := real_inner_comm P g
  have hE : q • E = P - p • C + m • g := by rw [hP]; module
  have eE : ∀ y, q * ⟪y, E⟫ = ⟪y, P⟫ - p * ⟪y, C⟫ + m * ⟪y, g⟫ := fun y => by
    rw [← real_inner_smul_right, hE, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have hL' : L = (p * e) • C + (f - e * m) • g - (j + e) • P := by
    rw [hL, mul_smul e, hE]; module
  have eL : ∀ y, ⟪L, y⟫ = p * e * ⟪C, y⟫ + (f - e * m) * ⟪g, y⟫ - (j + e) * ⟪P, y⟫ := fun y => by
    rw [hL', inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have eg := eE g
  have eP := eE P
  rw [gC, gP] at eg
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm] at perp angle
  rw [gP] at angle
  rw [inner_sub_right] at ball row
  -- the numbers
  obtain ⟨cc, hcc⟩ : ∃ y, y = i * ⟪C, C⟫ := ⟨_, rfl⟩
  obtain ⟨cp, hcp⟩ : ∃ y, y = i * ⟪C, P⟫ := ⟨_, rfl⟩
  obtain ⟨pp, hpp⟩ : ∃ y, y = i * ⟪P, P⟫ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ y, y = i * ⟪C, g⟫ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = i * ⟪P, g⟫ := ⟨_, rfl⟩
  have cc0 : 0 < cc := by rw [hcc]; exact mul_pos i0 (real_inner_self_pos.2 C0)
  have n1 : cc ≤ z := by linarith [mul_nonneg i0.le ball]
  have n2 : cc ≤ cp := by linarith [mul_nonneg i0.le row]
  have n3 : 0 ≤ y := by rw [hy]; exact mul_nonneg i0.le x0
  have n4 : y ≤ z := by rw [hy, hz]; exact mul_le_mul_of_nonneg_left low i0.le
  have n5 : z ^ 2 ≤ cc := by
    have h := mul_nonneg i0.le (real_inner_self_nonneg (x := C - z • g))
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, gC] at h
    have h' : z ^ 2 * (i * ⟪g, g⟫) = z ^ 2 := by rw [iG, mul_one]
    have h'' : z * z = z * (i * ⟪C, g⟫) := by rw [← hz]
    linarith
  have n6 : z < 1 := by
    have h := mul_pos i0 (real_inner_self_pos.2 (sub_ne_zero.2 Cg))
    simp only [inner_sub_left, inner_sub_right, gC] at h
    linarith
  have z0 : 0 < z := cc0.trans_le n1
  have n7 : m - p * z + y = q * c := by
    have h : i * (q * (⟪g, E⟫ - c * ⟪g, g⟫)) = 0 := by rw [perp]; ring
    have h' : q * c * (i * ⟪g, g⟫) = q * c := by rw [iG, mul_one]
    have h'' : m * (i * ⟪g, g⟫) = m := by rw [iG, mul_one]
    linear_combination h - i * eg + h' - h'' - p * hz + hy
  have n8 : pp ≤ p * cp - (p * z - y) * y := by
    have h := mul_nonneg i0.le (neg_nonneg.2 angle)
    have h' : (m - p * z + y) * y = q * c * (i * ⟪P, g⟫) := by rw [n7, ← hy]
    have h'' := congrArg (fun y => i * y) eP
    simp only [PC] at h''
    have h3 : i * -(q * (⟪P, E⟫ - c * ⟪P, g⟫)) = -(pp - p * cp + m * y) + q * c * (i * ⟪P, g⟫) := by
      rw [hpp, hcp, hy]; linear_combination -h''
    linarith
  have LC : i * ⟪L, C⟫ = p * e * cc + (f - e * m) * z - (j + e) * cp := by rw [eL, gC, PC, hcc, hz, hcp]; ring
  have LP : i * ⟪L, P⟫ = p * e * cp + (f - e * m) * y - (j + e) * pp := by rw [eL, gP, hpp, hy, hcp]; ring
  have Lg : i * ⟪L, g⟫ = p * e * z + (f - e * m) - (j + e) * y := by rw [eL, hz, hy]; linear_combination (f - e * m) * iG
  have LL : i * ⟪L, L⟫ = p * e * (i * ⟪L, C⟫) + (f - e * m) * (i * ⟪L, g⟫) - (j + e) * (i * ⟪L, P⟫) := by
    rw [eL L, real_inner_comm L C, real_inner_comm L g, real_inner_comm L P]; ring
  have Y0 : 0 < p * e * z + (f - e * m) - (j + e) * y := by
    linarith [mul_nonneg J0.le (sub_nonneg.2 n4), mul_pos K0 (sub_pos.2 n6)]
  refine ⟨pos_of_mul_pos_right (Lg ▸ Y0) i0.le, fun size => ?_, fun size => ?_⟩
  · have t1 : p * e = (j + e) * (p * e / (j + e)) := by field_simp
    have t2 : f - e * m = (j + e) * ((f - e * m) / (j + e)) := by field_simp
    have h := acute_real (h := p * e / (j + e)) (ρ := (j - (p - 1) * e) / (j + e)) (F := (f - e * m) / (j + e)) (J := j + e) p0 (div_pos pe J0)
      (by rw [← add_div, div_eq_one_iff_eq J0.ne']; ring) (div_pos K0 J0) (div_lt_div_of_pos_right hF J0) J0 J1
      (by rw [div_pow, le_div_iff₀ (pow_pos J0 2)]; exact size) z0 n6 n3 n4 n5 n2 n8
    have h' := mul_lt_mul_of_pos_left h J0
    refine lt_of_mul_lt_mul_left (a := i) ?_ i0.le
    rw [inner_add_right, mul_add, LL, LC, LP, Lg, t1, t2]
    linarith
  · by_contra! hh
    obtain ⟨h1, h2⟩ := hh
    have k1 := mul_nonpos_of_nonneg_of_nonpos i0.le h1
    have k2 := mul_nonpos_of_nonneg_of_nonpos i0.le h2
    rw [LC] at k1
    rw [eE L] at k2
    have e1 : m - q * c - (p - 1) * z = z - y := by linarith
    have g := size z z0 n6 (by linarith) (by linarith)
    rw [e1] at g
    refine no_top_real (F := f - e * m) (c := q * c) p0 e0 j0 n1 n7 n8 k1 ?_ (lt_of_lt_of_eq g ?_)
    · rw [← LC, ← LP, ← Lg]; linarith
    · ring

/-! ### The hypotheses -/

/-- The inequality for the case that `1` is at least as high as `0` and `2` in the view along `46`. -/
def Room (a b p q m j e f : ℝ) : Prop := ∀ t z, a ≤ t → t ≤ b → 0 < z → z < 1 → 0 ≤ m - q * (1 - t) - (p - 1) * z → m - q * (1 - t) - (p - 1) * z ≤ z →
  p ^ 2 * j * e * (z * (1 - z)) < ((j + e) * (q * (1 - t)) + p * e * z) * ((j + e) * (m - q * (1 - t) - (p - 1) * z) + (f - e * m) - (j - (p - 1) * e) * z)

/-- The simple inequality is enough. Example: `p = q = 2`, `b = 0`, `j = 1 / 2`, `e = 1 / 10`, `f = 1`, `m = 1`. -/
theorem room_of_le (p0 : 0 < p) (q0 : 0 < q) (j0 : 0 < j) (e0 : 0 < e) (hb : b < 1) (K0 : 0 < j - (p - 1) * e) (hF : j - (p - 1) * e < f - e * m) (h : p * (p - 1) * e ≤ q * (1 - b) * (j - (p - 1) * e)) : Room a b p q m j e f := by
  intro t z _ tb z0 z1 y0 _
  have J0 : 0 < j + e := by linarith
  have pe := mul_pos p0 e0
  have b1 := sub_pos.2 hb
  have s0 : q * (1 - b) ≤ q * (1 - t) := mul_le_mul_of_nonneg_left (by linarith) q0.le
  have X0 : 0 < (j + e) * (q * (1 - b)) + p * e * z := add_pos (mul_pos J0 (mul_pos q0 b1)) (mul_pos pe z0)
  set y := m - q * (1 - t) - (p - 1) * z
  have k1 : (j - (p - 1) * e) * (1 - z) < (j + e) * y + (f - e * m) - (j - (p - 1) * e) * z := by linarith [mul_nonneg J0.le y0]
  have k2 : p ^ 2 * j * e * z ≤ ((j + e) * (q * (1 - b)) + p * e * z) * (j - (p - 1) * e) := by
    have i1 : 0 ≤ (j + e) * (q * (1 - b) * (j - (p - 1) * e) - p * (p - 1) * e) * z := mul_nonneg (mul_nonneg J0.le (sub_nonneg.2 h)) z0.le
    have i2 : 0 ≤ (j + e) * (q * (1 - b)) * (j - (p - 1) * e) * (1 - z) := mul_nonneg (mul_nonneg (mul_nonneg J0.le (mul_pos q0 b1).le) K0.le) (sub_pos.2 z1).le
    linarith
  have k3 := mul_le_mul_of_nonneg_right k2 (sub_pos.2 z1).le
  have k4 := mul_lt_mul_of_pos_left k1 X0
  have k5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s0 J0.le) ((mul_pos K0 (sub_pos.2 z1)).trans k1).le
  linarith

/-- The hypotheses. The numbers are coordinates of `6`, `4` and `3`. -/
structure Solid (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b p q m j e f α γ k σ : ℝ) : Prop where
  W : Walls x U V a b
  h0 : 0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0)
  u2 : ⟪U 2, x 0 - x 1⟫ < 0
  v2 : ⟪V 2, x 0 - x 1⟫ < 0
  u3 : 0 ≤ ⟪U 3, x 0 - x 1⟫
  z2 : 0 < ⟪U 2, x 4 - x 6⟫
  e6 : x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) - m • (x 5 - x 1)
  e4 : x 4 - x 6 = f • (x 5 - x 1) - j • (x 6 - x 1) - (e * q) • (x 2 - x 1)
  e3 : x 3 - x 1 = α • (x 6 - x 1) + γ • (x 2 - x 1) + k • (x 5 - x 1)
  w3 : ⟪V 3, σ • (x 6 - x 1) - (x 2 - x 1)⟫ = 0
  w0 : 0 < ⟪U 0, σ • (x 6 - x 1) - (x 2 - x 1)⟫
  K0 : 0 < j - (p - 1) * e
  hα : (1 - γ) * σ ≤ α
  acute : (1 - (j + e)) * (p + 2) * (j + e) ^ 2 ≤ (j - (p - 1) * e) ^ 2

theorem Solid.map (S : Solid x U V a b p q m j e f α γ k σ) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Solid (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) a b p q m j e f α γ k σ := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ p q r, det3 (A p) (A q) (A r) = c * det3 p q r := ⟨_, PairOfOutlines.det3_map (A : ℝ³ →ₗ[ℝ] ℝ³)⟩
  have c0 : c ≠ 0 := by
    rintro rfl
    have := hc (A.symm !₂[1, 0, 0]) (A.symm !₂[0, 1, 0]) (A.symm !₂[0, 0, 1])
    simp [det3] at this
  exact { W := S.W.map A
          h0 := by simp only [← map_sub, hc]; exact lt_of_lt_of_eq (mul_pos (mul_self_pos.2 c0) S.h0) (by ring)
          u2 := by rw [← map_sub, adjoint_inner]; exact S.u2
          v2 := by rw [← map_sub, adjoint_inner]; exact S.v2
          u3 := by rw [← map_sub, adjoint_inner]; exact S.u3
          z2 := by rw [← map_sub, adjoint_inner]; exact S.z2
          e6 := by simp only [← map_sub, ← map_smul, ← map_add]; rw [← S.e6]
          e4 := by simp only [← map_sub, ← map_smul]; rw [← S.e4]
          e3 := by simp only [← map_sub, ← map_smul, ← map_add]; rw [← S.e3]
          w3 := by simp only [← map_sub, ← map_smul, adjoint_inner]; exact S.w3
          w0 := by simp only [← map_sub, ← map_smul, adjoint_inner]; exact S.w0
          K0 := S.K0, hα := S.hα, acute := S.acute }

/-! ### Signs -/

/-- The plane of `0`, `5`, `6`. -/
theorem turn_30 (H : Bip x s 5 6 U V) (h : 0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0)) : 0 < s * det3 (x 3 - x 5) (x 0 - x 5) (x 6 - x 5) := by
  have e : ∀ i, det3 (x i - x 0) (x 5 - x 0) (x 6 - x 0) = -det3 (x i - x 5) (x 0 - x 5) (x 6 - x 5) := fun i => by simp only [det3, PiLp.sub_apply]; ring
  rw [e, e, neg_mul_neg] at h
  have h1 := (turns H).1
  have : 0 < (s * det3 (x 1 - x 5) (x 0 - x 5) (x 6 - x 5)) * (s * det3 (x 3 - x 5) (x 0 - x 5) (x 6 - x 5)) := by
    linarith [mul_pos (mul_self_pos.2 H.s0) h]
  exact pos_of_mul_pos_right this h1.le

/-- The plane of `1`, `5`, `6` has `2` and `3` on the same side. -/
theorem side_156 (H : Bip x s 5 6 U V) (h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0)
    (h0 : 0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0)) : 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
  obtain ⟨t0, t2, t3, t4⟩ := turns H
  have t1 := orient H
  have t30 := turn_30 H h0
  have t41 : s * det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 := by
    have : (s * det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5)) * (s * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)) < 0 := by
      linarith [mul_neg_of_pos_of_neg (mul_self_pos.2 H.s0) h4]
    exact neg_of_mul_neg_left this t1.le
  have t31 : 0 < s * det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) := by
    have e : (s * det3 (x 0 - x 5) (x 4 - x 5) (x 6 - x 5)) * (s * det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5)) =
        (s * det3 (x 1 - x 5) (x 0 - x 5) (x 6 - x 5)) * (s * det3 (x 4 - x 5) (x 3 - x 5) (x 6 - x 5)) - (s * det3 (x 3 - x 5) (x 0 - x 5) (x 6 - x 5)) * (s * det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5)) := by
      simp only [det3, PiLp.sub_apply]; ring
    refine pos_of_mul_pos_right (a := s * det3 (x 0 - x 5) (x 4 - x 5) (x 6 - x 5)) ?_ t4.le
    rw [e]
    linarith [mul_pos t0 t3, mul_neg_of_pos_of_neg t30 t41]
  refine pos_of_mul_pos_right (a := s * s) ?_ (mul_self_nonneg s)
  linarith [mul_pos t31 t1]

/-- The signs that follow from the hypotheses. In the proof, `P3`, `g3`, `E3` are about the normal `V 3`, and `P4`, `g4`, `E4` are about `V 4`. -/
structure Signs (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (b p q m j e f α γ k σ : ℝ) : Prop where
  p0 : 0 < p
  q0 : 0 < q
  e0 : 0 < e
  α0 : 0 < α
  k0 : 0 < k
  σ0 : 0 < σ
  σ1 : σ < 1 - b
  hF : j - (p - 1) * e < f - e * m
  v4 : ⟪V 4, x 1 - x 5⟫ < 0
  j0 : 0 < j
  J1 : j + e ≤ 1
  far : 1 - α < j
  u4 : 0 < ⟪U 4, σ • (x 6 - x 1) - (x 2 - x 1)⟫
  w4 : 0 < ⟪V 4, σ • (x 6 - x 1) - (x 2 - x 1)⟫
  turn : 0 < γ * j + (1 - α) * (e * q)
  plane : j * k = (1 - α) * f - (γ * j + (1 - α) * (e * q)) * (1 - b)

theorem Solid.signs (S : Solid x U V a b p q m j e f α γ k σ) (H : Bip x s 5 6 U V) : Signs x U V b p q m j e f α γ k σ := by
  have W := S.W
  have ex : ∀ n : ℝ³, ⟪n, x 6 - x 1⟫ = p * ⟪n, x 0 - x 1⟫ + q * ⟪n, x 2 - x 1⟫ - m * ⟪n, x 5 - x 1⟫ := fun n => by
    conv_lhs => rw [S.e6]
    simp only [inner_add_right, inner_sub_right (𝕜 := ℝ) n (_ + _), real_inner_smul_right]
  have ex4 : ∀ n : ℝ³, ⟪n, x 4 - x 6⟫ = f * ⟪n, x 5 - x 1⟫ - j * ⟪n, x 6 - x 1⟫ - e * q * ⟪n, x 2 - x 1⟫ := fun n => by
    conv_lhs => rw [S.e4]
    simp only [inner_sub_right (𝕜 := ℝ) n (_ - _), inner_sub_right (𝕜 := ℝ) n (_ • _), real_inner_smul_right]
  have ex3 : ∀ n : ℝ³, ⟪n, x 3 - x 1⟫ = α * ⟪n, x 6 - x 1⟫ + γ * ⟪n, x 2 - x 1⟫ + k * ⟪n, x 5 - x 1⟫ := fun n => by
    conv_lhs => rw [S.e3]
    simp only [inner_add_right, real_inner_smul_right]
  have sp : ∀ (n : ℝ³) (i l : Fin 7), ⟪n, x i - x l⟫ = ⟪n, x i - x 1⟫ - ⟪n, x l - x 1⟫ := fun n i l => by simp only [inner_sub_right]; ring
  have p0 : 0 < p := by
    have h := ex (U 1)
    rw [on W.a1 2 1, on W.a1 5 1] at h
    exact pos_of_mul_neg_left (b := ⟪U 1, x 0 - x 1⟫) (by linarith [off W.a1 6 1]) (off W.a1 0 1).le
  have q0 : 0 < q := by
    have h := ex (U 0)
    rw [on W.a0 0 1, on W.a0 5 1] at h
    exact pos_of_mul_neg_left (b := ⟪U 0, x 2 - x 1⟫) (by linarith [off W.a0 6 1]) (off W.a0 2 1).le
  have e0 : 0 < e := by
    have hc : ∀ i, x 4 i - x 6 i = f * (x 5 i - x 1 i) - j * (x 6 i - x 1 i) - e * q * (x 2 i - x 1 i) := fun i => by
      simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun y : ℝ³ => y i) S.e4
    have hd : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) = -(e * q) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
      have h4 : ∀ i, x 4 i = x 6 i + (f * (x 5 i - x 1 i) - j * (x 6 i - x 1 i) - e * q * (x 2 i - x 1 i)) := fun i => by linarith [hc i]
      simp only [det3, PiLp.sub_apply, h4]; ring
    have h := W.h4
    rw [hd] at h
    have : 0 < (e * q) * (det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)) := by linarith
    exact pos_of_mul_pos_left (pos_of_mul_pos_left this (mul_self_nonneg _)) q0.le
  have α0 : 0 < α := by
    have h := ex3 (U 1)
    rw [on W.a1 2 1, on W.a1 5 1] at h
    exact pos_of_mul_neg_left (b := ⟪U 1, x 6 - x 1⟫) (by linarith [off W.a1 3 1]) (off W.a1 6 1).le
  have k0 : 0 < k := by
    have h := ex3 (V 1)
    rw [on W.b1 2 1, on W.b1 6 1] at h
    exact pos_of_mul_neg_left (b := ⟪V 1, x 5 - x 1⟫) (by linarith [off W.b1 3 1]) (off W.b1 5 1).le
  have b1 : 0 < 1 - b := sub_pos.2 W.hb
  -- the plane of `346`
  have g3 : 0 < ⟪V 3, x 5 - x 1⟫ := by rw [← neg_sub, inner_neg_right]; linarith [W.v3_neg]
  have E3 : ⟪V 3, x 2 - x 1⟫ = (1 - b) * ⟪V 3, x 5 - x 1⟫ := by
    have h := W.v3b
    rw [inner_view, sp _ 1 5, sp _ 2 5, sub_self, inner_zero_right] at h
    linarith
  have P3 : ⟪V 3, x 5 - x 1⟫ < ⟪V 3, x 6 - x 1⟫ := by linarith [off W.b3 5 6, sp (V 3) 5 6]
  have hs := S.w3
  rw [inner_sub_right, real_inner_smul_right, E3] at hs
  have σ0 : 0 < σ := pos_of_mul_pos_left (b := ⟪V 3, x 6 - x 1⟫) (by linarith [mul_pos b1 g3]) (g3.trans P3).le
  have σ1 : σ < 1 - b := by
    refine lt_of_mul_lt_mul_right (a := ⟪V 3, x 5 - x 1⟫) ?_ g3.le
    linarith [mul_pos σ0 (sub_pos.2 P3)]
  have B3 := ex4 (V 3)
  rw [on W.b3 4 6, E3] at B3
  have C3 := ex (V 3)
  rw [E3] at C3
  have F3 : (j - (p - 1) * e) * ⟪V 3, x 6 - x 1⟫ < (f - e * m) * ⟪V 3, x 5 - x 1⟫ := by
    have h : ⟪V 3, x 0 - x 1⟫ < ⟪V 3, x 6 - x 1⟫ := by linarith [off W.b3 0 6, sp (V 3) 0 6]
    have h' : e * ⟪V 3, x 6 - x 1⟫ = e * (p * ⟪V 3, x 0 - x 1⟫ + q * ((1 - b) * ⟪V 3, x 5 - x 1⟫) - m * ⟪V 3, x 5 - x 1⟫) := by rw [← C3]
    linarith [mul_pos (mul_pos e0 p0) (sub_pos.2 h)]
  have hF : j - (p - 1) * e < f - e * m := by
    refine lt_of_mul_lt_mul_right (a := ⟪V 3, x 5 - x 1⟫) ?_ g3.le
    linarith [mul_pos S.K0 (sub_pos.2 P3)]
  have F0 := S.K0.trans hF
  -- the plane of `046`
  have P4 : 0 < ⟪V 4, x 6 - x 1⟫ := off' W.b4 6 1
  have B4 := ex4 (V 4)
  rw [on W.b4 4 6] at B4
  have C4 := ex (V 4)
  have C4' : ⟪V 4, x 0 - x 1⟫ = ⟪V 4, x 6 - x 1⟫ := by linarith [on W.b4 0 6, sp (V 4) 0 6]
  rw [C4'] at C4
  have F4 : (j - (p - 1) * e) * ⟪V 4, x 6 - x 1⟫ = (f - e * m) * ⟪V 4, x 5 - x 1⟫ := by linear_combination B4 + e * C4
  have g4 : 0 < ⟪V 4, x 5 - x 1⟫ := pos_of_mul_pos_right (a := f - e * m) (by rw [← F4]; exact mul_pos S.K0 P4) F0.le
  have E4 : ⟪V 4, x 2 - x 1⟫ < (1 - b) * ⟪V 4, x 5 - x 1⟫ := by
    have h := W.v4 H
    rw [inner_view, sp _ 1 5, sp _ 2 5, sub_self, inner_zero_right] at h
    linarith
  have j0 : 0 < j := by
    have h : 0 < ⟪V 4, x 6 - x 1⟫ * ⟪V 3, x 5 - x 1⟫ - ⟪V 3, x 6 - x 1⟫ * ⟪V 4, x 5 - x 1⟫ := by
      refine pos_of_mul_pos_right (a := j - (p - 1) * e) ?_ S.K0.le
      have h1 := mul_pos g4 (sub_pos.2 F3)
      have h2 : (j - (p - 1) * e) * ⟪V 4, x 6 - x 1⟫ * ⟪V 3, x 5 - x 1⟫ = (f - e * m) * ⟪V 4, x 5 - x 1⟫ * ⟪V 3, x 5 - x 1⟫ := by rw [F4]
      linarith
    refine pos_of_mul_pos_left (b := ⟪V 4, x 6 - x 1⟫ * ⟪V 3, x 5 - x 1⟫ - ⟪V 3, x 6 - x 1⟫ * ⟪V 4, x 5 - x 1⟫) (lt_of_lt_of_eq (mul_pos (mul_pos (mul_pos e0 q0) g3) (sub_pos.2 E4)) ?_) h.le
    linear_combination ⟪V 4, x 5 - x 1⟫ * B3 - ⟪V 3, x 5 - x 1⟫ * B4
  have J1 : j + e ≤ 1 := by
    have h := off W.a0 4 1
    have h1 := ex (U 0)
    have h2 := ex4 (U 0)
    have h3 := off W.a0 6 1
    rw [on W.a0 0 1, on W.a0 5 1] at h1
    rw [on W.a0 5 1, sp] at h2
    refine le_of_lt (sub_pos.1 (pos_of_mul_neg_left (b := ⟪U 0, x 6 - x 1⟫) (lt_of_eq_of_lt ?_ h) h3.le))
    linear_combination -h2 - e * h1
  have far : 1 - α < j := by
    obtain ⟨p', q', c', -, c0, h⟩ := W.direction_34 H
    have h1 : ⟪U 1, x 3 - x 4⟫ < 0 := by
      rw [h]; simp only [inner_add_right, real_inner_smul_right, on W.a1 2 5, on W.a1 1 5]
      linarith [mul_neg_of_pos_of_neg c0 (off W.a1 6 5)]
    have h2 := ex4 (U 1)
    rw [on W.a1 2 1, on W.a1 5 1, sp] at h2
    rw [sp, ex3, on W.a1 2 1, on W.a1 5 1] at h1
    refine sub_pos.1 (pos_of_mul_neg_left (b := ⟪U 1, x 6 - x 1⟫) ?_ (off W.a1 6 1).le)
    linarith
  -- the point `3`
  have A3 := ex3 (V 3)
  have A3' : ⟪V 3, x 3 - x 1⟫ = ⟪V 3, x 6 - x 1⟫ := by linarith [on W.b3 3 6, sp (V 3) 3 6]
  rw [A3', E3] at A3
  have plane : j * k = (1 - α) * f - (γ * j + (1 - α) * (e * q)) * (1 - b) := by
    refine mul_right_cancel₀ g3.ne' ?_
    linear_combination (1 - α) * B3 - j * A3
  have turn : 0 < γ * j + (1 - α) * (e * q) := by
    have h := off W.b4 3 6
    rw [sp, ex3] at h
    refine pos_of_mul_neg_left (b := ⟪V 4, x 2 - x 1⟫ - (1 - b) * ⟪V 4, x 5 - x 1⟫) ?_ (sub_neg.2 E4).le
    have h' := mul_neg_of_pos_of_neg j0 h
    refine lt_of_eq_of_lt ?_ h'
    linear_combination (1 - α) * B4 - ⟪V 4, x 5 - x 1⟫ * plane
  -- the view in the planes of `126` and `346`
  have N0 : 0 < j + σ * (e * q) := add_pos j0 (mul_pos σ0 (mul_pos e0 q0))
  have plane' : (j + σ * (e * q)) * k = (1 - α - σ * γ) * f := by
    have h : σ * f = (j + σ * (e * q)) * (1 - b) := by
      refine mul_right_cancel₀ g3.ne' ?_
      linear_combination -σ * B3 + j * hs
    refine mul_left_cancel₀ j0.ne' ?_
    linear_combination (j + σ * (e * q)) * plane + (γ * j + (1 - α) * (e * q)) * h
  have ew : ∀ n : ℝ³, (j + σ * (e * q)) * ⟪n, x 3 - x 6⟫ + (γ * j + (1 - α) * (e * q)) * ⟪n, σ • (x 6 - x 1) - (x 2 - x 1)⟫ = (1 - α - σ * γ) * ⟪n, x 4 - x 6⟫ := fun n => by
    rw [sp n 3 6, ex3, ex4, inner_sub_right n (σ • _), real_inner_smul_right]
    linear_combination ⟪n, x 5 - x 1⟫ * plane'
  have c0 : 0 < 1 - α - σ * γ := by
    have h := ew (V 1)
    rw [inner_sub_right (V 1) (σ • _), real_inner_smul_right, on W.b1 6 1, on W.b1 2 1] at h
    exact pos_of_mul_neg_left (b := ⟪V 1, x 4 - x 6⟫) (by linarith [mul_neg_of_pos_of_neg N0 (off W.b1 3 6)]) (off W.b1 4 6).le
  have u4 : 0 < ⟪U 4, σ • (x 6 - x 1) - (x 2 - x 1)⟫ := by
    have w0 := S.w0
    set w := σ • (x 6 - x 1) - (x 2 - x 1)
    obtain ⟨n, hn⟩ : ∃ n : ℝ³, ∀ y, det3 y (x 5 - x 0) (x 6 - x 0) = ⟪n, y⟫ :=
      ⟨!₂[det3 !₂[1, 0, 0] (x 5 - x 0) (x 6 - x 0), det3 !₂[0, 1, 0] (x 5 - x 0) (x 6 - x 0), det3 !₂[0, 0, 1] (x 5 - x 0) (x 6 - x 0)], fun y => by
        simp [det3, PiLp.inner_apply, Fin.sum_univ_three]; ring⟩
    have e5 : ∀ i, det3 (x i - x 0) (x 5 - x 0) (x 6 - x 0) = -det3 (x i - x 5) (x 0 - x 5) (x 6 - x 5) := fun i => by simp only [det3, PiLp.sub_apply]; ring
    have n4 : 0 < s * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := lt_of_lt_of_eq (turns H).2.2.2 (by simp only [det3, PiLp.sub_apply]; ring)
    have n3 : s * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0) < 0 := by rw [e5]; linarith [turn_30 H S.h0]
    have n6 : det3 (x 6 - x 0) (x 5 - x 0) (x 6 - x 0) = 0 := by simp only [det3, PiLp.sub_apply]; ring
    have o : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := by
      intro h; rw [h, mul_zero] at n4; exact lt_irrefl _ n4
    have nw : 0 < s * det3 w (x 5 - x 0) (x 6 - x 0) := by
      have h := ew n
      have h3 : ⟪n, x 3 - x 6⟫ = det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0) - 0 := by rw [← n6, hn, hn, ← inner_sub_right]; congr 1; abel
      have h4 : ⟪n, x 4 - x 6⟫ = det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) - 0 := by rw [← n6, hn, hn, ← inner_sub_right]; congr 1; abel
      rw [h3, h4, ← hn] at h
      refine pos_of_mul_pos_right (a := γ * j + (1 - α) * (e * q)) ?_ turn.le
      have h5 : (γ * j + (1 - α) * (e * q)) * (s * det3 w (x 5 - x 0) (x 6 - x 0)) = (1 - α - σ * γ) * (s * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)) - (j + σ * (e * q)) * (s * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0)) := by
        linear_combination s * h
      rw [h5]; linarith [mul_pos c0 n4, mul_neg_of_pos_of_neg N0 n3]
    have hw := coordinates o w
    have β0 : 0 < det3 w (x 5 - x 0) (x 6 - x 0) / det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
      rw [← mul_div_mul_left _ _ H.s0]; exact div_pos nw n4
    set β := det3 w (x 5 - x 0) (x 6 - x 0) / det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)
    set τ := det3 (x 4 - x 0) w (x 6 - x 0) / det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)
    set δ := det3 (x 4 - x 0) (x 5 - x 0) w / det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)
    have h0 := congrArg (fun y => ⟪U 0, y⟫) hw
    have h4 := congrArg (fun y => ⟪U 4, y⟫) hw
    simp only [inner_add_right, real_inner_smul_right] at h0 h4
    rw [on W.a0 5 0] at h0
    rw [on W.a4 4 0, on W.a4 5 0] at h4
    have δ0 : δ < 0 := neg_of_mul_pos_left (b := ⟪U 0, x 6 - x 0⟫) (by linarith [mul_neg_of_pos_of_neg β0 (off W.a0 4 0)]) (off W.a0 6 0).le
    rw [h4]
    linarith [mul_pos_of_neg_of_neg δ0 (off W.a4 6 0)]
  refine ⟨p0, q0, e0, α0, k0, σ0, σ1, hF, by rw [← neg_sub, inner_neg_right]; linarith, j0, J1, far, u4, ?_, turn, plane⟩
  rw [inner_sub_right, real_inner_smul_right, sub_pos]
  refine E4.trans_le (le_of_mul_le_mul_right ?_ (mul_pos (g3.trans P3) S.K0))
  have h := mul_pos (mul_pos b1 g4) (sub_pos.2 F3)
  have e1 : σ * ⟪V 4, x 6 - x 1⟫ * (⟪V 3, x 6 - x 1⟫ * (j - (p - 1) * e)) = (1 - b) * ⟪V 4, x 5 - x 1⟫ * ((f - e * m) * ⟪V 3, x 5 - x 1⟫) := by
    linear_combination (j - (p - 1) * e) * ⟪V 4, x 6 - x 1⟫ * hs + (1 - b) * ⟪V 3, x 5 - x 1⟫ * F4
  rw [e1]; linarith

/-! ### The rows -/

/-- The views after the second wall: `1` and `4` are at least as high as `6`. -/
theorem row_after (W : Walls x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (br : b ≤ r) (r1 : r < 1) (u4 : 0 < ⟪U 4, view x r⟫) (v4 : 0 < ⟪V 4, view x r⟫) :
    0 ≤ ⟪view x r, x 1 - x 6⟫ ∧ 0 ≤ ⟪view x r, x 4 - x 6⟫ := by
  have r0 : 0 < r := (W.a_pos.trans W.hab).trans_le br
  have u0 : 0 < ⟪U 0, view x r⟫ := by rw [inner_view, on W.a0 1 5]; linarith [off W.a0 2 5]
  have u1 : ⟪U 1, view x r⟫ = 0 := by rw [inner_view, on W.a1 1 5, on W.a1 2 5]; ring
  have u3 : ⟪U 3, view x r⟫ < 0 := by rw [W.u3]; exact mul_neg_of_pos_of_neg (by linarith [W.hab]) (off W.a3 1 5)
  have v0 : 0 < ⟪V 0, view x r⟫ := by
    have h := W.v0a
    rw [inner_view] at h ⊢
    linarith [mul_pos (show 0 < r - a by linarith [W.hab]) (off' W.b0 1 5)]
  have v1 : ⟪V 1, view x r⟫ < 0 := by
    have e : ⟪V 1, x 2 - x 5⟫ = ⟪V 1, x 1 - x 5⟫ := by
      have := on W.b1 1 2
      rw [inner_sub_right] at this ⊢; rw [inner_sub_right]; linarith
    rw [inner_view, e]
    linarith [mul_pos (sub_pos.2 r1) (off' W.b1 1 5)]
  have v3 : ⟪V 3, view x r⟫ ≤ 0 := by rw [W.v3]; exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 br) W.v3_neg.le
  have k1 : ⟪U 1, (x 1 - x 5) + (x 3 - x 4)⟫ < 0 := by
    obtain ⟨p, q, c, -, c0, e⟩ := W.direction_34 H
    rw [e]
    simp only [inner_add_right, real_inner_smul_right, on W.a1 1 5, on W.a1 2 5]
    linarith [mul_neg_of_pos_of_neg c0 (off W.a1 6 5)]
  have k2 : ⟪V 3, (x 1 - x 5) + (x 3 - x 4)⟫ < 0 := by
    rw [inner_add_right, on W.b3 3 4, add_zero]; exact W.v3_neg
  have c : view x r ∈ closure {w | HasOutline x w ![1, 5, 4, 6] ∧ 0 ≤ det3 (x 5 - x 1) (x 4 - x 1) w * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1)} := by
    refine near ![U 0, -U 1, -U 3, U 4, V 0, -V 1, -V 3, V 4] _ ((x 1 - x 5) + (x 3 - x 4)) ?_ fun w hw =>
      outline_a H W.h4 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl u0, neg_side (.inr ⟨u1, k1⟩), neg_side (.inl u3), .inl u4, .inl v0, neg_side (.inl v1), neg_side (v3.lt_or_eq.imp id fun h => ⟨h, k2⟩), .inl v4]
  have R := rows (r := ![1, 5, 4, 6]) hL (by decide) c
  exact ⟨R 0 (by decide) 3 (by decide) 1 6 rfl rfl, R 2 (by decide) 3 (by decide) 4 6 rfl rfl⟩

/-- In the view perpendicular to `15`, `6` is not on the other side of `1`. -/
theorem six_left (W : Walls x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) {t : ℝ} (tb : t ≤ b) (angle : 0 ≤ ⟪view x t, x 6 - x 1⟫) : 0 ≤ ⟪x 6 - x 1, x 5 - x 1⟫ := by
  have cont : ∀ n : ℝ³, 0 < ⟪n, view x b⟫ → ∀ᶠ r in 𝓝[>] b, 0 < ⟪n, view x r⟫ := fun n hn => by
    have h : Continuous fun r : ℝ => ⟪n, view x r⟫ := by simp only [inner_view]; fun_prop
    exact ((h.tendsto b).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hn)
  have c1 : ∀ᶠ r in 𝓝[>] b, r < 1 := (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds W.hb)
  obtain ⟨r, h1, h2, h3, br⟩ := ((cont _ W.u4b).and ((cont _ (W.v4 H)).and (c1.and self_mem_nhdsWithin))).exists
  have br' : b < r := br
  have h := (row_after W H hL br'.le h3 h1 h2).1
  have e : view x r = view x t + (r - t) • (x 1 - x 5) := by simp only [view]; module
  rw [e, inner_add_left, real_inner_smul_left, ← neg_sub (x 6), inner_neg_right, inner_neg_right] at h
  rw [real_inner_comm, ← neg_sub (x 1), inner_neg_left]
  refine nonneg_of_mul_nonneg_right (a := r - t) ?_ (by linarith)
  linarith

/-- The view in the planes of `126` and `346`: `4` is at least as high as `6`. -/
theorem Solid.row_w (S : Solid x U V a b p q m j e f α γ k σ) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪σ • (x 6 - x 1) - (x 2 - x 1), x 4 - x 6⟫ := by
  have W := S.W
  have Z := S.signs H
  have ew : ∀ n : ℝ³, ⟪n, σ • (x 6 - x 1) - (x 2 - x 1)⟫ = σ * ⟪n, x 6 - x 1⟫ - ⟪n, x 2 - x 1⟫ := fun n => by rw [inner_sub_right, real_inner_smul_right]
  have u1 : ⟪U 1, σ • (x 6 - x 1) - (x 2 - x 1)⟫ < 0 := by
    rw [ew, on W.a1 2 1]; linarith [mul_neg_of_pos_of_neg Z.σ0 (off W.a1 6 1)]
  have v0 : 0 < ⟪V 0, σ • (x 6 - x 1) - (x 2 - x 1)⟫ := by
    rw [ew, on W.b0 6 1]; linarith [off W.b0 2 1]
  have v1 : ⟪V 1, σ • (x 6 - x 1) - (x 2 - x 1)⟫ = 0 := by rw [ew, on W.b1 6 1, on W.b1 2 1]; ring
  have u3 : ⟪U 3, σ • (x 6 - x 1) - (x 2 - x 1)⟫ < 0 := by
    have h := W.u3a
    have h1 := off W.a3 1 5
    have h2 := off W.a3 6 5
    rw [inner_view] at h
    rw [ew]
    have k1 := mul_neg_of_pos_of_neg Z.σ0 h2
    have k2 := mul_neg_of_pos_of_neg (show 0 < 1 - a - σ by linarith [Z.σ1, W.hab]) h1
    simp only [inner_sub_right] at h h1 h2 k1 k2 ⊢
    linarith
  have c : σ • (x 6 - x 1) - (x 2 - x 1) ∈ closure {w | HasOutline x w ![1, 5, 4, 6] ∧ 0 ≤ det3 (x 5 - x 1) (x 4 - x 1) w * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1)} := by
    refine near ![U 0, -U 1, -U 3, U 4, V 0, -V 1, -V 3, V 4] _ (x 0 - x 6) ?_ fun w hw =>
      outline_a H W.h4 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl S.w0, neg_side (.inl u1), neg_side (.inl u3), .inl Z.u4, .inl v0, neg_side (.inr ⟨v1, off W.b1 0 6⟩), neg_side (.inr ⟨S.w3, off W.b3 0 6⟩), .inl Z.w4]
  exact rows (r := ![1, 5, 4, 6]) hL (by decide) c 2 (by decide) 3 (by decide) 4 6 rfl rfl

/-- The face `346` is visible in the view along the side `01`. -/
theorem v3_01 (W : Walls x U V a b) (H : Bip x s 5 6 U V) (u3 : 0 ≤ ⟪U 3, x 0 - x 1⟫) : 0 < ⟪V 3, x 0 - x 1⟫ := by
  have o1 := orient H
  have o0 : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) ≠ 0 := by
    intro e; rw [e, mul_zero] at o1; exact lt_irrefl _ o1
  obtain ⟨p', q', c', p0, c0, e⟩ := W.direction_34 H
  have hz := coordinates o0 (x 0 - x 1)
  have hα : det3 (x 0 - x 1) (x 1 - x 5) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 := by
    have e1 : det3 (x 0 - x 1) (x 1 - x 5) (x 6 - x 5) = -det3 (x 1 - x 5) (x 0 - x 5) (x 6 - x 5) := by simp only [det3, PiLp.sub_apply]; ring
    rw [e1, ← mul_div_mul_left _ _ H.s0]
    exact div_neg_of_neg_of_pos (by linarith [(turns H).1]) o1
  set α := det3 (x 0 - x 1) (x 1 - x 5) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
  set β := det3 (x 2 - x 5) (x 0 - x 1) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
  set γ := det3 (x 2 - x 5) (x 1 - x 5) (x 0 - x 1) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
  have ex : ∀ n : ℝ³, ⟪n, x 0 - x 1⟫ = α * ⟪n, x 2 - x 5⟫ + β * ⟪n, x 1 - x 5⟫ + γ * ⟪n, x 6 - x 5⟫ := fun n => by
    have := congrArg (fun y => ⟪n, y⟫) hz
    simpa only [inner_add_right, real_inner_smul_right] using this
  have ed : ∀ n : ℝ³, ⟪n, x 3 - x 4⟫ = p' * ⟪n, x 2 - x 5⟫ + q' * ⟪n, x 1 - x 5⟫ + c' * ⟪n, x 6 - x 5⟫ := fun n => by
    rw [e]; simp only [inner_add_right, real_inner_smul_right]
  have g0 : 0 < γ := by
    have h := ex (U 1)
    rw [on W.a1 2 5, on W.a1 1 5] at h
    exact pos_of_mul_neg_left (b := ⟪U 1, x 6 - x 5⟫) (by linarith [off W.a1 0 1]) (off W.a1 6 5).le
  have B0 : 0 < p' * γ - α * c' := by linarith [mul_pos p0 g0, mul_neg_of_neg_of_pos hα c0]
  have k : ∀ n : ℝ³, ⟪n, x 3 - x 4⟫ = 0 → p' * ⟪n, x 0 - x 1⟫ = (p' * β - α * q') * ⟪n, x 1 - x 5⟫ + (p' * γ - α * c') * ⟪n, x 6 - x 5⟫ := fun n hn => by
    rw [ed] at hn; rw [ex]; linear_combination α * hn
  have k1 := k _ (on W.a3 3 4)
  have k2 := k _ (on W.b3 3 4)
  have A0 : p' * β - α * q' < 0 := by
    refine neg_of_mul_pos_left (b := ⟪U 3, x 1 - x 5⟫) ?_ (off W.a3 1 5).le
    linarith [mul_nonneg p0.le u3, mul_neg_of_pos_of_neg B0 (off W.a3 6 5)]
  refine pos_of_mul_pos_right (a := p') ?_ p0.le
  rw [k2]
  linarith [mul_pos_of_neg_of_neg A0 W.v3_neg, mul_pos B0 (off' W.b3 6 5)]

/-- In the view along the side `01`, `5` and `6` are at least as high as `0`. -/
theorem Solid.row_01 (S : Solid x U V a b p q m j e f α γ k σ) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪x 0 - x 1, x 5 - x 0⟫ ∧ 0 ≤ ⟪x 0 - x 1, x 6 - x 0⟫ := by
  have W := S.W
  have c : x 0 - x 1 ∈ closure {w | HasOutline x w ![5, 3, 6, 0] ∧ 0 ≤ det3 (x 3 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5)} := by
    refine near ![-U 0, -U 2, U 3, U 4, -V 0, -V 2, V 3, V 4] _ (x 3 - x 0) ?_ fun w hw => ?_
    · intro i
      fin_cases i
      exacts [neg_side (.inr ⟨on W.a0 0 1, off W.a0 3 0⟩), neg_side (.inl S.u2), S.u3.lt_or_eq.imp id fun e => ⟨e.symm, off' W.a3 3 0⟩, .inl (off' W.a4 0 1),
        neg_side (.inr ⟨on W.b0 0 1, off W.b0 3 0⟩), neg_side (.inl S.v2), .inl (v3_01 W H S.u3), .inl (off' W.b4 0 1)]
    · have w0 := neg_side' (hw 0)
      have e53 := edge_53 H (hw 2) (neg_side' (hw 1))
      refine ⟨outline4 H.hx (by rintro rfl; simp at w0) (by decide) e53 (edge_36 H (hw 6) (neg_side' (hw 5))) (H.s4q.rot.rot.edge H.hx 1 H.b4 H.b0 (hw 7) (neg_side' (hw 4)))
        (H.s4p.rot.edge H.hx 1 H.a4 H.a0 (hw 3) w0), ?_⟩
      have k := left H.hx (by decide) e53 6 (by decide) (by decide)
      have e : Minimality.det3 (x 3 - x 5) (x 6 - x 5) w = det3 (x 3 - x 5) (x 6 - x 5) w := by simp only [det3_expand, det3]
      rw [e] at k
      refine same k (lt_of_lt_of_eq (turn_30 H S.h0) ?_)
      simp only [det3, PiLp.sub_apply]; ring
  have R := rows (r := ![5, 3, 6, 0]) hL (by decide) c
  exact ⟨R 0 (by decide) 3 (by decide) 5 0 rfl rfl, R 2 (by decide) 3 (by decide) 6 0 rfl rfl⟩

/-! ### The two views -/

/-- If `0` is higher than `6` in the view along the edge `15`, then the view is unimodal next to it. -/
theorem unimodal_15 (H : Bip x s 5 6 U V) (n3 : ⟪V 3, x 1 - x 5⟫ < 0) (n4 : ⟪V 4, x 1 - x 5⟫ < 0) (h12 : 0 < ⟪x 1 - x 2, x 1 - x 5⟫) (h10 : 0 < ⟪x 1 - x 0, x 1 - x 5⟫) (h06 : 0 < ⟪x 0 - x 6, x 1 - x 5⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨w, T⟩ := H.tilt (x 1 - x 5) (x 6 - x 5)
  have u0 := T.An 0 (.inr ⟨on H.a0 1 5, off H.a0 6 5⟩)
  have u1 := T.An 1 (.inr ⟨on H.a1 1 5, off H.a1 6 5⟩)
  have u2 := T.An 2 (.inl (off H.a2 1 5))
  have v0 := T.Bp 0 (.inl (off' H.b0 1 5))
  have v1 := T.Bp 1 (.inl (off' H.b1 1 5))
  have v3 := T.Bn 3 (.inl n3)
  have v4 := T.Bn 4 (.inl n4)
  have k12 := T.xp 1 2 (.inl h12)
  have k10 := T.xp 1 0 (.inl h10)
  have k06 := T.xp 0 6 (.inl h06)
  have w0 : w ≠ 0 := by rintro rfl; simp at v0
  have e10 : Edge x s w 1 0 := H.s0q.edge H.hx 5 H.b0 H.a0 v0 u0
  have e06 := H.edge_0q v0 v4
  have e21 := H.edge_ring.1 v1 u1
  rcases lt_or_gt_of_ne (T.B0 2) with v2 | v2
  · exact cycle4 H.hx H.s0 w0 e10 e06 (H.edge_q.2.1 v1 v2) e21 (.inl k10) (.inl k06) (.inr k12)
  · refine cycle5 H.hx H.s0 w0 e10 e06 (H.edge_q.2.2.1 v2 v3) (H.edge_ring.2.1 v2 u2) e21 (.inl k10) (.inl k06) ?_ (.inr k12)
    rcases lt_or_gt_of_ne (T.x0 3 6 (by decide)) with h | h
    · exact .inl h
    · rcases lt_or_gt_of_ne (T.x0 3 2 (by decide)) with h' | h'
      · exact .inr h'
      · exact (not_both H v1 v2 u2 v3 k12 (k06.trans k10) h' h).elim

/-- In the view along the edge `46`, the outline is the pentagon `0 1 2 3 4`. The highest point is `4`. -/
theorem unimodal_46 (H : Bip x s 5 6 U V) (n0 : 0 < ⟪U 0, x 4 - x 6⟫) (n1 : 0 < ⟪U 1, x 4 - x 6⟫) (n2 : 0 < ⟪U 2, x 4 - x 6⟫) (h43 : 0 < ⟪x 4 - x 3, x 4 - x 6⟫) (h40 : 0 < ⟪x 4 - x 0, x 4 - x 6⟫)
    (h2 : 0 < ⟪x 3 - x 2, x 4 - x 6⟫ ∨ 0 < ⟪x 1 - x 2, x 4 - x 6⟫) (h1 : 0 < ⟪x 2 - x 1, x 4 - x 6⟫ ∨ 0 < ⟪x 0 - x 1, x 4 - x 6⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨w, T⟩ := H.tilt (x 4 - x 6) (x 1 - x 6)
  have u0 := T.Ap 0 (.inl n0)
  have u1 := T.Ap 1 (.inl n1)
  have u2 := T.Ap 2 (.inl n2)
  have u3 := T.Ap 3 (.inl (off' H.a3 4 6))
  have u4 := T.Ap 4 (.inl (off' H.a4 4 6))
  have v0 := T.Bn 0 (.inl (off H.b0 4 6))
  have v1 := T.Bn 1 (.inl (off H.b1 4 6))
  have v2 := T.Bn 2 (.inl (off H.b2 4 6))
  have v3 := T.Bn 3 (.inr ⟨on H.b3 4 6, off H.b3 1 6⟩)
  have v4 := T.Bn 4 (.inr ⟨on H.b4 4 6, off H.b4 1 6⟩)
  have w0 : w ≠ 0 := by rintro rfl; simp at u0
  have K := H.swap
  exact cycle5 H.hx K.s0 w0 (K.edge_ring.2.2 u3 v3) (K.edge_ring.2.1 u2 v2) (K.edge_ring.1 u1 v1) (K.s0q.edge H.hx 6 H.a0 H.b0 u0 v0) (K.s4q.edge H.hx 6 H.a4 H.b4 u4 v4)
    (.inl (T.xp 4 3 (.inl h43))) (h2.imp (fun h => T.xp 3 2 (.inl h)) fun h => T.xp 1 2 (.inl h)) (h1.imp (fun h => T.xp 2 1 (.inl h)) fun h => T.xp 0 1 (.inl h)) (.inr (T.xp 4 0 (.inl h40)))

/-! ### The theorem -/

/-- The theorem for one solid, with the exact inequality `Room`. -/
theorem Solid.finish (S : Solid x U V a b p q m j e f α γ k σ) (R : Room a b p q m j e f) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have W := S.W
  obtain ⟨s, H⟩ := W.bip
  have Z := S.signs H
  have T0 : x 1 - x 5 ≠ 0 := sub_ne_zero.2 (H.hx.ne (by decide))
  have TT := real_inner_self_pos.2 T0
  obtain ⟨t, ht⟩ : ∃ t, ⟪view x t, x 1 - x 5⟫ = 0 := ⟨⟪x 2 - x 5, x 1 - x 5⟫ / ⟪x 1 - x 5, x 1 - x 5⟫, by
    rw [view, inner_sub_left (_ • _), real_inner_smul_left, div_mul_cancel₀ _ TT.ne', sub_self]⟩
  obtain ⟨at', tb⟩ := W.between H hL ht
  have angle : 0 ≤ ⟪view x t, x 6 - x 1⟫ := by
    have h := W.large.resolve_left hL
    have ht' := ht
    have e : x 6 - x 1 = (x 6 - x 5) - (x 1 - x 5) := by abel
    rw [e, inner_sub_right, ht, sub_zero]
    rw [view, inner_sub_left (_ • _), real_inner_smul_left] at ht' ⊢
    rw [cross_inner, real_inner_comm (x 1 - x 5) (x 6 - x 5)] at h
    refine nonneg_of_mul_nonneg_left (b := ⟪x 1 - x 5, x 1 - x 5⟫) (le_of_le_of_eq (neg_nonneg.2 h) ?_) TT
    linear_combination -⟪x 1 - x 5, x 6 - x 5⟫ * ht'
  obtain ⟨ball, row⟩ := S.row_01 H hL
  have g5 : x 5 - x 1 = -(x 1 - x 5) := by abel
  -- the view along `15`
  have h12 : 0 < ⟪x 1 - x 2, x 1 - x 5⟫ := by
    have e : x 1 - x 2 = view x t + (1 - t) • (x 1 - x 5) := by rw [view]; module
    rw [e, inner_add_left, ht, zero_add, real_inner_smul_left]
    exact mul_pos (by linarith [W.hb]) TT
  have e5 : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
  have e6 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  rw [e5] at ball
  rw [e6] at row
  have CC := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide : (0 : Fin 7) ≠ 1)))
  have h10 : 0 < ⟪x 1 - x 0, x 1 - x 5⟫ := by
    have h := ball
    rw [inner_sub_right, g5, inner_neg_right] at h
    rw [← neg_sub (x 0), inner_neg_left]; linarith
  have low : ⟪x 6 - x 1, x 5 - x 1⟫ ≤ ⟪x 0 - x 1, x 5 - x 1⟫ := by
    by_contra! h
    refine hL (unimodal_15 H W.v3_neg Z.v4 h12 h10 ?_)
    have e : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
    rw [g5, inner_neg_right, inner_neg_right] at h
    rw [e, inner_sub_left]; linarith
  -- the view along `46`
  have vt : ∀ r, (x 2 - x 1) - (1 - r) • (x 5 - x 1) = -view x r := fun r => by rw [view]; module
  obtain ⟨l5, l0, l2⟩ := heights (c := 1 - t) (sub_ne_zero.2 (H.hx.ne (by decide : (5 : Fin 7) ≠ 1))) (sub_ne_zero.2 (H.hx.ne (by decide : (0 : Fin 7) ≠ 1)))
    (fun h => H.hx.ne (by decide : (0 : Fin 7) ≠ 5) (sub_left_injective h)) S.e6 S.e4 Z.p0 Z.j0 Z.e0 Z.J1 S.K0 Z.hF (by rw [vt, g5, inner_neg_neg, ht])
    (by rw [vt, inner_neg_left]; linarith [mul_nonneg Z.q0.le angle]) (six_left W H hL tb angle) low ball row
  have l0 := l0 S.acute
  have l2 := l2 fun z z0 z1 h h' => R t z at' tb z0 z1 h h'
  have LL : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  have cm : ∀ i l, ⟪x i - x l, x 4 - x 6⟫ = ⟪x 4 - x 6, x i - x 1⟫ - ⟪x 4 - x 6, x l - x 1⟫ := fun i l => by
    rw [real_inner_comm, ← inner_sub_right, sub_sub_sub_cancel_right]
  have L4 : ⟪x 4 - x 6, x 4 - x 1⟫ = ⟪x 4 - x 6, x 6 - x 1⟫ + ⟪x 4 - x 6, x 4 - x 6⟫ := by
    rw [← inner_add_right]; congr 1; abel
  have L1 : ⟪x 4 - x 6, x 1 - x 1⟫ = 0 := by rw [sub_self, inner_zero_right]
  have ex : ∀ n : ℝ³, ⟪n, x 4 - x 6⟫ = f * ⟪n, x 5 - x 1⟫ - j * ⟪n, x 6 - x 1⟫ - e * q * ⟪n, x 2 - x 1⟫ := fun n => by
    conv_lhs => rw [S.e4]
    simp only [inner_sub_right (𝕜 := ℝ) n (_ - _), inner_sub_right (𝕜 := ℝ) n (_ • _), real_inner_smul_right]
  have rb := (row_after W H hL le_rfl W.hb W.u4b (W.v4 H)).2
  refine hL (unimodal_46 H ?_ ?_ S.z2 ?_ ?_ ?_ ?_)
  · rw [ex, on W.a0 5 1]
    linarith [mul_neg_of_pos_of_neg Z.j0 (off W.a0 6 1), mul_neg_of_pos_of_neg (mul_pos Z.e0 Z.q0) (off W.a0 2 1)]
  · rw [ex, on W.a1 5 1, on W.a1 2 1]
    linarith [mul_neg_of_pos_of_neg Z.j0 (off W.a1 6 1)]
  · -- `4` is higher than `3`
    have id : j • (x 3 - x 6) = (1 - α) • (x 4 - x 6) - (γ * j + (1 - α) * (e * q)) • view x b := by
      have e1 : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
      have e2 : view x b = (1 - b) • (x 5 - x 1) - (x 2 - x 1) := by rw [view]; module
      have e7 : (j * k) • (x 5 - x 1) = ((1 - α) * f - (γ * j + (1 - α) * (e * q)) * (1 - b)) • (x 5 - x 1) := by rw [Z.plane]
      rw [e1, S.e3, S.e4, e2, ← sub_eq_zero]
      rw [← sub_eq_zero] at e7
      rw [← e7]; module
    have h := congrArg (fun y => ⟪x 4 - x 6, y⟫) id
    simp only [real_inner_smul_right, inner_sub_right (𝕜 := ℝ) _ (_ • _)] at h
    rw [real_inner_comm] at rb
    have e : x 4 - x 3 = (x 4 - x 6) - (x 3 - x 6) := by abel
    rw [real_inner_comm, e, inner_sub_right]
    refine pos_of_mul_pos_right (a := j) ?_ Z.j0.le
    linarith [mul_nonneg Z.turn.le rb, mul_pos (sub_pos.2 Z.far) LL]
  · rw [cm, L4]
    rw [inner_add_right] at l0
    linarith
  · by_contra! h
    rw [cm, cm, L1] at h
    have h3 : ⟪x 4 - x 6, x 3 - x 1⟫ = α * ⟪x 4 - x 6, x 6 - x 1⟫ + γ * ⟪x 4 - x 6, x 2 - x 1⟫ + k * ⟪x 4 - x 6, x 5 - x 1⟫ := by
      conv_lhs => rw [S.e3]
      simp only [inner_add_right, real_inner_smul_right]
    have hw := S.row_w H hL
    rw [real_inner_comm, inner_sub_right, real_inner_smul_right] at hw
    exact l5.not_ge (five_real Z.α0 Z.k0 Z.σ0 S.hα (by linarith [h.2]) (by linarith [h.1]) hw)
  · rw [cm, cm, L1]
    rcases l2 with h | h
    · exact .inr (by linarith)
    · exact .inl (by linarith [pos_of_mul_pos_right h Z.q0.le])

/-- The theorem for all linear images, with the simple inequality. -/
theorem Solid.finish_map (S : Solid x U V a b p q m j e f α γ k σ) (h : p * (p - 1) * e ≤ q * (1 - b) * (j - (p - 1) * e)) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (x i)) := by
  obtain ⟨s, H⟩ := S.W.bip
  have Z := S.signs H
  exact (S.map A).finish (room_of_le Z.p0 Z.q0 Z.j0 Z.e0 S.W.hb S.K0 Z.hF h)

theorem _root_.MinimalityExtra.bipyramidWithTwoEdgeViewsLocally : BipyramidWithTwoEdgeViewsLocally := by
  intro x U V a b σ p q m j e f α γ k a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w v hab hb u3a v3a v0a v3b u4b h4 h0 u2 v2 u3 z2 w3 w0 e6 e4 e3 K0 acute hα h A
  obtain ⟨s, H⟩ := bip_of a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
  exact Solid.finish_map ⟨⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hab, hb, u3a, v3a, v0a, v3b, u4b, h4, side_156 H h4 h0⟩, h0, u2, v2, u3, z2, e6, e4, e3, w3, w0, K0, hα, acute⟩ h A

/-! ### An example -/

/-- A bipyramid where the view along `46` is needed. With these labels, the theorem about three walls does not apply, because the third wall is at `10 / 9`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[0, 2, 0], !₂[-1, 0, 3], !₂[0, -2, 2], !₂[1, -1, -1], !₂[-1, 1, -2], !₂[-2, 1, -2], !₂[3, 0, 0]]

/-- The outer normals of `ex` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[-7, 8, 3], !₂[-11, -6, 1], !₂[-1, -2, -1], !₂[0, -1, -2], !₂[0, 2, -1]]

/-- The outer normals of `ex` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[6, 9, 8], !₂[6, -1, 8], !₂[4, -7, -1], !₂[1, 0, -2], !₂[4, 6, -5]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

theorem ex_solid : Solid ex exU exV (5 / 9) (2 / 3) (47 / 26) (37 / 26) (10 / 13) (36 / 47) (78 / 1739) (41 / 47) (20 / 47) (33 / 47) (19 / 47) (3 / 10) := by
  refine ⟨⟨outer_of 16 ?_, outer_of 14 ?_, outer_of 2 ?_, outer_of 3 ?_, outer_of 4 ?_, outer_of 18 ?_, outer_of 18 ?_, outer_of 12 ?_, outer_of 3 ?_, outer_of 12 ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  iterate 10 face
  iterate 12 (simp [ex, exU, exV, view, det3, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  iterate 3 (ext i; fin_cases i <;> simp [ex] <;> norm_num)
  all_goals simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- The example is locally Rupert for every choice of the lengths and angles. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex i)) := ex_solid.finish_map (by norm_num) A

end MinimalityExtra.TwoEdgeViews
