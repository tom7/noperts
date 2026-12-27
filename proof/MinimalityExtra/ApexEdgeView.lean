module

public import MinimalityExtra
public import MinimalityExtra.NearbyPassages
public import MinimalityExtra.MirrorView
public import MinimalityExtra.RigidAtView
import MinimalityExtra.MirrorCap
import MinimalityExtra.PassageSymmetry

/-!
# Views along an edge of the apex

A corner with the apex `0` and the unit edges `p 0`, `p 1`, `p 2` has three equal angles, which are right angles or a little obtuse (`g ≤ 0`).
Two chips cut the edges `p 0` and `p 1` at the distance `N` from the apex. Look along `p 2`. Then the ends of the first two edges are corners of the
shadow, the apex lies under the end of the third edge, and the solid is not rigid to first order: the third edge can be tilted toward the
inside of the shadow, and nothing else moves. This file shows that such a motion does not give a fit, even with contact (`fit_trivial`, with an explicit
radius; `eventually_trivial` and `no_limit` for sequences).

The proof is in the coordinates of the two edges in the screen (`Rows`, `core`).
* The ends of the first two edges are the only extreme points in their directions. This and the products of the edges show that the
  shadows of the first two edges, and the offset, change by less than the third edge does (`Rows.end0`, `ends_small`).
* A point farthest out in the direction `p 0 + p 1` has a positive height over the face of `p 0` and `p 1`. So the third edge moves toward the
  inside, say with respect to `p 0` (`Rows.top`).
* So the end of the third edge was inside the shadow, the apex cannot move out, and the shadow of `p 0` does not become longer. But for `g ≤ 0`
  the height of `p 0` over the screen becomes smaller, by an amount of second order, and the shadow becomes longer (`Rows.no_drop`).

For `g > 0` the last step fails. Nothing is assumed about the faces of the solid, and no symmetry.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace ApexEdgeView

open Robust MirrorView

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-! ## Bounds for products -/

theorem mb {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The square of the length of `p 2 - t • p 0 - b • p 1`. -/
def len (g t b : ℝ) : ℝ := 1 + t ^ 2 + b ^ 2 - 2 * t * g - 2 * b * g + 2 * t * b * g

theorem len_comm (g t b : ℝ) : len g b t = len g t b := by unfold len; ring

theorem len_bounds {ε g t b : ℝ} (hε : ε ≤ 1 / 100) (hg : |g| ≤ ε) (ht : |t| ≤ ε) (hb : |b| ≤ ε) :
    99 / 100 ≤ len g t b ∧ len g t b ≤ 101 / 100 := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans hg
  have e : ε * ε ≤ 1 / 100 * (1 / 100) := mul_le_mul hε hε h0 (by norm_num)
  have e3 : ε * ε * ε ≤ 1 / 100 * (1 / 100) * (1 / 100) := mul_le_mul e hε h0 (by norm_num)
  have a1 := abs_le.1 (mb ht ht)
  have a2 := abs_le.1 (mb hb hb)
  have a3 := abs_le.1 (mb ht hg)
  have a4 := abs_le.1 (mb hb hg)
  have a5 := abs_le.1 (mb (mb ht hb) hg)
  unfold len
  constructor <;> linarith only [e, e3, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

theorem inv_len_bounds {ε g t b : ℝ} (hε : ε ≤ 1 / 100) (hg : |g| ≤ ε) (ht : |t| ≤ ε) (hb : |b| ≤ ε) :
    9 / 10 ≤ (len g t b)⁻¹ ∧ (len g t b)⁻¹ ≤ 11 / 10 := by
  obtain ⟨h1, h2⟩ := len_bounds hε hg ht hb
  have h : 0 < len g t b := by linarith only [h1]
  constructor
  · rw [le_inv_comm₀ (by norm_num) h]; linarith only [h2]
  · rw [inv_le_comm₀ h (by norm_num)]; linarith only [h1, h]

theorem inv_len_sub {ε μ g t b t' b' : ℝ} (hε : ε ≤ 1 / 100) (hg : |g| ≤ ε) (ht : |t| ≤ ε) (hb : |b| ≤ ε) (ht' : |t'| ≤ ε)
    (hb' : |b'| ≤ ε) (hD : |t' - t| ≤ μ) (hS : |b' - b| ≤ μ) : |(len g t b)⁻¹ - (len g t' b')⁻¹| ≤ 10 * (ε * μ) := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans hg
  have m0 : 0 ≤ μ := (abs_nonneg _).trans hD
  have p0 := mul_nonneg h0 m0
  obtain ⟨h1, -⟩ := len_bounds hε hg ht hb
  obtain ⟨h2, -⟩ := len_bounds hε hg ht' hb'
  obtain ⟨a1, a2⟩ := inv_len_bounds hε hg ht hb
  obtain ⟨b1, b2⟩ := inv_len_bounds hε hg ht' hb'
  have k : (len g t b)⁻¹ - (len g t' b')⁻¹ = (len g t b)⁻¹ * (len g t' b')⁻¹ * (len g t' b' - len g t b) := by
    have x1 : len g t b ≠ 0 := by linarith only [h1]
    have x2 : len g t' b' ≠ 0 := by linarith only [h2]
    field_simp
  have d : |len g t' b' - len g t b| ≤ 81 / 10 * (ε * μ) := by
    have c1 := abs_le.1 (mb ht hD)
    have c2 := abs_le.1 (mb ht' hD)
    have c3 := abs_le.1 (mb hb hS)
    have c4 := abs_le.1 (mb hb' hS)
    have c5 := abs_le.1 (mb hg hD)
    have c6 := abs_le.1 (mb hg hS)
    have c7 := abs_le.1 (mb hb' (mb hg hD))
    have c8 := abs_le.1 (mb ht (mb hg hS))
    have e : ε * (ε * μ) ≤ 1 / 100 * (ε * μ) := mul_le_mul_of_nonneg_right hε p0
    have : len g t' b' - len g t b = t * (t' - t) + t' * (t' - t) + (b * (b' - b) + b' * (b' - b)) - 2 * (g * (t' - t))
      - 2 * (g * (b' - b)) + 2 * (b' * (g * (t' - t))) + 2 * (t * (g * (b' - b))) := by unfold len; ring
    rw [this, abs_le]
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2, c6.1, c6.2, c7.1, c7.2, c8.1, c8.2]
  rw [k]
  have a : |(len g t b)⁻¹| ≤ 11 / 10 := by rw [abs_le]; constructor <;> linarith only [a1, a2]
  have b : |(len g t' b')⁻¹| ≤ 11 / 10 := by rw [abs_le]; constructor <;> linarith only [b1, b2]
  have := mb (mb a b) d
  linarith only [p0, this]

/-- The change of a product of two heights. -/
theorem prod_diff {ε μ r s r' s' v v' : ℝ} (hε : ε ≤ 1 / 100) (h0 : 0 ≤ ε) (m0 : 0 ≤ μ) (hs : |s| ≤ 3 * ε)
    (hr' : |r'| ≤ 3 * ε) (hs' : |s'| ≤ 3 * ε) (hr1 : |r - r'| ≤ 2 * μ) (hs1 : |s - s'| ≤ 2 * μ) (hv : |v| ≤ 11 / 10)
    (hv1 : |v - v'| ≤ 10 * (ε * μ)) : |r * s * v - r' * s' * v'| ≤ 14 * (ε * μ) := by
  have p0 := mul_nonneg h0 m0
  have c1 := abs_le.1 (mb (mb hr1 hs) hv)
  have c2 := abs_le.1 (mb (mb hr' hs1) hv)
  have c3 := abs_le.1 (mb (mb hr' hs') hv1)
  have e : ε * ε * (ε * μ) ≤ 1 / 100 * (1 / 100) * (ε * μ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hε hε h0 (by norm_num)) p0
  have : r * s * v - r' * s' * v' = (r - r') * s * v + r' * (s - s') * v + r' * s' * (v - v') := by ring
  rw [this, abs_le]
  constructor <;> nlinarith only [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, e, p0]

theorem prod_small {ε r s v : ℝ} (hε : ε ≤ 1 / 100) (h0 : 0 ≤ ε) (hr : |r| ≤ 3 * ε) (hs : |s| ≤ 3 * ε) (hv : |v| ≤ 11 / 10) :
    |r * s * v| ≤ ε := by
  have c := mb (mb hr hs) hv
  have e : ε * ε ≤ 1 / 100 * ε := mul_le_mul_of_nonneg_right hε h0
  linarith only [h0, c, e]

/-! ## The products of the two shadows -/

theorem gram_diag {ε μ g a b x00 x01 x11 y00 : ℝ} (hε : ε ≤ 1 / 100) (ha : |a| ≤ ε) (ha' : |a| ≤ μ) (hb : |b| ≤ ε) (hb' : |b| ≤ μ)
    (hg : |g| ≤ ε) (h00 : |x00| ≤ ε) (h01 : |x01| ≤ ε) (h11 : |x11| ≤ ε) (hd : |x00 - y00| ≤ 14 * (ε * μ))
    (h : (1 + a) ^ 2 * (1 - x00) + 2 * (1 + a) * b * (g - x01) + b ^ 2 * (1 - x11) = 1 - y00) : |a| ≤ 20 * (ε * μ) := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans hg
  have m0 : 0 ≤ μ := (abs_nonneg _).trans ha'
  have p0 := mul_nonneg h0 m0
  have hgx : |g - x01| ≤ 2 * ε := by rw [abs_le] at *; constructor <;> linarith only [hg, h01]
  have f1 : |1 + a| ≤ 101 / 100 := by rw [abs_le] at *; constructor <;> linarith
  have f2 : |2 + a| ≤ 201 / 100 := by rw [abs_le] at *; constructor <;> linarith only [hε, ha]
  have f3 : |1 - x11| ≤ 101 / 100 := by rw [abs_le] at *; constructor <;> linarith only [hε, h11]
  have c1 := abs_le.1 (mb ha ha')
  have c2 := abs_le.1 (mb (mb h00 ha') f2)
  have c3 := abs_le.1 (mb f1 (mb hgx hb'))
  have c4 := abs_le.1 (mb (mb hb hb') f3)
  have c5 := abs_le.1 hd
  rw [abs_le]
  constructor <;> linarith only [h, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2]

theorem gram_cross {ε μ g a b c d x00 x01 x11 y01 : ℝ} (hε : ε ≤ 1 / 100) (ha : |a| ≤ ε) (ha' : |a| ≤ μ) (hb : |b| ≤ ε)
    (hb' : |b| ≤ μ) (hc' : |c| ≤ μ) (hd0 : |d| ≤ ε) (hd' : |d| ≤ μ)
    (hg : |g| ≤ ε) (h00 : |x00| ≤ ε) (h01 : |x01| ≤ ε) (h11 : |x11| ≤ ε) (hd : |x01 - y01| ≤ 14 * (ε * μ))
    (h : (1 + a) * c * (1 - x00) + ((1 + a) * (1 + d) + b * c) * (g - x01) + b * (1 + d) * (1 - x11) = g - y01) :
    |b + c| ≤ 40 * (ε * μ) := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans hg
  have m0 : 0 ≤ μ := (abs_nonneg _).trans ha'
  have p0 := mul_nonneg h0 m0
  have e : ε * (ε * μ) ≤ 1 / 100 * (ε * μ) := mul_le_mul_of_nonneg_right hε p0
  have hgx : |g - x01| ≤ 2 * ε := by rw [abs_le] at *; constructor <;> linarith only [hg, h01]
  have f1 : |1 + a| ≤ 101 / 100 := by rw [abs_le] at *; constructor <;> linarith only [hε, ha]
  have f2 : |1 + d| ≤ 101 / 100 := by rw [abs_le] at *; constructor <;> linarith only [hε, hd0]
  have c1 := abs_le.1 (mb ha hc')
  have c2 := abs_le.1 (mb (mb h00 hc') f1)
  have c3 := abs_le.1 (mb hgx ha')
  have c4 := abs_le.1 (mb hgx hd')
  have c5 := abs_le.1 (mb hgx (mb ha hd'))
  have c6 := abs_le.1 (mb hgx (mb hb hc'))
  have c7 := abs_le.1 (mb hb hd')
  have c8 := abs_le.1 (mb (mb h11 hb') f2)
  have c9 := abs_le.1 hd
  rw [abs_le]
  constructor <;> nlinarith only [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2, c6.1, c6.2, c7.1, c7.2, c8.1, c8.2,
    c9.1, c9.2, h, p0, e]

/-! ## The rows -/

variable {ι : Type*}

/-- In each direction, no point of the moved picture is farther out than all points of the picture. In the coordinates of the picture the
points are `(X + t H, Y + b H)`, the first two edges move by `(A0, A1)` and `(B0, B1)`, the third one goes to `(T, B)`, and the offset is `(O0, O1)`. -/
def Rows (X Y H : ι → ℝ) (t b O0 O1 A0 A1 B0 B1 T B : ℝ) : Prop :=
  ∀ m0 m1 : ℝ, ∀ i, ∃ j, m0 * (O0 + X i * (1 + A0) + Y i * B0 + H i * T) + m1 * (O1 + X i * A1 + Y i * (1 + B1) + H i * B) ≤
    m0 * (X j + t * H j) + m1 * (Y j + b * H j)

theorem Rows.swap {X Y H : ι → ℝ} {t b O0 O1 A0 A1 B0 B1 T B : ℝ} (h : Rows X Y H t b O0 O1 A0 A1 B0 B1 T B) :
    Rows Y X H b t O1 O0 B1 B0 A1 A0 B T := by
  intro m0 m1 i
  obtain ⟨j, hj⟩ := h m1 m0 i
  exact ⟨j, by linarith only [hj]⟩

/-- The end of the first edge moves inward, and hardly to the side. -/
theorem Rows.end0 {X Y H : ι → ℝ} {t b O0 O1 A0 A1 B0 B1 T B ν ε : ℝ} (h : Rows X Y H t b O0 O1 A0 A1 B0 B1 T B)
    (h0 : ∀ i, 0 ≤ X i ∧ 0 ≤ Y i ∧ 0 ≤ H i) (hc : ∀ i, X i + ν * (Y i + H i) ≤ 1) (he : ∃ i, X i = 1 ∧ Y i = 0 ∧ H i = 0)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (ht : |t| ≤ ε) (hb : |b| ≤ ε) (hε : ε ≤ ν / 2) :
    O0 + A0 ≤ 0 ∧ ∃ l, 0 ≤ l ∧ l ≤ 2 * (ε / ν) ∧ l * (O0 + A0) ≤ O1 + A1 := by
  obtain ⟨i, e0, e1, e2⟩ := he
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans ht
  have t' := abs_le.1 ht
  have b' := abs_le.1 hb
  have l0 : 0 ≤ 2 * (|b| / ν) := by positivity
  have lν : 2 * (|b| / ν) * ν = 2 * |b| := by field_simp
  have r2 : 2 * (|b| / ν) * (O0 + A0) ≤ O1 + A1 := by
    obtain ⟨j, hj⟩ := h (2 * (|b| / ν)) (-1) i
    obtain ⟨x0, y0, z0⟩ := h0 j
    rw [e0, e1, e2] at hj
    obtain ⟨l, hl⟩ : ∃ l, l = 2 * (|b| / ν) := ⟨_, rfl⟩
    rw [← hl] at hj l0 lν ⊢
    have k1 := mul_le_mul_of_nonneg_left (hc j) l0
    have k2 : l * t ≤ |b| := by
      have := mul_le_mul_of_nonneg_left (t'.2.trans hε) l0
      linarith only [lν, this]
    have k3 : l * t * H j ≤ |b| * H j := mul_le_mul_of_nonneg_right k2 z0
    have k4 : -b * H j ≤ |b| * H j := mul_le_mul_of_nonneg_right (neg_le_abs b) z0
    have k5 : l * ν * H j = 2 * |b| * H j := by rw [lν]
    have k6 : 0 ≤ l * ν * Y j := by positivity
    linarith only [y0, hj, k1, k3, k4, k5, k6]
  refine ⟨?_, _, l0, by gcongr, r2⟩
  by_contra hcon
  push Not at hcon
  have y1 : 0 ≤ O1 + A1 := (mul_nonneg l0 hcon.le).trans r2
  obtain ⟨j, hj⟩ := h 1 ν i
  obtain ⟨x0, y0, z0⟩ := h0 j
  rw [e0, e1, e2] at hj
  have k0 := hc j
  have k1 : ν * b ≤ ν / 2 := by nlinarith only [b'.2, hε, hν, hν1]
  have k2 : (t + ν * b) * H j ≤ ν * H j := mul_le_mul_of_nonneg_right (by linarith only [hε, t', k1]) z0
  have k3 := mul_nonneg hν.le y1
  linarith only [hcon, hj, k0, k2, k3]

/-- The rows of the two ends, together with `A1 + B0 = 0` to first order. -/
theorem ends_small {μ ε ρ O0 O1 A0 A1 B0 B1 l l' : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) (hρ : ρ ≤ 1 / 5000) (hμ : 0 ≤ μ)
    (a0 : |A0| ≤ 20 * (ε * μ)) (b1 : |B1| ≤ 20 * (ε * μ)) (ab : |A1 + B0| ≤ 40 * (ε * μ)) (b0 : |B0| ≤ μ)
    (r1 : O0 + A0 ≤ 0) (r2 : O1 + B1 ≤ 0) (l1 : l ≤ 2 * ρ) (l1' : l' ≤ 2 * ρ)
    (s1 : l * (O0 + A0) ≤ O1 + A1) (s2 : l' * (O1 + B1) ≤ O0 + B0) :
    |A1| ≤ 80 * (ρ * μ) ∧ |B0| ≤ 80 * (ρ * μ) ∧ |O0| ≤ 100 * (ρ * μ) ∧ |O1| ≤ 100 * (ρ * μ) := by
  have p0 : ε * μ ≤ ρ * μ := mul_le_mul_of_nonneg_right hερ hμ
  have p1 : ρ * μ ≤ 1 / 5000 * μ := mul_le_mul_of_nonneg_right hρ hμ
  have p2 : 0 ≤ ε * μ := mul_nonneg hε hμ
  rw [abs_le] at a0 b1 ab b0
  have k1 : 1 / 4 * (O0 + A0) ≤ l * (O0 + A0) := by nlinarith only [r1, l1, hρ]
  have k2 : 1 / 4 * (O1 + B1) ≤ l' * (O1 + B1) := by nlinarith only [r2, l1', hρ]
  have x1 : -(8 * μ) ≤ O0 + A0 := by linarith only [hμ, a0, b1, ab, b0, s1, s2, p0, p1, k1, k2]
  have x2 : -(8 * μ) ≤ O1 + B1 := by linarith
  have ρ0 : 0 ≤ ρ := hε.trans hερ
  have m1 : l * -(O0 + A0) ≤ 2 * ρ * (8 * μ) := mul_le_mul l1 (by linarith) (by linarith only [r1]) (by linarith only [hε, hερ])
  have m2 : l' * -(O1 + B1) ≤ 2 * ρ * (8 * μ) := mul_le_mul l1' (by linarith only [hμ, a0, b1, ab, b0, s1, s2, p0, p1, k1, k2])
    (by linarith only [r2]) (by linarith only [hε, hερ])
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩,
    abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith only [r1, r2, s1, s2, p0, m1, m2, a0.1, b1.1, ab.2]

/-- The row of a highest point in the direction `(1, 1)`. -/
theorem Rows.top {X Y H : ι → ℝ} {t b t' b' O0 O1 A0 A1 B0 B1 κ ρ μ : ℝ}
    (h : Rows X Y H t b O0 O1 A0 A1 B0 B1 (t' * (1 + A0) + b' * B0) (t' * A1 + b' * (1 + B1)))
    {i : ι} (hX : 0 ≤ X i ∧ X i ≤ 1) (hY : 0 ≤ Y i ∧ Y i ≤ 1) (hH : κ ≤ H i ∧ H i ≤ 1) (hκ : 0 < κ)
    (hi : ∀ j, X j + Y j + (t + b) * H j ≤ X i + Y i + (t + b) * H i) (hρ : ρ ≤ κ / 5000) (hρ1 : ρ ≤ 1 / 5000) (hμ : 0 < μ)
    (ht' : |t'| ≤ ρ) (hb' : |b'| ≤ ρ)
    (a0 : |A0| ≤ 80 * (ρ * μ)) (b1 : |B1| ≤ 80 * (ρ * μ)) (a1 : |A1| ≤ 80 * (ρ * μ)) (b0 : |B0| ≤ 80 * (ρ * μ))
    (o0 : |O0| ≤ 100 * (ρ * μ)) (o1 : |O1| ≤ 100 * (ρ * μ)) : (t' - t) + (b' - b) ≤ μ / 4 := by
  have ρ0 : 0 ≤ ρ := (abs_nonneg _).trans ht'
  have p0 : 0 ≤ ρ * μ := mul_nonneg ρ0 hμ.le
  obtain ⟨j, hj⟩ := h 1 1 i
  have hj' := hj.trans (le_of_eq_of_le (by ring) (hi j))
  have s1 : |A0 + A1| ≤ 160 * (ρ * μ) := by rw [abs_le] at *; constructor <;> linarith only [a0, a1]
  have s2 : |B0 + B1| ≤ 160 * (ρ * μ) := by rw [abs_le] at *; constructor <;> linarith only [b1, b0]
  have c1 := abs_le.1 (mb (abs_le.2 ⟨by linarith only [hX], hX.2⟩ : |X i| ≤ 1) s1)
  have c2 := abs_le.1 (mb (abs_le.2 ⟨by linarith only [hY], hY.2⟩ : |Y i| ≤ 1) s2)
  have hH1 : |H i| ≤ 1 := abs_le.2 ⟨by linarith only [hH, hκ], hH.2⟩
  have c3 := abs_le.1 (mb hH1 (mb (ht'.trans hρ1) s1))
  have c4 := abs_le.1 (mb hH1 (mb (hb'.trans hρ1) s2))
  have o0' := abs_le.1 o0
  have o1' := abs_le.1 o1
  have key : H i * ((t' - t) + (b' - b)) ≤ 600 * (ρ * μ) := by linarith only [p0, hj', c1.1, c2.1, c3.1, c4.1, o0'.1, o1'.1]
  have p1 : ρ * μ ≤ κ / 5000 * μ := mul_le_mul_of_nonneg_right hρ hμ.le
  by_contra hcon
  push Not at hcon
  have : κ * (μ / 4) ≤ H i * ((t' - t) + (b' - b)) := mul_le_mul hH.1 hcon.le (by positivity) (by linarith only [hH, hκ])
  linarith only [key, p1, this, mul_pos hκ hμ]

/-- **The second-order step.** The third edge cannot turn toward the outside of the first one: its end would leave the picture, or the
shadow of the first edge would have to become longer. -/
theorem Rows.no_drop {X Y H : ι → ℝ} {t b t' b' O0 O1 A0 A1 B0 B1 ε ρ μ g v v' : ℝ}
    (h : Rows X Y H t b O0 O1 A0 A1 B0 B1 (t' * (1 + A0) + b' * B0) (t' * A1 + b' * (1 + B1)))
    (h0 : ∀ i, 0 ≤ X i ∧ 0 ≤ Y i ∧ 0 ≤ H i) (hH : ∀ i, H i ≤ 1) (ha : ∃ i, X i = 0 ∧ Y i = 0 ∧ H i = 0)
    (he : ∃ i, X i = 0 ∧ Y i = 0 ∧ H i = 1) (r1 : O0 + A0 ≤ 0)
    (hερ : ε ≤ ρ) (hρ : ρ ≤ 1 / 5000) (hμ : 0 < μ) (hg0 : g ≤ 0) (hg : |g| ≤ ε) (ht : |t| ≤ ε) (hb : |b| ≤ ε) (ht' : |t'| ≤ ε)
    (hb' : |b'| ≤ ε) (hS : |b' - b| ≤ μ) (hD : t' - t ≤ -(μ / 2)) (hA0 : |A0| ≤ ε)
    (a0 : |A0| ≤ 80 * (ρ * μ)) (a1 : |A1| ≤ 80 * (ρ * μ)) (b0 : |B0| ≤ 80 * (ρ * μ)) (o0 : |O0| ≤ 100 * (ρ * μ))
    (hv : 9 / 10 ≤ v ∧ v ≤ 11 / 10) (hvv : |v - v'| ≤ 10 * (ε * μ))
    (hG : (1 + A0) ^ 2 * (1 - (t - g + g * b) ^ 2 * v) + 2 * (1 + A0) * A1 * (g - (t - g + g * b) * (b - g + g * t) * v)
      + A1 ^ 2 * (1 - (b - g + g * t) ^ 2 * v) = 1 - (t' - g + g * b') ^ 2 * v') : False := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hg
  have ρ0 : 0 ≤ ρ := ε0.trans hερ
  have p0 : 0 ≤ ρ * μ := mul_nonneg ρ0 hμ.le
  have p1 : ρ * μ ≤ 1 / 5000 * μ := mul_le_mul_of_nonneg_right hρ hμ.le
  have c1 := abs_le.1 (mb (ht'.trans (hερ.trans hρ)) a0)
  have c2 := abs_le.1 (mb (hb'.trans (hερ.trans hρ)) b0)
  have o0' := abs_le.1 o0
  -- the end of the third edge
  have hT : min t 0 ≤ O0 + (t' * (1 + A0) + b' * B0) := by
    obtain ⟨i, e0, e1, e2⟩ := he
    obtain ⟨j, hj⟩ := h (-1) 0 i
    rw [e0, e1, e2] at hj
    obtain ⟨x0, -, z0⟩ := h0 j
    have : min t 0 ≤ t * H j := by
      rcases le_total t 0 with k | k
      · rw [min_eq_left k]; nlinarith only [k, hH j]
      · rw [min_eq_right k]; exact mul_nonneg k z0
    linarith only [hj, x0, this]
  have ht0 : 0 < t := by
    by_contra hcon
    push Not at hcon
    rw [min_eq_left hcon] at hT
    linarith only [hμ, hD, p1, c1, c2, o0', hT]
  rw [min_eq_right ht0.le] at hT
  have hO : 0 ≤ O0 := by
    obtain ⟨i, e0, e1, e2⟩ := ha
    obtain ⟨j, hj⟩ := h (-1) 0 i
    rw [e0, e1, e2] at hj
    obtain ⟨x0, -, z0⟩ := h0 j
    have := mul_nonneg ht0.le z0
    linarith only [hj, x0, this]
  have hA : A0 ≤ 0 := by linarith only [r1, hO]
  have t1 : -(μ / 8) ≤ t' := by linarith only [hμ, p1, c1, c2, o0', hT]
  obtain ⟨r, hr⟩ : ∃ r, r = t - g + g * b := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r, r = t' - g + g * b' := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ r, r = b - g + g * t := ⟨_, rfl⟩
  rw [← hr, ← hr', ← hs] at hG
  have hε1 : ε ≤ 1 / 5000 := hερ.trans hρ
  have gb := abs_le.1 (mb hg hS)
  have b2 := abs_le.1 hb
  have b2' := abs_le.1 hb'
  have r0 : t + -g / 2 ≤ r := by rw [hr]; nlinarith only [hg0, b2.2, hε1]
  have r0' : -(μ / 8) ≤ r' := by rw [hr']; nlinarith only [hg0, b2'.2, hε1, t1]
  have eμ : ε * μ ≤ 1 / 5000 * μ := mul_le_mul_of_nonneg_right hε1 hμ.le
  have rr : 2 / 5 * μ ≤ r - r' := by rw [hr, hr']; linarith only [hD, eμ, gb.2, gb.1]
  have rpos : 11 / 40 * μ ≤ r := by linarith only [hg0, hD, p1, c1, c2, o0', hT, ht0, r0]
  have r00 : 0 < r := by linarith only [hg0, ht0, r0]
  have rsum : 1 / 2 * r ≤ r + r' := by linarith only [hg0, hD, p1, c1, c2, o0', hT, ht0, r0, r0']
  have rle : r ≤ 3 * ε := by
    have := abs_le.1 (mb hg hb)
    have := abs_le.1 ht
    have := abs_le.1 hg
    have : ε * ε ≤ 1 / 5000 * ε := mul_le_mul_of_nonneg_right hε1 ε0
    rw [hr]; linarith
  have sle : |s| ≤ 3 * ε := by
    have := abs_le.1 (mb hg ht)
    have := abs_le.1 hg
    have : ε * ε ≤ 1 / 5000 * ε := mul_le_mul_of_nonneg_right hε1 ε0
    rw [hs, abs_le]; constructor <;> linarith
  have mr : 0 < μ * r := mul_pos hμ r00
  -- the heights drop
  have d1 : 1 / 5 * (μ * r) ≤ r ^ 2 - r' ^ 2 := by
    have := mul_le_mul rr rsum (by positivity) (by linarith only [hμ, hD, hr, hr', gb, eμ])
    nlinarith only [this]
  have d2 : r' ^ 2 ≤ r ^ 2 := by linarith only [mr, d1]
  have d3 : |r' ^ 2 * (v - v')| ≤ 1 / 1000 * (μ * r) := by
    have k1 : |r' ^ 2| ≤ r * (3 * ε) := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [d2, rle, r00]
    have k2 := mb k1 hvv
    have k3 : ε * ε ≤ 1 / 5000 * (1 / 5000) := mul_le_mul hε1 hε1 ε0 (by norm_num)
    have k4 := mul_le_mul_of_nonneg_right k3 mr.le
    linarith only [mr, k2, k4]
  have d4 : 17 / 100 * (μ * r) ≤ r ^ 2 * v - r' ^ 2 * v' := by
    have k1 := mul_le_mul_of_nonneg_left hv.1 (sub_nonneg.2 d2)
    have := (abs_le.1 d3).1
    linarith only [mr, d1, k1, this]
  -- the first edge does not get longer
  have rs : |r * s * v| ≤ r := by
    have k := mb (mb (le_of_eq (abs_of_pos r00)) sle) (abs_le.2 ⟨by linarith only [hερ, hρ, hg0, hv, ht0, r0, rle], hv.2⟩ : |v| ≤ 11 / 10)
    nlinarith only [k, hε1, r00]
  have gx : |g - r * s * v| ≤ 3 * r := by
    have := abs_le.1 rs
    rw [abs_le]; constructor <;> linarith only [ht0, r0, this, hg0]
  have f1 : |1 + A0| ≤ 1 := by
    have := abs_le.1 hA0
    rw [abs_le]; constructor <;> linarith only [hερ, hρ, hg0, ht0, r0, rle, this, r1, hO]
  have k5 := (abs_le.1 (mb (mb f1 a1) gx)).2
  have p2 : ρ * μ * r ≤ 1 / 5000 * (μ * r) := by nlinarith only [mul_le_mul_of_nonneg_right hρ mr.le]
  have v0 : 0 ≤ v := by linarith only [hερ, hρ, hg0, hv, ht0, r0, rle]
  have k6 : A1 ^ 2 * (1 - s ^ 2 * v) ≤ 1 / 100 * (μ * r) := by
    have q1 : A1 ^ 2 * (1 - s ^ 2 * v) ≤ A1 ^ 2 := by nlinarith only [mul_nonneg (sq_nonneg A1) (mul_nonneg (sq_nonneg s) v0)]
    have q2 : A1 ^ 2 ≤ (80 * (ρ * μ)) * (80 * (ρ * μ)) := by
      have := (abs_le.1 (mb a1 a1)).2
      linarith only [this]
    have q3 : ρ * μ * (ρ * μ) ≤ 1 / 5000 * μ * (1 / 5000 * μ) := mul_le_mul p1 p1 p0 (by positivity)
    have q4 : μ * μ ≤ 4 * (μ * r) := by nlinarith only [rpos, hμ]
    linarith only [mr, q1, q2, q3, q4]
  have k7 : (1 + A0) ^ 2 * (1 - r ^ 2 * v) ≤ 1 - r ^ 2 * v := by
    have q0 : r ^ 2 * v ≤ 1 := by
      have := mul_le_mul rle rle r00.le (by linarith only [hg0, ht0, r0, rle])
      have : ε * ε ≤ 1 / 5000 * (1 / 5000) := mul_le_mul hε1 hε1 ε0 (by norm_num)
      nlinarith only [this, ‹r * r ≤ _›, hv.2, sq_nonneg r]
    have q1 : (1 + A0) ^ 2 ≤ 1 := by
      have := abs_le.1 hA0
      nlinarith only [this.1, hA, hε1]
    exact mul_le_of_le_one_left (by linarith) q1
  nlinarith only [hG, k5, k6, k7, d4, p2, mr]

/-- **The picture is rigid.** Lengths are divided by `N`. -/
theorem core {X Y H : ι → ℝ} {t b t' b' O0 O1 A0 A1 B0 B1 ε κ ν g : ℝ}
    (h : Rows X Y H t b O0 O1 A0 A1 B0 B1 (t' * (1 + A0) + b' * B0) (t' * A1 + b' * (1 + B1)))
    (h0 : ∀ i, 0 ≤ X i ∧ 0 ≤ Y i ∧ 0 ≤ H i) (hc0 : ∀ i, X i + ν * (Y i + H i) ≤ 1) (hc1 : ∀ i, Y i + ν * (X i + H i) ≤ 1)
    (hH : ∀ i, H i ≤ 1) (ha : ∃ i, X i = 0 ∧ Y i = 0 ∧ H i = 0)
    (he0 : ∃ i, X i = 1 ∧ Y i = 0 ∧ H i = 0) (he1 : ∃ i, X i = 0 ∧ Y i = 1 ∧ H i = 0) (he2 : ∃ i, X i = 0 ∧ Y i = 0 ∧ H i = 1)
    (hν : 0 < ν) (hκ : 0 < κ) (hε : ε ≤ ν * κ / 5000)
    (ht : ∃ i, κ ≤ H i ∧ ∀ j, X j + Y j + (t + b) * H j ≤ X i + Y i + (t + b) * H i)
    (hg0 : g ≤ 0) (hg : |g| ≤ ε) (t0 : |t| ≤ ε) (b0 : |b| ≤ ε) (t1 : |t'| ≤ ε) (b1 : |b'| ≤ ε)
    (a00 : |A0| ≤ ε) (a01 : |A1| ≤ ε) (b00 : |B0| ≤ ε) (b01 : |B1| ≤ ε)
    (hG0 : (1 + A0) ^ 2 * (1 - (t - g + g * b) ^ 2 * (len g t b)⁻¹)
      + 2 * (1 + A0) * A1 * (g - (t - g + g * b) * (b - g + g * t) * (len g t b)⁻¹)
      + A1 ^ 2 * (1 - (b - g + g * t) ^ 2 * (len g t b)⁻¹) = 1 - (t' - g + g * b') ^ 2 * (len g t' b')⁻¹)
    (hG1 : (1 + B1) ^ 2 * (1 - (b - g + g * t) ^ 2 * (len g t b)⁻¹)
      + 2 * (1 + B1) * B0 * (g - (t - g + g * b) * (b - g + g * t) * (len g t b)⁻¹)
      + B0 ^ 2 * (1 - (t - g + g * b) ^ 2 * (len g t b)⁻¹) = 1 - (b' - g + g * t') ^ 2 * (len g t' b')⁻¹)
    (hG2 : (1 + A0) * B0 * (1 - (t - g + g * b) ^ 2 * (len g t b)⁻¹)
      + ((1 + A0) * (1 + B1) + A1 * B0) * (g - (t - g + g * b) * (b - g + g * t) * (len g t b)⁻¹)
      + A1 * (1 + B1) * (1 - (b - g + g * t) ^ 2 * (len g t b)⁻¹)
      = g - (t' - g + g * b') * (b' - g + g * t') * (len g t' b')⁻¹) :
    (A0 = 0 ∧ A1 = 0 ∧ B0 = 0 ∧ B1 = 0) ∧ (t' = t ∧ b' = b) ∧ O0 = 0 ∧ O1 = 0 := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hg
  have ν1 : ν ≤ 1 := by
    obtain ⟨i, e0, e1, e2⟩ := he1
    have := hc0 i
    rw [e0, e1, e2] at this
    linarith only [this]
  obtain ⟨i, hi, hit⟩ := ht
  have κ1 : κ ≤ 1 := hi.trans (hH i)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ε / ν := ⟨_, rfl⟩
  have ρκ : ρ ≤ κ / 5000 := by rw [hρ, div_le_iff₀ hν]; linarith only [hε]
  have ρ1 : ρ ≤ 1 / 5000 := by linarith only [κ1, ρκ]
  have ερ : ε ≤ ρ := by rw [hρ, le_div_iff₀ hν]; exact mul_le_of_le_one_right ε0 ν1
  have ε1 : ε ≤ 1 / 100 := by linarith only [κ1, ρκ, ερ]
  have εν : ε ≤ ν / 2 := by nlinarith only [hε, κ1, hν]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (max (max |A0| |A1|) (max |B0| |B1|)) (max |t' - t| |b' - b|) := ⟨_, rfl⟩
  have m1 : |A0| ≤ μ := by rw [hμ]; simp
  have m2 : |A1| ≤ μ := by rw [hμ]; simp
  have m3 : |B0| ≤ μ := by rw [hμ]; simp
  have m4 : |B1| ≤ μ := by rw [hμ]; simp
  have m5 : |t' - t| ≤ μ := by rw [hμ]; simp
  have m6 : |b' - b| ≤ μ := by rw [hμ]; simp
  have μ0 : 0 ≤ μ := (abs_nonneg _).trans m1
  have hv := inv_len_bounds ε1 hg t0 b0
  have hvv := inv_len_sub ε1 hg t0 b0 t1 b1 m5 m6
  have hva : |(len g t b)⁻¹| ≤ 11 / 10 := abs_le.2 ⟨by linarith only [hv], hv.2⟩
  have e2 : ε * ε ≤ 1 / 100 * ε := mul_le_mul_of_nonneg_right ε1 ε0
  have hb3 : ∀ {x y : ℝ}, |x| ≤ ε → |y| ≤ ε → |x - g + g * y| ≤ 3 * ε := by
    intro x y hx hy
    have k1 := abs_le.1 (mb hg hy)
    have k2 := abs_le.1 hg
    have k3 := abs_le.1 hx
    rw [abs_le]; constructor <;> linarith only [hg0, ε0, e2, k1, k3, k2]
  have hd3 : ∀ {x y x' y' : ℝ}, |x' - x| ≤ μ → |y' - y| ≤ μ → |(x - g + g * y) - (x' - g + g * y')| ≤ 2 * μ := by
    intro x y x' y' hx hy
    have k1 := abs_le.1 (mb (hg.trans ε1) hy)
    have k3 := abs_le.1 hx
    rw [abs_le]; constructor <;> linarith only [μ0, k1, k3]
  have r0 := hb3 t0 b0
  have s0 := hb3 b0 t0
  have r1 := hb3 t1 b1
  have s1 := hb3 b1 t1
  have rd := hd3 m5 m6
  have sd := hd3 m6 m5
  have x00 := prod_small ε1 ε0 r0 r0 hva
  have x01 := prod_small ε1 ε0 r0 s0 hva
  have x11 := prod_small ε1 ε0 s0 s0 hva
  have y00 := prod_diff ε1 ε0 μ0 r0 r1 r1 rd rd hva hvv
  have y01 := prod_diff ε1 ε0 μ0 s0 r1 s1 rd sd hva hvv
  have y11 := prod_diff ε1 ε0 μ0 s0 s1 s1 sd sd hva hvv
  simp only [← sq] at x00 x11 y00 y11
  have a0 := gram_diag ε1 a00 m1 a01 m2 hg x00 x01 x11 y00 hG0
  have b1' := gram_diag ε1 b01 m4 b00 m3 hg x11 x01 x00 y11 hG1
  have ab := gram_cross ε1 a00 m1 a01 m2 m3 b01 m4 hg x00 x01 x11 y01 hG2
  obtain ⟨p1, l, -, l1, q1⟩ := h.end0 h0 hc0 he0 hν ν1 t0 b0 εν
  obtain ⟨p2, l', -, l1', q2⟩ := h.swap.end0 (fun i => ⟨(h0 i).2.1, (h0 i).1, (h0 i).2.2⟩) hc1
    (he1.imp fun i hi => ⟨hi.2.1, hi.1, hi.2.2⟩) hν ν1 b0 t0 εν
  rw [← hρ] at l1 l1'
  obtain ⟨z1, z2, z3, z4⟩ := ends_small ε0 ερ ρ1 μ0 a0 b1' ab m3 p1 p2 l1 l1' q1 q2
  have ρ0 : 0 ≤ ρ := ε0.trans ερ
  have eμ : ε * μ ≤ ρ * μ := mul_le_mul_of_nonneg_right ερ μ0
  have ρμ : ρ * μ ≤ 1 / 5000 * μ := mul_le_mul_of_nonneg_right ρ1 μ0
  have ρμ0 : 0 ≤ ρ * μ := mul_nonneg ρ0 μ0
  have a0' : |A0| ≤ 80 * (ρ * μ) := by linarith only [a0, eμ, ρμ0]
  have b1'' : |B1| ≤ 80 * (ρ * μ) := by linarith only [b1', eμ, ρμ0]
  rcases μ0.eq_or_lt with μz | μp
  · rw [← μz] at m1 m2 m3 m4 m5 m6 z3 z4
    rw [mul_zero, mul_zero] at z3 z4
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact abs_nonpos_iff.1 m1
    · exact abs_nonpos_iff.1 m2
    · exact abs_nonpos_iff.1 m3
    · exact abs_nonpos_iff.1 m4
    · exact sub_eq_zero.1 (abs_nonpos_iff.1 m5)
    · exact sub_eq_zero.1 (abs_nonpos_iff.1 m6)
    · exact abs_nonpos_iff.1 z3
    · exact abs_nonpos_iff.1 z4
  exfalso
  have hX : X i ≤ 1 := by
    have := mul_nonneg hν.le (add_nonneg (h0 i).2.1 (h0 i).2.2)
    have := hc0 i
    linarith
  have hY : Y i ≤ 1 := by
    have := mul_nonneg hν.le (add_nonneg (h0 i).1 (h0 i).2.2)
    have := hc1 i
    linarith
  have hs := h.top ⟨(h0 i).1, hX⟩ ⟨(h0 i).2.1, hY⟩ ⟨hi, hH i⟩ hκ hit ρκ ρ1 μp (t1.trans ερ) (b1.trans ερ) a0' b1'' z1 z2 z3 z4
  have hor : t' - t ≤ -(μ / 2) ∨ b' - b ≤ -(μ / 2) := by
    by_contra! hcon
    have k1 : |t' - t| < μ := abs_lt.2 ⟨by linarith only [μp, hcon.1], by linarith only [μp, hs, hcon.2]⟩
    have k2 : |b' - b| < μ := abs_lt.2 ⟨by linarith only [μp, hcon.2], by linarith only [μp, hs, hcon.1]⟩
    have : μ < μ := by
      conv_lhs => rw [hμ]
      refine max_lt (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)) (max_lt k1 k2) <;> linarith only [a0, eμ, ρμ, μp, z1, z2, b1']
    exact lt_irrefl _ this
  rcases hor with hD | hD
  · exact h.no_drop h0 hH ha he2 p1 ερ ρ1 μp hg0 hg t0 b0 t1 b1 m6 hD a00 a0' z1 z2 z3 hv hvv hG0
  · refine Rows.no_drop (X := Y) (Y := X) (H := H) (t := b) (b := t) (t' := b') (b' := t') (O0 := O1) (O1 := O0) (A0 := B1) (A1 := B0)
      (B0 := A1) (B1 := A0) (g := g) (v := (len g t b)⁻¹) (v' := (len g t' b')⁻¹) ?_ (fun i => ⟨(h0 i).2.1, (h0 i).1, (h0 i).2.2⟩) hH
      (ha.imp fun i hi => ⟨hi.2.1, hi.1, hi.2.2⟩)
      (he2.imp fun i hi => ⟨hi.2.1, hi.1, hi.2.2⟩) p2 ερ ρ1 μp hg0 hg b0 t0 b1 t1 m5 hD b01 b1'' z2 z1 z4 hv hvv (by linear_combination hG1)
    have := h.swap
    rwa [add_comm (t' * (1 + A0)), add_comm (t' * A1)] at this

/-! ## From the poses to the picture -/

/-- Coordinates in a basis of the plane that is almost orthonormal. -/
theorem solve2 {e0 e1 f0 f1 z0 z1 a : ℝ} (he : 99 / 100 ≤ e0 ^ 2 + e1 ^ 2 ∧ e0 ^ 2 + e1 ^ 2 ≤ 1)
    (hf : 99 / 100 ≤ f0 ^ 2 + f1 ^ 2 ∧ f0 ^ 2 + f1 ^ 2 ≤ 1) (hef : |e0 * f0 + e1 * f1| ≤ 1 / 20)
    (h0 : |z0 * e0 + z1 * e1| ≤ a) (h1 : |z0 * f0 + z1 * f1| ≤ a) :
    ∃ x y, z0 = x * e0 + y * f0 ∧ z1 = x * e1 + y * f1 ∧ |x| ≤ 2 * a ∧ |y| ≤ 2 * a := by
  have a0 : 0 ≤ a := (abs_nonneg _).trans h0
  obtain ⟨d, hd⟩ : ∃ d, d = e0 * f1 - e1 * f0 := ⟨_, rfl⟩
  have hd2 : 9 / 10 ≤ d ^ 2 := by
    have k1 : d ^ 2 = (e0 ^ 2 + e1 ^ 2) * (f0 ^ 2 + f1 ^ 2) - (e0 * f0 + e1 * f1) ^ 2 := by rw [hd]; ring
    have k2 := (abs_le.1 (mb hef hef)).2
    have k3 := mul_le_mul he.1 hf.1 (by norm_num) (by linarith only [he.1])
    linarith only [k1, k2, k3]
  have hd0 : d ≠ 0 := by rintro rfl; norm_num at hd2
  have e' : |e0 ^ 2 + e1 ^ 2| ≤ 1 := abs_le.2 ⟨by linarith only [he], he.2⟩
  have f' : |f0 ^ 2 + f1 ^ 2| ≤ 1 := abs_le.2 ⟨by linarith only [hf], hf.2⟩
  have dp : 0 < d ^ 2 := by linarith only [hd2]
  refine ⟨(z0 * f1 - z1 * f0) / d, (z1 * e0 - z0 * e1) / d, ?_, ?_, ?_, ?_⟩
  · field_simp; rw [hd]; ring
  · field_simp; rw [hd]; ring
  · have k : (z0 * f1 - z1 * f0) / d = ((z0 * e0 + z1 * e1) * (f0 ^ 2 + f1 ^ 2) - (z0 * f0 + z1 * f1) * (e0 * f0 + e1 * f1)) / d ^ 2 := by
      field_simp; rw [hd]; ring
    rw [k, abs_div, abs_of_pos dp, div_le_iff₀ dp]
    have k1 := abs_le.1 (mb h0 f')
    have k2 := abs_le.1 (mb h1 hef)
    have : 2 * a * (9 / 10) ≤ 2 * a * d ^ 2 := mul_le_mul_of_nonneg_left hd2 (by linarith only [a0])
    rw [abs_le]; constructor <;> linarith only [a0, k1, k2, this]
  · have k : (z1 * e0 - z0 * e1) / d = ((z0 * f0 + z1 * f1) * (e0 ^ 2 + e1 ^ 2) - (z0 * e0 + z1 * e1) * (e0 * f0 + e1 * f1)) / d ^ 2 := by
      field_simp; rw [hd]; ring
    rw [k, abs_div, abs_of_pos dp, div_le_iff₀ dp]
    have k1 := abs_le.1 (mb h1 e')
    have k2 := abs_le.1 (mb h0 hef)
    have : 2 * a * (9 / 10) ≤ 2 * a * d ^ 2 := mul_le_mul_of_nonneg_left hd2 (by linarith only [a0])
    rw [abs_le]; constructor <;> linarith only [a0, k1, k2, this]

/-- Three unit vectors with the products `g`; the first two are almost parallel to the screen. Then the shadow of the third one is small in the
basis of the other two shadows, and the heights of the first two are determined by its coordinates `t`, `b`. -/
theorem pose {e0 e1 h0 f0 f1 h1 k0 k1 h2 g η : ℝ} (hη : η ≤ 1 / 100) (hg : |g| ≤ η) (hh0 : |h0| ≤ η) (hh1 : |h1| ≤ η)
    (ee : e0 * e0 + e1 * e1 + h0 * h0 = 1) (ff : f0 * f0 + f1 * f1 + h1 * h1 = 1) (kk : k0 * k0 + k1 * k1 + h2 * h2 = 1)
    (ef : e0 * f0 + e1 * f1 + h0 * h1 = g) (ek : e0 * k0 + e1 * k1 + h0 * h2 = g) (fk : f0 * k0 + f1 * k1 + h1 * h2 = g) :
    (99 / 100 ≤ e0 ^ 2 + e1 ^ 2 ∧ e0 ^ 2 + e1 ^ 2 ≤ 1) ∧ (99 / 100 ≤ f0 ^ 2 + f1 ^ 2 ∧ f0 ^ 2 + f1 ^ 2 ≤ 1) ∧
    |e0 * f0 + e1 * f1| ≤ 1 / 20 ∧ ∃ t b, k0 = t * e0 + b * f0 ∧ k1 = t * e1 + b * f1 ∧ |t| ≤ 4 * η ∧ |b| ≤ 4 * η ∧
      h0 * h0 = (t - g + g * b) ^ 2 * (len g t b)⁻¹ ∧ h0 * h1 = (t - g + g * b) * (b - g + g * t) * (len g t b)⁻¹ ∧
      h1 * h1 = (b - g + g * t) ^ 2 * (len g t b)⁻¹ := by
  have η0 : 0 ≤ η := (abs_nonneg _).trans hg
  have hh2 : |h2| ≤ 1 := by rw [abs_le_one_iff_mul_self_le_one]; linarith only [kk, mul_self_nonneg k0, mul_self_nonneg k1]
  have c1 := (abs_le.1 (mb hh0 hh0)).2
  have c2 := (abs_le.1 (mb hh1 hh1)).2
  have c3 := abs_le.1 (mb hh0 hh1)
  have c4 := abs_le.1 (mb hh0 hh2)
  have c5 := abs_le.1 (mb hh1 hh2)
  have g' := abs_le.1 hg
  have η2 : η * η ≤ 1 / 100 * (1 / 100) := mul_le_mul hη hη η0 (by norm_num)
  have E : 99 / 100 ≤ e0 ^ 2 + e1 ^ 2 ∧ e0 ^ 2 + e1 ^ 2 ≤ 1 := by
    constructor <;> linarith only [ee, c1, η2, mul_self_nonneg h0]
  have F : 99 / 100 ≤ f0 ^ 2 + f1 ^ 2 ∧ f0 ^ 2 + f1 ^ 2 ≤ 1 := by
    constructor <;> linarith only [ff, c2, η2, mul_self_nonneg h1]
  have EF : |e0 * f0 + e1 * f1| ≤ 1 / 20 := by rw [abs_le]; constructor <;> linarith only [hη, ef, c3, g', η2]
  obtain ⟨t, b, q0, q1, ht, hb⟩ := solve2 (z0 := k0) (z1 := k1) (a := 2 * η) E F EF
    (by rw [abs_le]; constructor <;> linarith only [ek, c4, g']) (by rw [abs_le]; constructor <;> linarith only [fk, c5, g'])
  refine ⟨E, F, EF, t, b, q0, q1, by linarith only [ht], by linarith only [hb], ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = h2 - t * h0 - b * h1 := ⟨_, rfl⟩
  have u0 : c * h0 = -(t - g + g * b) := by
    rw [hc]; rw [q0, q1] at ek; linear_combination ek - t * ee - b * ef
  have u1 : c * h1 = -(b - g + g * t) := by
    rw [hc]; rw [q0, q1] at fk; linear_combination fk - t * ef - b * ff
  have u2 : c * h2 = 1 - t * g - b * g := by
    rw [hc]
    have a1 : k0 * k0 + k1 * k1 = t * (e0 * k0 + e1 * k1) + b * (f0 * k0 + f1 * k1) := by
      linear_combination k0 * q0 + k1 * q1
    linear_combination kk - a1 - t * ek - b * fk
  have u : c ^ 2 = len g t b := by
    have : c ^ 2 = c * h2 - t * (c * h0) - b * (c * h1) := by
      have : c ^ 2 = c * c := sq c
      rw [this]; nth_rewrite 2 [hc]; ring
    rw [this, u0, u1, u2, len]; ring
  have hl : 0 < len g t b := by
    have ht1 : |t| ≤ 1 / 20 := by linarith only [hη, ht]
    have hb1 : |b| ≤ 1 / 20 := by linarith only [hη, hb]
    have hg1 : |g| ≤ 1 / 20 := by linarith only [hη, hg]
    have k1 := abs_le.1 (mb ht1 hg1)
    have k2 := abs_le.1 (mb hb1 hg1)
    have k3 := abs_le.1 (mb (mb ht1 hb1) hg1)
    unfold len
    linarith only [k1.2, k2.2, k3.1, sq_nonneg t, sq_nonneg b]
  refine ⟨?_, ?_, ?_⟩ <;> rw [eq_mul_inv_iff_mul_eq₀ hl.ne', ← u]
  · linear_combination (c * h0 - (t - g + g * b)) * u0
  · linear_combination c * h1 * u0 - (t - g + g * b) * u1
  · linear_combination (c * h1 - (b - g + g * t)) * u1

/-- A vector orthogonal to three unit vectors that are almost orthogonal to each other. -/
theorem eq_zero_of_orth {a0 a1 a2 b0 b1 b2 c0 c1 c2 g x0 x1 x2 : ℝ} (hg : |g| ≤ 1 / 100) (aa : a0 * a0 + a1 * a1 + a2 * a2 = 1)
    (bb : b0 * b0 + b1 * b1 + b2 * b2 = 1) (cc : c0 * c0 + c1 * c1 + c2 * c2 = 1) (ab : a0 * b0 + a1 * b1 + a2 * b2 = g)
    (ac : a0 * c0 + a1 * c1 + a2 * c2 = g) (bc : b0 * c0 + b1 * c1 + b2 * c2 = g) (ha : x0 * a0 + x1 * a1 + x2 * a2 = 0)
    (hb : x0 * b0 + x1 * b1 + x2 * b2 = 0) (hc : x0 * c0 + x1 * c1 + x2 * c2 = 0) : x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, d = a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0) := ⟨_, rfl⟩
  have h : d ^ 2 = 1 - 3 * g ^ 2 + 2 * g ^ 3 := by
    have : d ^ 2 = (a0 * a0 + a1 * a1 + a2 * a2) * ((b0 * b0 + b1 * b1 + b2 * b2) * (c0 * c0 + c1 * c1 + c2 * c2)
        - (b0 * c0 + b1 * c1 + b2 * c2) ^ 2) - (a0 * b0 + a1 * b1 + a2 * b2) * ((a0 * b0 + a1 * b1 + a2 * b2)
        * (c0 * c0 + c1 * c1 + c2 * c2) - (b0 * c0 + b1 * c1 + b2 * c2) * (a0 * c0 + a1 * c1 + a2 * c2))
        + (a0 * c0 + a1 * c1 + a2 * c2) * ((a0 * b0 + a1 * b1 + a2 * b2) * (b0 * c0 + b1 * c1 + b2 * c2)
        - (b0 * b0 + b1 * b1 + b2 * b2) * (a0 * c0 + a1 * c1 + a2 * c2)) := by rw [hd]; ring
    rw [this, aa, bb, cc, ab, ac, bc]; ring
  have hd0 : d ≠ 0 := by
    rintro rfl
    have k1 := abs_le.1 (mb hg hg)
    have k2 := abs_le.1 (mb hg (mb hg hg))
    linarith only [h, k1.2, k2.1]
  refine ⟨?_, ?_, ?_⟩ <;> refine (mul_eq_zero.1 ?_).resolve_right hd0 <;> rw [hd]
  · linear_combination (b1 * c2 - b2 * c1) * ha + (c1 * a2 - c2 * a1) * hb + (a1 * b2 - a2 * b1) * hc
  · linear_combination (b2 * c0 - b0 * c2) * ha + (c2 * a0 - c0 * a2) * hb + (a2 * b0 - a0 * b2) * hc
  · linear_combination (b0 * c1 - b1 * c0) * ha + (c0 * a1 - c1 * a0) * hb + (a0 * b1 - a1 * b0) * hc

/-! ## Poses -/

theorem inner_pose {R : M₃} (hR : R ∈ SO3) (x y : ℝ³) :
    (sh R x) 0 * (sh R y) 0 + (sh R x) 1 * (sh R y) 1 + ⟪view R, x⟫ * ⟪view R, y⟫ = ⟪x, y⟫ := by
  have e : ∀ z, ⟪view R, z⟫ = (R.toEuclideanLin z) 2 := fun z => by
    rw [real_inner_comm, view, inner_transpose, inner3]; simp
  have h : ⟪R.toEuclideanLin x, R.toEuclideanLin y⟫ = ⟪x, y⟫ := by
    rw [← inner_transpose, ← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hR]; simp
  rw [← h, e, e, inner3 (R.toEuclideanLin x)]
  simp [sh, proj_xy]

theorem abs_le_of_unit {x : ℝ³} (h : ⟪x, x⟫ = 1) (i : Fin 3) : |x i| ≤ 1 := by
  rw [inner3] at h
  rw [abs_le_one_iff_mul_self_le_one]
  fin_cases i <;> simp <;> linarith only [h, mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

theorem abs_row_le {a b c x y z δ : ℝ} (ha : |a| ≤ δ) (hb : |b| ≤ δ) (hc : |c| ≤ δ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |a * x + b * y + c * z| ≤ 3 * δ := by
  have k1 := abs_le.1 (mb ha hx)
  have k2 := abs_le.1 (mb hb hy)
  have k3 := abs_le.1 (mb hc hz)
  rw [abs_le]; constructor <;> linarith only [k1, k2, k3]

theorem sh_diff {Ri Ro : M₃} {δ : ℝ} (hd : ∀ i j, |(Ri - Ro) i j| ≤ δ) {x : ℝ³} (hx : ⟪x, x⟫ = 1) :
    |(sh Ri x) 0 - (sh Ro x) 0| ≤ 3 * δ ∧ |(sh Ri x) 1 - (sh Ro x) 1| ≤ 3 * δ ∧ |⟪view Ri, x⟫ - ⟪view Ro, x⟫| ≤ 3 * δ := by
  have e : ∀ (R : M₃) z, ⟪view R, z⟫ = (R.toEuclideanLin z) 2 := fun R z => by
    rw [real_inner_comm, view, inner_transpose, inner3]; simp
  have k := fun i => abs_row_le (hd i 0) (hd i 1) (hd i 2) (abs_le_of_unit hx 0) (abs_le_of_unit hx 1) (abs_le_of_unit hx 2)
  refine ⟨le_of_eq_of_le (congrArg _ ?_) (k 0), le_of_eq_of_le (congrArg _ ?_) (k 1), le_of_eq_of_le (congrArg _ ?_) (k 2)⟩
  · rw [sh0, sh0]; simp only [Matrix.sub_apply]; ring
  · rw [sh1, sh1]; simp only [Matrix.sub_apply]; ring
  · rw [e, e, tel_apply, tel_apply]; simp only [Matrix.sub_apply]; ring

/-- The fit in the coordinates of the shadows of the first two edges. -/
theorem rows_of_fits {X Y H : ι → ℝ} {N e0 e1 f0 f1 k0 k1 e0' e1' f0' f1' k0' k1' o0 o1 t b T B A0 A1 B0 B1 O0 O1 : ℝ} (hN : 0 < N)
    (hd : e0 * f1 - e1 * f0 ≠ 0)
    (hf : ∀ m0 m1 : ℝ, ∀ i, ∃ j, m0 * (o0 + (X i * e0' + Y i * f0' + H i * k0')) + m1 * (o1 + (X i * e1' + Y i * f1' + H i * k1'))
      ≤ m0 * (X j * e0 + Y j * f0 + H j * k0) + m1 * (X j * e1 + Y j * f1 + H j * k1))
    (k0e : k0 = t * e0 + b * f0) (k1e : k1 = t * e1 + b * f1) (e0e : e0' - e0 = A0 * e0 + A1 * f0) (e1e : e1' - e1 = A0 * e1 + A1 * f1)
    (f0e : f0' - f0 = B0 * e0 + B1 * f0) (f1e : f1' - f1 = B0 * e1 + B1 * f1) (k0e' : k0' = T * e0 + B * f0) (k1e' : k1' = T * e1 + B * f1)
    (o0e : o0 = N * O0 * e0 + N * O1 * f0) (o1e : o1 = N * O0 * e1 + N * O1 * f1) :
    Rows (fun i => X i / N) (fun i => Y i / N) (fun i => H i / N) t b O0 O1 A0 A1 B0 B1 T B := by
  intro m0 m1 i
  obtain ⟨M0, hM0⟩ : ∃ M, M = (m0 * f1 - m1 * e1) / (e0 * f1 - e1 * f0) := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = (m1 * e0 - m0 * f0) / (e0 * f1 - e1 * f0) := ⟨_, rfl⟩
  have h0 : M0 * e0 + M1 * e1 = m0 := by rw [hM0, hM1, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring
  have h1 : M0 * f0 + M1 * f1 = m1 := by rw [hM0, hM1, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring
  obtain ⟨j, hj⟩ := hf M0 M1 i
  refine ⟨j, le_of_mul_le_mul_left ?_ hN⟩
  have s : ∀ Z : ι → ℝ, ∀ i, ∃ z, z = Z i / N ∧ Z i = N * z := fun Z i => ⟨_, rfl, by field_simp⟩
  obtain ⟨x, hx, hx'⟩ := s X i
  obtain ⟨y, hy, hy'⟩ := s Y i
  obtain ⟨z, hz, hz'⟩ := s H i
  obtain ⟨u, hu, hu'⟩ := s X j
  obtain ⟨v, hv, hv'⟩ := s Y j
  obtain ⟨w, hw, hw'⟩ := s H j
  simp only [← hx, ← hy, ← hz, ← hu, ← hv, ← hw]
  rw [hx', hy', hz', hu', hv', hw'] at hj
  have e0e' : e0' = e0 + A0 * e0 + A1 * f0 := by linarith only [e0e]
  have e1e' : e1' = e1 + A0 * e1 + A1 * f1 := by linarith only [e1e]
  have f0e' : f0' = f0 + B0 * e0 + B1 * f0 := by linarith only [f0e]
  have f1e' : f1' = f1 + B0 * e1 + B1 * f1 := by linarith only [f1e]
  rw [k0e, k1e, e0e', e1e', f0e', f1e', k0e', k1e', o0e, o1e] at hj
  rw [← h0, ← h1]
  linarith only [hj]

/-- Points `w i = X i • p 0 + Y i • p 1 + H i • p 2` in a corner with the apex `0` and the unit vectors `p 0`, `p 1`, `p 2` along its three
edges, any two of them with the product `g`. The apex is one of the points. Two chips with the slope `ν` cut the first two edges at the
distance `N` from the apex, and no point is higher than `N` over the third face. The three ends at distance `N` are points. -/
structure Corner (g ν N : ℝ) (p : Fin 3 → ℝ³) (X Y H : ι → ℝ) (w : ι → ℝ³) : Prop where
  unit : ∀ i, ⟪p i, p i⟫ = 1
  angle : ∀ i j, i ≠ j → ⟪p i, p j⟫ = g
  point : ∀ i, w i = X i • p 0 + Y i • p 1 + H i • p 2
  nonneg : ∀ i, 0 ≤ X i ∧ 0 ≤ Y i ∧ 0 ≤ H i
  chip0 : ∀ i, X i + ν * (Y i + H i) ≤ N
  chip1 : ∀ i, Y i + ν * (X i + H i) ≤ N
  height : ∀ i, H i ≤ N
  apex : ∃ i, X i = 0 ∧ Y i = 0 ∧ H i = 0
  end0 : ∃ i, X i = N ∧ Y i = 0 ∧ H i = 0
  end1 : ∃ i, X i = 0 ∧ Y i = N ∧ H i = 0
  end2 : ∃ i, X i = 0 ∧ Y i = 0 ∧ H i = N

theorem Corner.sh_point {g ν N : ℝ} {p : Fin 3 → ℝ³} {X Y H : ι → ℝ} {w : ι → ℝ³} (hw : Corner g ν N p X Y H w) (R : M₃) (i : ι)
    (r : Fin 2) : (sh R (w i)) r = X i * (sh R (p 0)) r + Y i * (sh R (p 1)) r + H i * (sh R (p 2)) r := by
  rw [hw.point]
  fin_cases r <;> simp [sh_eq] <;> ring

/-- **Views along an edge of the apex, with an explicit radius.** The three angles at the apex are at least right angles, by at most `δ`. The
heights of the first two edges over the screen are at most `δ`, so the view is close to `p 2` or `-p 2`. Suppose that all points whose height over the face of
`p 0` and `p 1` is less than `κ N` stay clearly behind some point `t` in the direction `X + Y`. Then a shadow that fits into this one, even with contact,
after a change of the pose by at most `δ` in each entry, is the trivial one. The number `δ = ν κ / 80000` is far from optimal. -/
theorem fit_trivial [Finite ι] {g ν N κ δ : ℝ} {p : Fin 3 → ℝ³} {X Y H : ι → ℝ} {w : ι → ℝ³} (hw : Corner g ν N p X Y H w)
    (hN : 0 < N) (hν : 0 < ν) (hκ : 0 < κ) (hδ : δ ≤ ν * κ / 80000) (hg : g ≤ 0) (hg' : -δ ≤ g)
    {t : ι} (ht : ∀ i, H i < κ * N → X i + Y i + 10 * δ * N < X t + Y t)
    {Ri Ro : M₃} (hRi : Ri ∈ SO3) (hRo : Ro ∈ SO3) (h0 : |⟪view Ro, p 0⟫| ≤ δ) (h1 : |⟪view Ro, p 1⟫| ≤ δ)
    (hd : ∀ i j, |(Ri - Ro) i j| ≤ δ) {o : ℝ²} (hf : Fits w Ri o Ro) : Ri = Ro ∧ o = 0 := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans h0
  have ν1 : ν ≤ 1 := by
    obtain ⟨i, e0, e1, e2⟩ := hw.end1
    have := hw.chip0 i
    rw [e0, e1, e2] at this
    exact le_of_mul_le_mul_right (by linarith) hN
  have hgδ : |g| ≤ δ := abs_le.2 ⟨hg', hg.trans δ0⟩
  have g01 := hw.angle 0 1 (by decide)
  have g02 := hw.angle 0 2 (by decide)
  have g12 := hw.angle 1 2 (by decide)
  have hne : Nonempty ι := ⟨t⟩
  -- a highest point has height at least `κ N`
  have top : ∀ s : ℝ, |s| ≤ 8 * δ → ∃ i, κ ≤ H i / N ∧ ∀ j, X j / N + Y j / N + s * (H j / N) ≤ X i / N + Y i / N + s * (H i / N) := by
    intro s hs
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => X j + Y j + s * H j
    refine ⟨i, ?_, fun j => ?_⟩
    · rw [le_div_iff₀ hN]
      by_contra hcon
      push Not at hcon
      have a1 := ht i hcon
      have a2 := hi t
      have a3 := (abs_le.1 (mb hs (abs_le.2 ⟨by linarith [(hw.nonneg i).2.2, hw.height t], by linarith [(hw.nonneg t).2.2, hw.height i]⟩ :
        |H i - H t| ≤ N))).2
      have := mul_nonneg δ0 hN.le
      linarith
    · have := div_le_div_of_nonneg_right (hi j) hN.le
      calc _ = (X j + Y j + s * H j) / N := by ring
        _ ≤ _ := this
        _ = _ := by ring
  have κ1 : κ ≤ 1 := by
    obtain ⟨i, hi, -⟩ := top 0 (by simpa using δ0)
    exact hi.trans ((div_le_one₀ hN).2 (hw.height i))
  have δ1 : δ ≤ 1 / 80000 := by
    have := mul_le_mul ν1 κ1 hκ.le zero_le_one
    linarith
  have η1 : 4 * δ ≤ 1 / 100 := by linarith
  -- the two poses
  obtain ⟨E, F, EF, t0, b0, k0, k1, ht0, hb0, x00, x01, x11⟩ := pose (η := δ) (by linarith) hgδ h0 h1
    ((inner_pose hRo _ _).trans (hw.unit 0)) ((inner_pose hRo _ _).trans (hw.unit 1)) ((inner_pose hRo _ _).trans (hw.unit 2))
    ((inner_pose hRo _ _).trans g01) ((inner_pose hRo _ _).trans g02) ((inner_pose hRo _ _).trans g12)
  obtain ⟨d00, d01, d02⟩ := sh_diff hd (hw.unit 0)
  obtain ⟨d10, d11, d12⟩ := sh_diff hd (hw.unit 1)
  have h0' : |⟪view Ri, p 0⟫| ≤ 4 * δ := by rw [abs_le] at *; constructor <;> linarith only [h0, d02]
  have h1' : |⟪view Ri, p 1⟫| ≤ 4 * δ := by rw [abs_le] at *; constructor <;> linarith only [h1, d12]
  obtain ⟨-, -, -, t1, b1, k0', k1', ht1, hb1, y00, y01, y11⟩ := pose (η := 4 * δ) η1 (by linarith only [hg, hg', hgδ]) h0' h1'
    ((inner_pose hRi _ _).trans (hw.unit 0)) ((inner_pose hRi _ _).trans (hw.unit 1)) ((inner_pose hRi _ _).trans (hw.unit 2))
    ((inner_pose hRi _ _).trans g01) ((inner_pose hRi _ _).trans g02) ((inner_pose hRi _ _).trans g12)
  have oe := inner_pose hRo (p 0) (p 0)
  have of' := inner_pose hRo (p 1) (p 1)
  have oef := inner_pose hRo (p 0) (p 1)
  have ie := inner_pose hRi (p 0) (p 0)
  have if' := inner_pose hRi (p 1) (p 1)
  have ief := inner_pose hRi (p 0) (p 1)
  rw [hw.unit 0, x00] at oe
  rw [hw.unit 1, x11] at of'
  rw [g01, x01] at oef
  rw [hw.unit 0, y00] at ie
  rw [hw.unit 1, y11] at if'
  rw [g01, y01] at ief
  have fit : ∀ m0 m1 : ℝ, ∀ i, ∃ j, m0 * (o 0 + (X i * (sh Ri (p 0)) 0 + Y i * (sh Ri (p 1)) 0 + H i * (sh Ri (p 2)) 0))
      + m1 * (o 1 + (X i * (sh Ri (p 0)) 1 + Y i * (sh Ri (p 1)) 1 + H i * (sh Ri (p 2)) 1))
      ≤ m0 * (X j * (sh Ro (p 0)) 0 + Y j * (sh Ro (p 1)) 0 + H j * (sh Ro (p 2)) 0)
      + m1 * (X j * (sh Ro (p 0)) 1 + Y j * (sh Ro (p 1)) 1 + H j * (sh Ro (p 2)) 1) := by
    intro m0 m1 i
    obtain ⟨j, hj⟩ := hf m0 m1 i
    exact ⟨j, by rwa [hw.sh_point, hw.sh_point, hw.sh_point, hw.sh_point] at hj⟩
  have zero : (∀ j, ∀ r : Fin 2, (sh Ri (p j)) r = (sh Ro (p j)) r) → Ri = Ro := by
    intro hz
    have hs : ∀ r : Fin 2, ∀ j, (Ri - Ro) r.castSucc 0 * p j 0 + (Ri - Ro) r.castSucc 1 * p j 1 + (Ri - Ro) r.castSucc 2 * p j 2 = 0 := by
      intro r j
      have := hz j r
      fin_cases r
      · simp only [Fin.zero_eta, sh0] at this; simp only [Matrix.sub_apply]; simp; linarith only [this]
      · simp only [Fin.mk_one, sh1] at this; simp only [Matrix.sub_apply]; simp; linarith only [this]
    have hr : ∀ r : Fin 2, (Ri - Ro) r.castSucc 0 = 0 ∧ (Ri - Ro) r.castSucc 1 = 0 ∧ (Ri - Ro) r.castSucc 2 = 0 := fun r =>
      eq_zero_of_orth (g := g) (by linarith only [hgδ, δ1]) ((inner3 _ _).symm.trans (hw.unit 0)) ((inner3 _ _).symm.trans (hw.unit 1))
        ((inner3 _ _).symm.trans (hw.unit 2)) ((inner3 _ _).symm.trans g01) ((inner3 _ _).symm.trans g02) ((inner3 _ _).symm.trans g12)
        (hs r 0) (hs r 1) (hs r 2)
    refine MirrorCap.eq_of_forall_sh hRi hRo fun x => ?_
    have a := hr 0
    have b := hr 1
    simp only [Matrix.sub_apply, sub_eq_zero, Fin.castSucc_zero, Fin.castSucc_one] at a b
    rw [sh_eq, sh_eq, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2]
  -- the shadows of the edges
  obtain ⟨e0, he0⟩ : ∃ e, e = (sh Ro (p 0)) 0 := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e, e = (sh Ro (p 0)) 1 := ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ e, e = (sh Ro (p 1)) 0 := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ e, e = (sh Ro (p 1)) 1 := ⟨_, rfl⟩
  obtain ⟨e0', he0'⟩ : ∃ e, e = (sh Ri (p 0)) 0 := ⟨_, rfl⟩
  obtain ⟨e1', he1'⟩ : ∃ e, e = (sh Ri (p 0)) 1 := ⟨_, rfl⟩
  obtain ⟨f0', hf0'⟩ : ∃ e, e = (sh Ri (p 1)) 0 := ⟨_, rfl⟩
  obtain ⟨f1', hf1'⟩ : ∃ e, e = (sh Ri (p 1)) 1 := ⟨_, rfl⟩
  rw [← he0, ← he1] at E oe
  rw [← hf0, ← hf1] at F of'
  simp only [← he0, ← he1, ← hf0, ← hf1] at EF oef k0 k1
  rw [← he0', ← he1'] at ie
  rw [← hf0', ← hf1'] at if'
  simp only [← he0', ← he1', ← hf0', ← hf1'] at ief k0' k1'
  rw [← he0, ← he0'] at d00
  rw [← he1, ← he1'] at d01
  rw [← hf0, ← hf0'] at d10
  rw [← hf1, ← hf1'] at d11
  have e01 : |e0| ≤ 1 := by rw [abs_le_one_iff_mul_self_le_one]; linarith only [E.2, sq_nonneg e1]
  have e11 : |e1| ≤ 1 := by rw [abs_le_one_iff_mul_self_le_one]; nlinarith only [E.2, sq_nonneg e0]
  have f01 : |f0| ≤ 1 := by rw [abs_le_one_iff_mul_self_le_one]; nlinarith only [F.2, sq_nonneg f1]
  have f11 : |f1| ≤ 1 := by rw [abs_le_one_iff_mul_self_le_one]; nlinarith only [F.2, sq_nonneg f0]
  have two : ∀ {x y u v : ℝ}, |x| ≤ 3 * δ → |y| ≤ 3 * δ → |u| ≤ 1 → |v| ≤ 1 → |x * u + y * v| ≤ 6 * δ := by
    intro x y u v hx hy hu hv
    have k1 := abs_le.1 (mb hx hu)
    have k2 := abs_le.1 (mb hy hv)
    rw [abs_le]; constructor <;> linarith only [k1, k2]
  obtain ⟨A0, A1, a0e, a1e, a0, a1⟩ := solve2 E F EF (two d00 d01 e01 e11) (two d00 d01 f01 f11)
  obtain ⟨B0, B1, b0e, b1e, b0', b1'⟩ := solve2 E F EF (two d10 d11 e01 e11) (two d10 d11 f01 f11)
  obtain ⟨O0, O1, o0e, o1e, -, -⟩ := solve2 (z0 := o 0 / N) (z1 := o 1 / N) E F EF (le_max_left _ _) (le_max_right _ _)
  have hdet : e0 * f1 - e1 * f0 ≠ 0 := by
    intro h
    have k1 : (e0 * f1 - e1 * f0) ^ 2 = (e0 ^ 2 + e1 ^ 2) * (f0 ^ 2 + f1 ^ 2) - (e0 * f0 + e1 * f1) ^ 2 := by ring
    have k2 := (abs_le.1 (mb EF EF)).2
    have k3 := mul_le_mul E.1 F.1 (by norm_num) (by linarith only [E.1])
    rw [h] at k1
    linarith only [k1, k2, k3]
  have e0q : e0' = (1 + A0) * e0 + A1 * f0 := by linarith only [a0e]
  have e1q : e1' = (1 + A0) * e1 + A1 * f1 := by linarith only [a1e]
  have f0q : f0' = B0 * e0 + (1 + B1) * f0 := by linarith only [b0e]
  have f1q : f1' = B0 * e1 + (1 + B1) * f1 := by linarith only [b1e]
  have o0q : o 0 = N * O0 * e0 + N * O1 * f0 := by
    rw [div_eq_iff hN.ne'] at o0e; linarith only [o0e]
  have o1q : o 1 = N * O0 * e1 + N * O1 * f1 := by
    rw [div_eq_iff hN.ne'] at o1e; linarith only [o1e]
  simp only [← he0, ← he1, ← hf0, ← hf1, ← he0', ← he1', ← hf0', ← hf1'] at fit
  have R := rows_of_fits (T := t1 * (1 + A0) + b1 * B0) (B := t1 * A1 + b1 * (1 + B1)) hN hdet fit k0 k1 a0e a1e b0e b1e
    (by rw [k0', e0q, f0q]; ring) (by rw [k1', e1q, f1q]; ring) o0q o1q
  have hdiv : ∀ {a b : ℝ}, a = b → a / N = b / N := fun h => by rw [h]
  have key := core (ε := 16 * δ) (κ := κ) (ν := ν) (g := g) R
    (fun i => ⟨div_nonneg (hw.nonneg i).1 hN.le, div_nonneg (hw.nonneg i).2.1 hN.le, div_nonneg (hw.nonneg i).2.2 hN.le⟩)
    (fun i => by
      have := (div_le_one₀ hN).2 (hw.chip0 i)
      calc _ = (X i + ν * (Y i + H i)) / N := by ring
        _ ≤ 1 := this)
    (fun i => by
      have := (div_le_one₀ hN).2 (hw.chip1 i)
      calc _ = (Y i + ν * (X i + H i)) / N := by ring
        _ ≤ 1 := this)
    (fun i => (div_le_one₀ hN).2 (hw.height i))
    (hw.apex.imp fun i hi => by simp [hi.1, hi.2.1, hi.2.2]) (hw.end0.imp fun i hi => by simp [hi.1, hi.2.1, hi.2.2, hN.ne'])
    (hw.end1.imp fun i hi => by simp [hi.1, hi.2.1, hi.2.2, hN.ne']) (hw.end2.imp fun i hi => by simp [hi.1, hi.2.1, hi.2.2, hN.ne'])
    hν hκ (by linarith only [hδ]) (top (t0 + b0) (by rw [abs_le] at *; constructor <;> linarith))
    hg (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [e0q, e1q] at ie; linear_combination ie - (1 + A0) ^ 2 * oe - 2 * (1 + A0) * A1 * oef - A1 ^ 2 * of')
    (by rw [f0q, f1q] at if'; linear_combination if' - (1 + B1) ^ 2 * of' - 2 * (1 + B1) * B0 * oef - B0 ^ 2 * oe)
    (by
      rw [e0q, e1q, f0q, f1q] at ief
      linear_combination ief - (1 + A0) * B0 * oe - ((1 + A0) * (1 + B1) + A1 * B0) * oef - A1 * (1 + B1) * of')
  obtain ⟨⟨z1, z2, z3, z4⟩, ⟨z5, z6⟩, z7, z8⟩ := key
  have E0 : e0' = e0 := by rw [e0q, z1, z2]; ring
  have E1 : e1' = e1 := by rw [e1q, z1, z2]; ring
  have F0 : f0' = f0 := by rw [f0q, z3, z4]; ring
  have F1 : f1' = f1 := by rw [f1q, z3, z4]; ring
  refine ⟨zero fun j r => ?_, ?_⟩
  · fin_cases j <;> fin_cases r
    · exact (he0'.symm.trans E0).trans he0
    · exact (he1'.symm.trans E1).trans he1
    · exact (hf0'.symm.trans F0).trans hf0
    · exact (hf1'.symm.trans F1).trans hf1
    · change (sh Ri (p 2)) 0 = (sh Ro (p 2)) 0
      rw [k0', k0, E0, F0, z5, z6]
    · change (sh Ri (p 2)) 1 = (sh Ro (p 2)) 1
      rw [k1', k1, E1, F1, z5, z6]
  · ext r
    fin_cases r
    · change o 0 = 0
      rw [o0q, z7, z8]; ring
    · change o 1 = 0
      rw [o1q, z7, z8]; ring

/-! ## Sequences -/

/-- **Views along an edge of the apex, for sequences.** Contact is allowed. -/
theorem eventually_trivial [Finite ι] [Nonempty ι] {g ν N : ℕ → ℝ} {p : ℕ → Fin 3 → ℝ³} {X Y H : ℕ → ι → ℝ} {w : ℕ → ι → ℝ³}
    (hw : ∀ k, Corner (g k) (ν k) (N k) (p k) (X k) (Y k) (H k) (w k)) (hg : ∀ k, g k ≤ 0) {ν₀ N₀ : ℝ} (hν₀ : 0 < ν₀) (hN₀ : 0 < N₀)
    {x y h : ι → ℝ} (lg : Tendsto g atTop (𝓝 0)) (lν : Tendsto ν atTop (𝓝 ν₀)) (lN : Tendsto N atTop (𝓝 N₀))
    (lX : ∀ i, Tendsto (fun k => X k i) atTop (𝓝 (x i))) (lY : ∀ i, Tendsto (fun k => Y k i) atTop (𝓝 (y i)))
    (lH : ∀ i, Tendsto (fun k => H k i) atTop (𝓝 (h i))) (ht : ∀ i, (∀ j, x j + y j ≤ x i + y i) → 0 < h i)
    {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (l0 : Tendsto (fun k => ⟪view (Ro k), p k 0⟫) atTop (𝓝 0)) (l1 : Tendsto (fun k => ⟪view (Ro k), p k 1⟫) atTop (𝓝 0))
    (hd : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0)) (hf : ∀ k, Fits (w k) (Ri k) (o k) (Ro k)) :
    ∀ᶠ k in atTop, Ri k = Ro k ∧ o k = 0 := by
  have hN : ∀ᶠ k in atTop, 0 < N k := lN.eventually (lt_mem_nhds hN₀)
  obtain ⟨t, htm⟩ := Finite.exists_max fun i => x i + y i
  -- one bound for the heights of the highest points
  obtain ⟨κ, hκ, hκh⟩ : ∃ κ > 0, ∀ i, (∀ j, x j + y j ≤ x i + y i) → κ * N₀ < h i := by
    have : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ i, (∀ j, x j + y j ≤ x i + y i) → κ * N₀ < h i := by
      rw [eventually_all]
      intro i
      by_cases hi : ∀ j, x j + y j ≤ x i + y i
      · have l : Tendsto (fun κ : ℝ => κ * N₀) (𝓝[>] 0) (𝓝 (0 * N₀)) := (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
        rw [zero_mul] at l
        exact (l.eventually (gt_mem_nhds (ht i hi))).mono fun _ hκ _ => hκ
      · exact Eventually.of_forall fun _ h => absurd h hi
    obtain ⟨κ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨κ, h2, h1⟩
  obtain ⟨δ, hδ, hδν, hδh⟩ : ∃ δ > 0, δ < ν₀ * κ / 80000 ∧ ∀ i, ¬ (∀ j, x j + y j ≤ x i + y i) → x i + y i + 10 * δ * N₀ < x t + y t := by
    have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ¬ (∀ j, x j + y j ≤ x i + y i) → x i + y i + 10 * δ * N₀ < x t + y t := by
      rw [eventually_all]
      intro i
      by_cases hi : ∀ j, x j + y j ≤ x i + y i
      · exact Eventually.of_forall fun _ h => absurd hi h
      · have hit : x i + y i < x t + y t := by
          push Not at hi
          obtain ⟨j, hj⟩ := hi
          exact hj.trans_le (htm j)
        have l : Tendsto (fun δ : ℝ => x i + y i + 10 * δ * N₀) (𝓝[>] 0) (𝓝 (x i + y i + 10 * 0 * N₀)) :=
          (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 10).mul_const _).const_add _
        rw [mul_zero, zero_mul, add_zero] at l
        exact (l.eventually (gt_mem_nhds hit)).mono fun _ hκ _ => hκ
    have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < ν₀ * κ / 80000 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
    obtain ⟨δ, ⟨h1, h2⟩, h4⟩ := ((this.and h3).and self_mem_nhdsWithin).exists
    exact ⟨δ, h4, h2, h1⟩
  have e1 : ∀ᶠ k in atTop, δ < ν k * κ / 80000 := ((lν.mul_const κ).div_const _).eventually (lt_mem_nhds hδν)
  have e2 : ∀ᶠ k in atTop, -δ < g k := lg.eventually (lt_mem_nhds (by linarith))
  have e3 : ∀ᶠ k in atTop, |⟪view (Ro k), p k 0⟫| < δ := by
    have := l0.abs; rw [abs_zero] at this; exact this.eventually (gt_mem_nhds hδ)
  have e4 : ∀ᶠ k in atTop, |⟪view (Ro k), p k 1⟫| < δ := by
    have := l1.abs; rw [abs_zero] at this; exact this.eventually (gt_mem_nhds hδ)
  have e5 : ∀ᶠ k in atTop, ‖Ri k - Ro k‖ < δ := by
    have := hd.norm; rw [norm_zero] at this; exact this.eventually (gt_mem_nhds hδ)
  have e6 : ∀ᶠ k in atTop, 0 < ν k := lν.eventually (lt_mem_nhds hν₀)
  have e7 : ∀ᶠ k in atTop, ∀ i, H k i < κ * N k → X k i + Y k i + 10 * δ * N k < X k t + Y k t := by
    rw [eventually_all]
    intro i
    by_cases hi : ∀ j, x j + y j ≤ x i + y i
    · exact ((lN.const_mul κ).eventually_lt (lH i) (hκh i hi)).mono fun k hk h => absurd h hk.not_gt
    · exact ((((lX i).add (lY i)).add (lN.const_mul (10 * δ))).eventually_lt ((lX t).add (lY t)) (hδh i hi)).mono fun k hk _ => hk
  filter_upwards [hN, e1, e2, e3, e4, e5, e6, e7] with k k0 k1 k2 k3 k4 k5 k6 k7
  exact fit_trivial (hw k) k0 k6 hκ k1.le (hg k) k2.le k7 (hRi k) (hRo k) k3.le k4.le
    (fun i j => (Matrix.norm_apply_le_norm _).trans k5.le) (hf k)

/-- A solid that fits into its own shadow satisfies `Fits`. -/
theorem fits_of_fitsItself {w : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²} (h : MinimalityExtra.FitsItself (convexHull ℝ (Set.range w)) Ri o Ro) :
    Fits w Ri o Ro := by
  intro m0 m1 i
  obtain ⟨y, hy, e⟩ := MinimalityExtra.fitsItself_iff.1 h (w i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
  by_contra hcon
  push Not at hcon
  have h1 : convexHull ℝ (Set.range w) ⊆
      {y : ℝ³ | m0 * (sh Ro y) 0 + m1 * (sh Ro y) 1 < m0 * (o 0 + sh Ri (w i) 0) + m1 * (o 1 + sh Ri (w i) 1)} := by
    refine convexHull_min ?_ (convex_halfSpace_lt (f := fun y : ℝ³ => m0 * (sh Ro y) 0 + m1 * (sh Ro y) 1)
      ⟨fun y w => by simp [sh_eq]; ring, fun a y => by simp [sh_eq]; ring⟩ _)
    rintro _ ⟨j, rfl⟩
    exact hcon j
  have h2 := h1 hy
  simp [e] at h2

/-- A passage satisfies `Fits`. -/
theorem fits_of_pass {w : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²} (h : Pass w Ri o Ro) : Fits w Ri o Ro := by
  intro m0 m1 i
  by_cases hm : (!₂[m0, m1] : ℝ²) = 0
  · have a0 : m0 = 0 := by simpa using congrArg (fun x : ℝ² => x 0) hm
    have a1 : m1 = 0 := by simpa using congrArg (fun x : ℝ² => x 1) hm
    exact ⟨i, by simp [a0, a1]⟩
  · obtain ⟨j, hj⟩ := h _ hm i
    refine ⟨j, le_of_lt ?_⟩
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using hj

theorem not_pass_self [Finite ι] [Nonempty ι] {w : ι → ℝ³} {R : M₃} : ¬ Pass w R 0 R := by
  intro h
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ⟪(!₂[1, 0] : ℝ²), sh R (w j)⟫
  obtain ⟨j, hj⟩ := h !₂[1, 0] (fun h => by simpa using congrArg (fun x : ℝ² => x 0) h) i
  rw [zero_add] at hj
  exact absurd (hi j) (not_le.2 hj)

theorem continuous_view : Continuous view := by
  have : view = fun R : M₃ => (!₂[R 2 0, R 2 1, R 2 2] : ℝ³) := by
    funext R; ext i; rw [view, tel_apply]; fin_cases i <;> simp
  rw [this]; fun_prop

/-- **No passages near the views along an edge of the apex.** `q 2` is the limit of the edge, `R` the limit of the outer pose. -/
theorem no_limit [Finite ι] [Nonempty ι] {g ν N : ℕ → ℝ} {p : ℕ → Fin 3 → ℝ³} {X Y H : ℕ → ι → ℝ} {w : ℕ → ι → ℝ³}
    (hw : ∀ k, Corner (g k) (ν k) (N k) (p k) (X k) (Y k) (H k) (w k)) (hg : ∀ k, g k ≤ 0) {ν₀ N₀ : ℝ} (hν₀ : 0 < ν₀) (hN₀ : 0 < N₀)
    {x y h : ι → ℝ} {q : Fin 3 → ℝ³} (lg : Tendsto g atTop (𝓝 0)) (lν : Tendsto ν atTop (𝓝 ν₀)) (lN : Tendsto N atTop (𝓝 N₀))
    (lp : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (q i)))
    (lX : ∀ i, Tendsto (fun k => X k i) atTop (𝓝 (x i))) (lY : ∀ i, Tendsto (fun k => Y k i) atTop (𝓝 (y i)))
    (lH : ∀ i, Tendsto (fun k => H k i) atTop (𝓝 (h i))) (ht : ∀ i, (∀ j, x j + y j ≤ x i + y i) → 0 < h i)
    {R : M₃} (hR : view R = q 2 ∨ view R = -q 2) {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (lRo : Tendsto Ro atTop (𝓝 R))
    (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3) (hd : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0))
    (hp : ∀ k, Pass (w k) (Ri k) (o k) (Ro k)) : False := by
  have lv := (continuous_view.tendsto R).comp lRo
  have orth : ∀ i : Fin 3, i ≠ 2 → ⟪view R, q i⟫ = 0 := by
    intro i hi
    have k : ⟪q 2, q i⟫ = 0 :=
      tendsto_nhds_unique (Tendsto.inner (𝕜 := ℝ) (lp 2) (lp i)) (lg.congr fun k => ((hw k).angle 2 i hi.symm).symm)
    rcases hR with e | e <;> rw [e]
    · exact k
    · rw [inner_neg_left, k, neg_zero]
  have l0 := Tendsto.inner (𝕜 := ℝ) lv (lp 0)
  have l1 := Tendsto.inner (𝕜 := ℝ) lv (lp 1)
  rw [orth 0 (by decide)] at l0
  rw [orth 1 (by decide)] at l1
  obtain ⟨k, e1, e2⟩ := (eventually_trivial hw hg hν₀ hN₀ lg lν lN lX lY lH ht hRi hRo l0 l1 hd fun k => fits_of_pass (hp k)).exists
  have := hp k
  rw [e1, e2] at this
  exact not_pass_self this

end ApexEdgeView
