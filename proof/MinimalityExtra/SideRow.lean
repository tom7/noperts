module

public import MinimalityExtra
public import MinimalityExtra.ThreefoldNear
public import MinimalityExtra.LimitMotion
import MinimalityExtra.PassageSymmetry

/-!
# The vertices at the sides of a solid with a three-fold axis

In `cap x z p` the vertex `w = x (p 0 + p 2) + z (p 1)` lies near the side `p 0 p 2` of the triangle `p 0`, `p 1`, `p 2`, seen along the axis. For
`x - z = 1 / 2` it lies over this side: the face `p 0`, `w`, `p 2` is parallel to the axis. At all views in the plane of this face, `w` lies on the
side of the shadow and is not a corner. A sequence of solids with this limit can have `w` hidden behind the side in each outer shadow, so
the first-order test (`RigidAt`) says nothing about `w`.

For `x - z ≥ 1 / 2` it still does not move outward in the limit (`middle_row`). If `w` is beyond the side in the outer shadow, it is a corner. If it is
hidden, the outer pose is tilted away from `w`. The width of the triangle across the side decreases with the tilt, so the inner pose must be
tilted at least as much (`slope_le`), to the same side since `w` must fit too. This is an inequality for each solid, without a limit
(`middle_inward`).

`RigidWithSides` is the first-order test with these three rows added, and `RigidWithSides.no_limit` is the conclusion for sequences of passages.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace ThreefoldNear

open Robust ArcCap

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-! ## One inequality for the tilt -/

/-- The inequality behind `middle_inward`. In a screen direction, `a` is the width of the triangle `p 0`, `p 1`, `p 2` across the side `p 0 p 2`,
`s` the slope of the axis, and `f` the slope of the side; `a'`, `s'`, `f'` belong to the inner pose, and `f = 0`. -/
theorem slope_le {a a' s s' f' r H E : ℝ} (ha' : 0 ≤ a') (hH : 0 < H) (hE : 0 ≤ E) (e : a ^ 2 - a' ^ 2 = r * (s' ^ 2 - s ^ 2) + 3 * f' ^ 2)
    (hr0 : 0 < r) (h1 : a' + |f'| ≤ a) (h2 : a' + 2 * E * a' + 2 * H * s' ≤ a) (h3 : E * a + H * s ≤ 0)
    (small : r * |s'| + 2 * H * (3 * |f'|) < 2 * H * (a + a')) : s' ≤ s := by
  by_contra! hlt
  have hr := hr0.le
  have hf := abs_nonneg f'
  have hf2 := sq_abs f'
  rw [← hf2] at e
  generalize |f'| = f at *
  have ha : 0 ≤ a := by linarith
  have hs : s ≤ 0 := by nlinarith only [hH, h3, mul_nonneg hE ha]
  have hsum : 0 ≤ a + a' := by linarith
  rcases le_or_gt s' 0 with h0 | h0
  · rw [abs_of_nonpos h0] at small
    have q1 : r * (s' ^ 2 - s ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr (by nlinarith only [hlt, h0])
    have q2 : f * (a + a') ≤ 3 * f * f := by nlinarith only [ha', e, h1, hf, q1]
    have q3 : 3 * f < a + a' := by
      have : 0 ≤ r * -s' := mul_nonneg hr (by linarith)
      have h4 : 2 * H * (3 * f) < 2 * H * (a + a') := by linarith
      exact lt_of_mul_lt_mul_left h4 (by linarith)
    rcases hf.eq_or_lt with h5 | h5
    · subst h5
      have q4 : 0 ≤ (a - a') * (a + a') := mul_nonneg (by linarith) hsum
      have q5 : 0 < r * (s ^ 2 - s' ^ 2) := mul_pos hr0 (by nlinarith only [hlt, h0])
      linarith only [e, q4, q5]
    · nlinarith only [q2, q3, h5]
  · rw [abs_of_pos h0] at small
    have q0 : 0 ≤ E * a' := mul_nonneg hE ha'
    have q1 : 2 * H * s' ≤ a - a' := by linarith
    have q2 : r * (s' ^ 2 - s ^ 2) ≤ r * s' ^ 2 := by linarith only [mul_nonneg hr (sq_nonneg s)]
    have pa : 0 < a - a' := by nlinarith only [hH, h2, h0, q0]
    -- `2 H (a - a') (a + a') ≤ (a - a') (r s' + 6 H f)`
    have q3 : 2 * H * s' * (r * s') ≤ (a - a') * (r * s') := mul_le_mul_of_nonneg_right q1 (mul_nonneg hr h0.le)
    have q4 : f * (6 * H * f) ≤ (a - a') * (6 * H * f) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have q5 : 2 * H * ((a - a') * (a + a')) ≤ 2 * H * (r * s' ^ 2 + 3 * f ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [e, q2])
      (by linarith)
    have q6 : (a - a') * (r * s' + 2 * H * (3 * f)) < (a - a') * (2 * H * (a + a')) := mul_lt_mul_of_pos_left small pa
    linarith only [q3, q4, q5, q6]

/-! ## The length of a direction from its products with the edges -/

theorem gram4 (a b c m : ℝ³) (g : ℝ) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hc : ⟪c, c⟫ = 1) (hab : ⟪a, b⟫ = g) (hac : ⟪a, c⟫ = g)
    (hbc : ⟪b, c⟫ = g) (hg : 1 - g ≠ 0) :
    ⟪m, m⟫ * ((1 - g) * (1 + 2 * g)) = (1 + 2 * g) * (⟪m, a⟫ ^ 2 + ⟪m, b⟫ ^ 2 + ⟪m, c⟫ ^ 2) - g * (⟪m, a⟫ + ⟪m, b⟫ + ⟪m, c⟫) ^ 2 := by
  have key : ⟪m, m⟫ * (⟪a, a⟫ * ⟪b, b⟫ * ⟪c, c⟫ + 2 * ⟪a, b⟫ * ⟪b, c⟫ * ⟪a, c⟫
      - ⟪a, a⟫ * ⟪b, c⟫ ^ 2 - ⟪b, b⟫ * ⟪a, c⟫ ^ 2 - ⟪c, c⟫ * ⟪a, b⟫ ^ 2) =
      ⟪m, a⟫ ^ 2 * (⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ ^ 2) + ⟪m, b⟫ ^ 2 * (⟪a, a⟫ * ⟪c, c⟫ - ⟪a, c⟫ ^ 2) +
      ⟪m, c⟫ ^ 2 * (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) + 2 * ⟪m, a⟫ * ⟪m, b⟫ * (⟪a, c⟫ * ⟪b, c⟫ - ⟪a, b⟫ * ⟪c, c⟫) +
      2 * ⟪m, a⟫ * ⟪m, c⟫ * (⟪a, b⟫ * ⟪b, c⟫ - ⟪a, c⟫ * ⟪b, b⟫) + 2 * ⟪m, b⟫ * ⟪m, c⟫ * (⟪a, b⟫ * ⟪a, c⟫ - ⟪b, c⟫ * ⟪a, a⟫) := by
    simp only [inner3]; ring
  rw [ha, hb, hc, hab, hac, hbc] at key
  refine mul_left_cancel₀ hg ?_
  linear_combination key

/-- The square of the length of the screen direction `m`, from the levels of the three edges. -/
theorem norm_sq_of_levels {g : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (hg : 1 - g ≠ 0) {R : M₃} (hR : R ∈ SO3) (m : ℝ²) :
    6 * (⟪m, m⟫ * ((1 - g) * (1 + 2 * g))) =
      (1 + 2 * g) * ((⟪m, sh R (p 0)⟫ + ⟪m, sh R (p 2)⟫ - 2 * ⟪m, sh R (p 1)⟫) ^ 2 + 3 * (⟪m, sh R (p 0)⟫ - ⟪m, sh R (p 2)⟫) ^ 2) +
        2 * (1 - g) * (⟪m, sh R (p 0)⟫ + ⟪m, sh R (p 1)⟫ + ⟪m, sh R (p 2)⟫) ^ 2 := by
  have E := hp.edges
  have h1 : ∀ x, ⟪m, sh R x⟫ = ⟪Rᵀ.toEuclideanLin (!₂[m 0, m 1, 0] : ℝ³), x⟫ := by
    intro x
    rw [real_inner_comm _ (Rᵀ.toEuclideanLin _), inner_transpose, sh_eq, inner2, inner3]
    simp only [tel_apply]; simp; ring
  have h2 : ⟪Rᵀ.toEuclideanLin (!₂[m 0, m 1, 0] : ℝ³), Rᵀ.toEuclideanLin (!₂[m 0, m 1, 0] : ℝ³)⟫ = ⟪m, m⟫ := by
    rw [inner_transpose, ← MinimalityExtra.tel_mul, mul_transpose_self_of_mem hR, inner3, inner2]; simp
  have h3 := gram4 (p 0) (p 1) (p 2) (Rᵀ.toEuclideanLin (!₂[m 0, m 1, 0] : ℝ³)) g E.h0 E.h1 E.h2 E.h01 E.h02 E.h12 hg
  rw [h2] at h3
  rw [h3, h1, h1, h1]; ring

/-! ## The row of the vertex at a side -/

/-- `n = p 0 + p 2 - 2 p 1` is orthogonal to the axis and to the side `p 0 p 2`. For the vertex `w = x (p 0 + p 2) + z (p 1)` with `x - z ≥ 1 / 2`:
In a passage with almost equal poses, `w` moves inward along `m`, for a screen direction `m` close to `n` in which `p 0` and `p 2` have the same
level. If `w` is beyond the side in the outer shadow, then it is the extreme vertex. Otherwise the inner pose must be tilted as much as the
outer pose (`slope_le`). -/
theorem middle_inward {x z g : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (hg : g < 1) (hg' : 0 < 1 + 2 * g) (hz : 0 < z) (hxz : 1 / 2 ≤ x - z)
    {Ri Ro : M₃} (hRi : Ri ∈ SO3) (hRo : Ro ∈ SO3) {o : ℝ²} (hP : Pass (cap x z p) Ri o Ro) {m : ℝ²}
    (h02 : ⟪m, sh Ro (p 0)⟫ = ⟪m, sh Ro (p 2)⟫)
    (htop : ∀ i : Fin 7, i = 0 ∨ i = 4 ∨ i = 6 → ⟪m, sh Ro (cap x z p i)⟫ < ⟪m, sh Ro (p 0)⟫)
    (hlow : ∀ i, ⟪m, sh Ro (p 1)⟫ ≤ ⟪m, sh Ro (cap x z p i)⟫) (h10 : ⟪m, sh Ro (p 1)⟫ < ⟪m, sh Ro (p 0)⟫)
    (ha' : 0 ≤ ⟪m, sh Ri (p 0)⟫ + ⟪m, sh Ri (p 2)⟫ - 2 * ⟪m, sh Ri (p 1)⟫)
    (small : 2 * (1 - g) * |⟪m, sh Ri (p 0)⟫ + ⟪m, sh Ri (p 1)⟫ + ⟪m, sh Ri (p 2)⟫| +
        2 * ((2 * x + z - 1) / 3) * (3 * ((1 + 2 * g) * |⟪m, sh Ri (p 0)⟫ - ⟪m, sh Ri (p 2)⟫|)) <
      2 * ((2 * x + z - 1) / 3) * ((1 + 2 * g) * ((⟪m, sh Ro (p 0)⟫ + ⟪m, sh Ro (p 2)⟫ - 2 * ⟪m, sh Ro (p 1)⟫) +
        (⟪m, sh Ri (p 0)⟫ + ⟪m, sh Ri (p 2)⟫ - 2 * ⟪m, sh Ri (p 1)⟫)))) :
    ⟪m, o + sh (Ri - Ro) (cap x z p 5)⟫ ≤ 0 := by
  have hm : m ≠ 0 := by rintro rfl; simp at h10
  have lev : ∀ M : M₃, ⟪m, sh M (cap x z p 5)⟫ = x * ⟪m, sh M (p 0)⟫ + z * ⟪m, sh M (p 1)⟫ + x * ⟪m, sh M (p 2)⟫ := by
    intro M
    change ⟪m, sh M (x • p 0 + z • p 1 + x • p 2)⟫ = _
    simp only [ArcCap.sh_add_right, sh_smul_right, inner_add_right, inner_smul_right]
  by_cases hw : ⟪m, sh Ro (p 0)⟫ < ⟪m, sh Ro (cap x z p 5)⟫
  · -- the vertex is beyond the side
    obtain ⟨i, hi, hlt⟩ := hP.exists_extreme_inward hm
    have h5 := hi 5
    have hi5 : i = 5 := by
      by_contra hne
      have hc : (i = 0 ∨ i = 4 ∨ i = 6) ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
        clear hi hlt h5; revert i; decide
      rcases hc with hc | rfl | rfl | rfl
      · linarith only [hw, h5, htop i hc]
      · exact absurd h5 (not_le.2 hw)
      · exact absurd h5 (not_le.2 (h10.trans hw))
      · exact absurd h5 (not_le.2 (by change ⟪m, sh Ro (p 2)⟫ < _; rwa [← h02]))
    rw [← hi5]; exact hlt.le
  · push Not at hw
    -- all outer points lie between the levels of `p 1` and of the side
    have up : ∀ i, ⟪m, o⟫ + ⟪m, sh Ri (cap x z p i)⟫ < ⟪m, sh Ro (p 0)⟫ := by
      intro i
      obtain ⟨j, hj⟩ := hP m hm i
      rw [inner_add_right] at hj
      refine hj.trans_le ?_
      have hc : (j = 0 ∨ j = 4 ∨ j = 6) ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 := by
        clear hj; revert j; decide
      rcases hc with hc | rfl | rfl | rfl | rfl
      · exact (htop j hc).le
      · exact le_rfl
      · exact h10.le
      · exact h02.ge
      · exact hw
    have dn : ⟪m, sh Ro (p 1)⟫ < ⟪m, o⟫ + ⟪m, sh Ri (p 1)⟫ := by
      obtain ⟨j, hj⟩ := hP (-m) (neg_ne_zero.2 hm) 2
      rw [inner_neg_left, inner_neg_left, inner_add_right, neg_lt_neg_iff] at hj
      exact (hlow j).trans_lt hj
    have u0 : _ < _ := up 1
    have u2 : _ < _ := up 3
    have u5 := up 5
    have eo := norm_sq_of_levels hp (by linarith only [hg]) hRo m
    have ei := norm_sq_of_levels hp (by linarith only [hg]) hRi m
    rw [sh_sub, inner_add_right, inner_sub_right, lev, lev]
    rw [lev] at u5 hw
    change ⟪m, o⟫ + ⟪m, sh Ri (p 0)⟫ < _ at u0
    change ⟪m, o⟫ + ⟪m, sh Ri (p 2)⟫ < _ at u2
    generalize ⟪m, sh Ro (p 0)⟫ = a0 at *
    generalize ⟪m, sh Ro (p 1)⟫ = a1 at *
    generalize ⟪m, sh Ro (p 2)⟫ = a2 at *
    generalize ⟪m, sh Ri (p 0)⟫ = b0 at *
    generalize ⟪m, sh Ri (p 1)⟫ = b1 at *
    generalize ⟪m, sh Ri (p 2)⟫ = b2 at *
    generalize ⟪m, o⟫ = c at *
    subst h02
    have hH : 0 < (2 * x + z - 1) / 3 := by linarith only [hz, hxz]
    have hE : 0 ≤ (2 * x - 2 * z - 1) / 6 := by linarith only [hxz]
    have hs : b0 + b1 + b2 ≤ a0 + a1 + a0 := by
      refine slope_le (a := a0 + a0 - 2 * a1) (a' := b0 + b2 - 2 * b1) (f' := b0 - b2) (r := 2 * (1 - g) / (1 + 2 * g))
        (H := (2 * x + z - 1) / 3) (E := (2 * x - 2 * z - 1) / 6) ha' hH hE ?_ (div_pos (by linarith only [hg]) hg') ?_ (by linarith only [dn, u5]) (by linarith only [hw]) ?_
      · refine mul_left_cancel₀ hg'.ne' ?_
        have e1 : ∀ X Y : ℝ, (1 + 2 * g) * (2 * (1 - g) / (1 + 2 * g) * X + 3 * Y) = 2 * (1 - g) * X + 3 * (1 + 2 * g) * Y := by
          intro X Y; field_simp
        rw [e1]
        linear_combination ei - eo
      · rcases abs_cases (b0 - b2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith only [u0, dn, u2]
      · refine lt_of_mul_lt_mul_left ?_ hg'.le
        have e1 : (1 + 2 * g) * (2 * (1 - g) / (1 + 2 * g) * |b0 + b1 + b2| + 2 * ((2 * x + z - 1) / 3) * (3 * |b0 - b2|)) =
            2 * (1 - g) * |b0 + b1 + b2| + 2 * ((2 * x + z - 1) / 3) * (3 * ((1 + 2 * g) * |b0 - b2|)) := by field_simp
        rw [e1]
        refine small.trans_eq ?_
        ring
    have k1 : (2 * x + z - 1) / 3 * (b0 + b1 + b2) ≤ (2 * x + z - 1) / 3 * (a0 + a1 + a0) := mul_le_mul_of_nonneg_left hs hH.le
    have k2 : (2 * x - 2 * z - 1) / 6 * (b0 + b2 - 2 * b1) ≤ (2 * x - 2 * z - 1) / 6 * (a0 + a0 - 2 * a1) :=
      mul_le_mul_of_nonneg_left (by linarith only [u0, dn, u2]) hE
    linarith only [u0, u2, k1, k2]

/-- The direction from `p k` to the opposite side, times 6: `∑ p j - 3 p k`. It is orthogonal to the axis. -/
noncomputable def sideNormal (q : Fin 3 → ℝ³) (k : Fin 3) : ℝ³ := ∑ j, q j - (3 : ℝ) • q k

/-- The vertex of `cap x z q` at the side opposite to `q k`. -/
noncomputable def sideVertex (x z : ℝ) (q : Fin 3 → ℝ³) (k : Fin 3) : ℝ³ := x • ∑ j, q j + (z - x) • q k

/-- **The row of the vertex at a side.** Solids `cap x z p` with `x - z ≥ 1 / 2` have passages, and tend to `cap x₀ z₀ q`; both rotations tend to `R`,
and the view is orthogonal to `sideNormal q 1`, but not parallel to the side `q 0 q 2`. Then the vertex at this side does not move outward in
the limit motion. If `x₀ - z₀ = 1 / 2`, this vertex can be hidden behind the side in all the outer shadows. -/
theorem middle_row {x₀ z₀ : ℝ} (hx1 : x₀ < 1) (hz : 0 < z₀) (hxz₀ : 1 / 2 ≤ x₀ - z₀) {q : Fin 3 → ℝ³} (hq : Sym 0 q)
    {x z g : ℕ → ℝ} {p : ℕ → Fin 3 → ℝ³} (lx : Tendsto x atTop (𝓝 x₀)) (lz : Tendsto z atTop (𝓝 z₀)) (lg : Tendsto g atTop (𝓝 0))
    (lp : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (q i))) (hp : ∀ k, Sym (g k) (p k)) (hxz : ∀ k, 1 / 2 ≤ x k - z k)
    {R B : M₃} (hR : R ∈ SO3) {τ : ℝ²} {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} {c : ℕ → ℝ} (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (lRi : Tendsto Ri atTop (𝓝 R)) (lR : Tendsto Ro atTop (𝓝 R)) (hc : ∀ k, 0 < c k)
    (lB : Tendsto (fun k => c k • (Ri k - Ro k)) atTop (𝓝 B)) (lτ : Tendsto (fun k => c k • o k) atTop (𝓝 τ))
    (hP : ∀ k, Pass (cap (x k) (z k) (p k)) (Ri k) (o k) (Ro k))
    (hn : ⟪sideNormal q 1, view R⟫ = 0) (hf : sh R (q 0 - q 2) ≠ 0) :
    ⟪sh R (sideNormal q 1), τ + sh B (sideVertex x₀ z₀ q 1)⟫ ≤ 0 := by
  have Eq := hq.edges
  have lsh : ∀ {Q : ℕ → M₃}, Tendsto Q atTop (𝓝 R) → ∀ i, Tendsto (fun k => sh (Q k) (p k i)) atTop (𝓝 (sh R (q i))) :=
    fun hQ i => tendsto_sh hQ (lp i)
  have hnv : sideNormal q 1 = q 0 + q 2 - (2 : ℝ) • q 1 := by
    rw [sideNormal, Fin.sum_univ_three]; module
  have h10 : ⟪q 1, q 0⟫ = 0 := by rw [real_inner_comm]; exact Eq.h01
  have h20 : ⟪q 2, q 0⟫ = 0 := by rw [real_inner_comm]; exact Eq.h02
  have h21 : ⟪q 2, q 1⟫ = 0 := by rw [real_inner_comm]; exact Eq.h12
  have n0 : ⟪sideNormal q 1, q 0⟫ = 1 := by
    rw [hnv, inner_sub_left, inner_add_left, real_inner_smul_left, Eq.h0, h20, h10]; norm_num
  have n1 : ⟪sideNormal q 1, q 1⟫ = -2 := by
    rw [hnv, inner_sub_left, inner_add_left, real_inner_smul_left, Eq.h1, h21, Eq.h01]; norm_num
  have n2 : ⟪sideNormal q 1, q 2⟫ = 1 := by
    rw [hnv, inner_sub_left, inner_add_left, real_inner_smul_left, Eq.h2, Eq.h02, Eq.h12]; norm_num
  -- the screen directions
  let N : ℕ → ℝ² := fun k => sh (Ro k) (p k 0) + sh (Ro k) (p k 2) - (2 : ℝ) • sh (Ro k) (p k 1)
  let F : ℕ → ℝ² := fun k => sh (Ro k) (p k 0) - sh (Ro k) (p k 2)
  let m : ℕ → ℝ² := fun k => N k - (⟪N k, F k⟫ / ⟪F k, F k⟫) • F k
  have lN : Tendsto N atTop (𝓝 (sh R (sideNormal q 1))) := by
    have h := ((lsh lR 0).add (lsh lR 2)).sub ((lsh lR 1).const_smul (2 : ℝ))
    rwa [← sh_smul_right, ← ArcCap.sh_add_right, ← sh_sub_right, ← hnv] at h
  have lF : Tendsto F atTop (𝓝 (sh R (q 0 - q 2))) := by
    rw [sh_sub_right]; exact (lsh lR 0).sub (lsh lR 2)
  have hFF : ⟪sh R (q 0 - q 2), sh R (q 0 - q 2)⟫ ≠ 0 := inner_self_ne_zero.2 hf
  have hNF : ⟪sh R (sideNormal q 1), sh R (q 0 - q 2)⟫ = 0 := by
    rw [inner_sh_of_view hR hn, inner_sub_right, n0, n2, sub_self]
  have lm : Tendsto m atTop (𝓝 (sh R (sideNormal q 1))) := by
    have h := lN.sub (((lN.inner lF).div (lF.inner lF) hFF).smul lF)
    rwa [hNF, zero_div, zero_smul, sub_zero] at h
  -- the levels
  have ll : ∀ {Q : ℕ → M₃}, Tendsto Q atTop (𝓝 R) → ∀ i {r : ℝ}, ⟪sideNormal q 1, q i⟫ = r →
      Tendsto (fun k => ⟪m k, sh (Q k) (p k i)⟫) atTop (𝓝 r) := by
    intro Q hQ i r hr
    rw [← hr, ← inner_sh_of_view hR hn]
    exact lm.inner (lsh hQ i)
  have o0 := ll lR 0 n0
  have o1 := ll lR 1 n1
  have o2 := ll lR 2 n2
  have i0 := ll lRi 0 n0
  have i1 := ll lRi 1 n1
  have i2 := ll lRi 2 n2
  have lw : ∀ i, Tendsto (fun k => cap (x k) (z k) (p k) i) atTop (𝓝 (cap x₀ z₀ q i)) := by
    intro i
    rcases cap_cases i with h | ⟨l, h⟩ | ⟨l, h⟩ <;> simp only [h]
    · exact tendsto_const_nhds
    · exact lp l
    · exact (lx.smul (tendsto_finsetSum _ fun j _ => lp j)).add ((lz.sub lx).smul (lp l))
  have lcap : ∀ i, Tendsto (fun k => ⟪m k, sh (Ro k) (cap (x k) (z k) (p k) i)⟫) atTop (𝓝 ⟪sideNormal q 1, cap x₀ z₀ q i⟫) := by
    intro i
    rw [← inner_sh_of_view hR hn]
    exact lm.inner (tendsto_sh lR (lw i))
  have c0 : ⟪sideNormal q 1, cap x₀ z₀ q 0⟫ = 0 := inner_zero_right _
  have cl : ∀ a b c : ℝ, ⟪sideNormal q 1, a • q 0 + b • q 1 + c • q 2⟫ = a - 2 * b + c := by
    intro a b c
    simp only [inner_add_right, inner_smul_right, n0, n1, n2]; ring
  have c4 : ⟪sideNormal q 1, cap x₀ z₀ q 4⟫ = z₀ - x₀ := (cl _ _ _).trans (by ring)
  have c5 : ⟪sideNormal q 1, cap x₀ z₀ q 5⟫ = 2 * (x₀ - z₀) := (cl _ _ _).trans (by ring)
  have c6 : ⟪sideNormal q 1, cap x₀ z₀ q 6⟫ = z₀ - x₀ := (cl _ _ _).trans (by ring)
  have e02 : ∀ᶠ k in atTop, ⟪m k, sh (Ro k) (p k 0)⟫ = ⟪m k, sh (Ro k) (p k 2)⟫ := by
    filter_upwards [(lF.inner lF).eventually_ne hFF] with k hk
    rw [← sub_eq_zero, ← inner_sub_right]
    change ⟪N k - (⟪N k, F k⟫ / ⟪F k, F k⟫) • F k, F k⟫ = 0
    rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hk, sub_self]
  have etop : ∀ᶠ k in atTop, ∀ i : Fin 7, i = 0 ∨ i = 4 ∨ i = 6 →
      ⟪m k, sh (Ro k) (cap (x k) (z k) (p k) i)⟫ < ⟪m k, sh (Ro k) (p k 0)⟫ := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i = 0 ∨ i = 4 ∨ i = 6
    · refine ((lcap i).eventually_lt o0 ?_).mono fun k hk _ => hk
      rcases hi with rfl | rfl | rfl
      · rw [c0]; norm_num
      · rw [c4]; linarith
      · rw [c6]; linarith
    · exact Eventually.of_forall fun k h => absurd h hi
  have elow : ∀ᶠ k in atTop, ∀ i, ⟪m k, sh (Ro k) (p k 1)⟫ ≤ ⟪m k, sh (Ro k) (cap (x k) (z k) (p k) i)⟫ := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i = 2
    · subst hi; exact Eventually.of_forall fun k => le_rfl
    · refine (o1.eventually_lt (lcap i) ?_).mono fun k hk => hk.le
      fin_cases i
      · change _ < ⟪sideNormal q 1, cap x₀ z₀ q 0⟫; rw [c0]; norm_num
      · change _ < ⟪sideNormal q 1, q 0⟫; rw [n0]; norm_num
      · exact absurd rfl hi
      · change _ < ⟪sideNormal q 1, q 2⟫; rw [n2]; norm_num
      · change _ < ⟪sideNormal q 1, cap x₀ z₀ q 4⟫; rw [c4]; linarith
      · change _ < ⟪sideNormal q 1, cap x₀ z₀ q 5⟫; rw [c5]; linarith
      · change _ < ⟪sideNormal q 1, cap x₀ z₀ q 6⟫; rw [c6]; linarith
  have e10 := o1.eventually_lt o0 (by norm_num)
  have ea : ∀ᶠ k in atTop, 0 < ⟪m k, sh (Ri k) (p k 0)⟫ + ⟪m k, sh (Ri k) (p k 2)⟫ - 2 * ⟪m k, sh (Ri k) (p k 1)⟫ :=
    ((i0.add i2).sub (i1.const_mul 2)).eventually (lt_mem_nhds (by norm_num))
  have lH : Tendsto (fun k => 2 * ((2 * x k + z k - 1) / 3)) atTop (𝓝 (2 * ((2 * x₀ + z₀ - 1) / 3))) :=
    ((((lx.const_mul 2).add lz).sub_const 1).div_const 3).const_mul 2
  have lG : Tendsto (fun k => 1 + 2 * g k) atTop (𝓝 (1 + 2 * 0)) := (lg.const_mul 2).const_add 1
  have esmall := ((((lg.const_sub 1).const_mul 2).mul ((i0.add i1).add i2).abs).add
    (lH.mul ((lG.mul (i0.sub i2).abs).const_mul 3))).eventually_lt
      (lH.mul (lG.mul (((o0.add o2).sub (o1.const_mul 2)).add ((i0.add i2).sub (i1.const_mul 2))))) (by norm_num; linarith)
  have eg : ∀ᶠ k in atTop, g k < 1 := lg.eventually (gt_mem_nhds one_pos)
  have eg' : ∀ᶠ k in atTop, 0 < 1 + 2 * g k := lG.eventually (lt_mem_nhds (by norm_num))
  have ez : ∀ᶠ k in atTop, 0 < z k := lz.eventually (lt_mem_nhds hz)
  have hv : cap x₀ z₀ q 5 = sideVertex x₀ z₀ q 1 := by
    change x₀ • q 0 + z₀ • q 1 + x₀ • q 2 = _
    rw [sideVertex, Fin.sum_univ_three]; module
  have l : Tendsto (fun k => ⟪m k, c k • o k + sh (c k • (Ri k - Ro k)) (cap (x k) (z k) (p k) 5)⟫) atTop
      (𝓝 ⟪sh R (sideNormal q 1), τ + sh B (sideVertex x₀ z₀ q 1)⟫) := by
    rw [← hv]
    exact lm.inner (lτ.add (tendsto_sh lB (lw 5)))
  refine le_of_tendsto l ?_
  filter_upwards [e02, etop, elow, e10, ea, esmall, eg, eg', ez] with k k1 k2 k3 k4 k5 k6 k7 k8 k9
  rw [sh_smul, ← smul_add, inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (hc k).le
    (middle_inward (hp k) k7 k8 k9 (hxz k) (hRi k) (hRo k) (hP k) k1 k2 k3 k4 k5.le k6)

/-! ## Rigidity with the rows of the three sides -/

/-- A weaker form of `RigidAt` for the points `cap x z q`: each nonzero motion moves all extreme points outward in some screen direction, or it moves
the vertex at one of the three sides outward, in the direction orthogonal to this side and to the axis. The second case is allowed only if
that direction lies in the screen. It does not ask how the ends of the side move. -/
def RigidWithSides (x z : ℝ) (q : Fin 3 → ℝ³) (u : ℝ³) : Prop :=
  ∀ ω τ : ℝ³, ω ≠ 0 →
    (∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ∀ i, (∀ j, ⟪m, cap x z q j⟫ ≤ ⟪m, cap x z q i⟫) → 0 < ⟪m, MinimalityExtra.cross ω (cap x z q i) + τ⟫) ∨
    ∃ k, ⟪sideNormal q k, u⟫ = 0 ∧ 0 < ⟪sideNormal q k, MinimalityExtra.cross ω (sideVertex x z q k) + τ⟫

theorem _root_.Robust.RigidAt.withSides {x z : ℝ} {q : Fin 3 → ℝ³} {u : ℝ³} (h : RigidAt (cap x z q) u) : RigidWithSides x z q u :=
  fun ω τ hω => Or.inl (h ω τ hω)

theorem sideNormal_perm (q : Fin 3 → ℝ³) (ρ : Equiv.Perm (Fin 3)) (k : Fin 3) : sideNormal (q ∘ ρ) k = sideNormal q (ρ k) := by
  simp only [sideNormal, Function.comp, Equiv.sum_comp ρ q]

theorem sideVertex_perm (x z : ℝ) (q : Fin 3 → ℝ³) (ρ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    sideVertex x z (q ∘ ρ) k = sideVertex x z q (ρ k) := by
  simp only [sideVertex, Function.comp, Equiv.sum_comp ρ q]

/-- **No limit of passages.** `cap x₀ z₀ q` satisfies the weaker rigidity at the view of `R`, and this view is not parallel to one of the three sides.
Then it is not a limit of passages of solids `cap x z p` with `x - z ≥ 1 / 2` whose two rotations tend to `R`. -/
theorem RigidWithSides.no_limit {x₀ z₀ : ℝ} (hx1 : x₀ < 1) (hz : 0 < z₀) (hxz₀ : 1 / 2 ≤ x₀ - z₀) {q : Fin 3 → ℝ³} (hq : Sym 0 q)
    {x z g : ℕ → ℝ} {p : ℕ → Fin 3 → ℝ³} (lx : Tendsto x atTop (𝓝 x₀)) (lz : Tendsto z atTop (𝓝 z₀)) (lg : Tendsto g atTop (𝓝 0))
    (lp : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (q i))) (hp : ∀ k, Sym (g k) (p k)) (hxz : ∀ k, 1 / 2 ≤ x k - z k)
    {R : M₃} (hR : R ∈ SO3) (h : RigidWithSides x₀ z₀ q (view R)) (hside : ∀ i j, i ≠ j → sh R (q i - q j) ≠ 0)
    {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (lRi : Tendsto Ri atTop (𝓝 R)) (lR : Tendsto Ro atTop (𝓝 R)) (hP : ∀ k, Pass (cap (x k) (z k) (p k)) (Ri k) (o k) (Ro k)) : False := by
  have ld : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0) := by simpa using lRi.sub lR
  obtain ⟨φ, c, B, τ, hφ, hc, hB, hne, lB, lτ⟩ := exists_limit_motion lR hRi hRo ld hP
  have hφ' := hφ.tendsto_atTop
  have lw : ∀ i, Tendsto (fun k => cap (x (φ k)) (z (φ k)) (p (φ k)) i) atTop (𝓝 (cap x₀ z₀ q i)) := by
    intro i
    refine Tendsto.comp (g := fun k => cap (x k) (z k) (p k) i) ?_ hφ'
    rcases cap_cases i with h | ⟨l, h⟩ | ⟨l, h⟩ <;> simp only [h]
    · exact tendsto_const_nhds
    · exact lp l
    · exact (lx.smul (tendsto_finsetSum _ fun j _ => lp j)).add ((lz.sub lx).smul (lp l))
  have row := fun {m : ℝ²} (hm : m ≠ 0) => exists_row lw (lR.comp hφ') hc lB lτ (fun k => hP (φ k)) hm
  by_cases hB0 : B = 0
  · -- a translation
    have hτ : τ ≠ 0 := hne.resolve_left fun h => h hB0
    obtain ⟨i, -, hi⟩ := row hτ
    have h0 : sh B (cap x₀ z₀ q i) = 0 := by
      rw [hB0]; ext k; fin_cases k <;> simp [sh_eq]
    rw [h0, add_zero] at hi
    exact absurd hi (not_le.2 (real_inner_self_pos.2 hτ))
  obtain ⟨ω, σ, hω, H⟩ := exists_axis hR hB hB0 τ
  rcases h ω σ hω with ⟨m, hm, hi⟩ | ⟨k, hk, hk'⟩
  · have hm0 : sh R m ≠ 0 := by
      intro h0
      have h1 : ∀ x, ⟪m, x⟫ = 0 := fun x => by rw [← inner_sh_of_view hR hm, h0, inner_zero_left]
      have h2 := hi 0 fun j => by rw [h1, h1]
      rw [h1] at h2
      exact lt_irrefl _ h2
    obtain ⟨i, h1, h2⟩ := row hm0
    rw [H _ _ hm] at h2
    simp only [inner_sh_of_view hR hm] at h1
    exact absurd (hi i h1) (not_lt.2 h2)
  · obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin 3), ρ 1 = k := ⟨Equiv.swap 1 k, Equiv.swap_apply_left _ _⟩
    subst hρ
    rw [← sideNormal_perm] at hk
    have h1 := middle_row (x := x ∘ φ) (z := z ∘ φ) (g := g ∘ φ) (p := fun k => p (φ k) ∘ ρ) hx1 hz hxz₀ (hq.perm ρ) (lx.comp hφ')
      (lz.comp hφ') (lg.comp hφ') (fun i => (lp (ρ i)).comp hφ') (fun k => (hp (φ k)).perm ρ) (fun k => hxz (φ k)) hR
      (fun k => hRi (φ k)) (fun k => hRo (φ k)) (lRi.comp hφ') (lR.comp hφ') hc lB lτ
      (fun k => Pass.range (hP (φ k)) (cap_perm _ _ _ ρ) (cap_perm' _ _ _ ρ)) hk
      (hside _ _ (ρ.injective.ne (by decide)))
    rw [H _ _ hk, sideNormal_perm, sideVertex_perm] at h1
    exact absurd hk' (not_lt.2 h1)

end ThreefoldNear
