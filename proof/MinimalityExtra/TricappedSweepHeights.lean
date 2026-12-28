module

public import MinimalityExtra.ViewsAlongAHubFace

@[expose] public section

/-!
# A sweep of views through a tetrahedron with three caps: the heights

The hub is `0`, the base is `123` with edge vectors `l`, `m`, `w` from the hub, and `y = w - m`, `z = w - l`. For `j` a little larger than `d₂` we move
through the views
`w - j y + R z`, where `R` increases. The heights of the vertices are affine functions of `R`.

* `rows`: inequalities for the products of `l`, `m`, `w`, for a solid that is not locally Rupert.
* `start_pos`: at the first view of the sweep the corners `1` and `2` are higher than `3`.
* `continuation`: if at one view of the sweep `0` and `5` are lower than `3`, and `3` is lower than `1` and `2`, then the solid is locally Rupert,
  as soon as the four kinds of views can be opened (`Openings`).
* `tie`: the sweep reaches the point where `1` and `3` are level with `5` lower than `3`.
* `both_pos`: so `1` and `2` stay higher than `3` up to the end of the sweep.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront

namespace Minimality.TricappedSweep

/-! ### The views and the heights -/

/-- `y = w - m`. -/
noncomputable def yv (x : Fin 7 → ℝ³) : ℝ³ := (x 3 - x 0) - (x 2 - x 0)

/-- `z = w - l`. -/
noncomputable def zv (x : Fin 7 → ℝ³) : ℝ³ := (x 3 - x 0) - (x 1 - x 0)

/-- The view `w - j y + R z`. -/
noncomputable def sv (x : Fin 7 → ℝ³) (j R : ℝ) : ℝ³ := (x 3 - x 0) - j • yv x + R • zv x

/-- The height of the vertex `a` above the hub. -/
noncomputable def ht (x : Fin 7 → ℝ³) (j R : ℝ) (a : Fin 7) : ℝ := ⟪x a - x 0, sv x j R⟫

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³} {j R : ℝ}

theorem ht_affine (a : Fin 7) (j R : ℝ) : ht x j R a = ht x j 0 a + R * ⟪x a - x 0, zv x⟫ := by
  simp only [ht, sv, inner_add_right, real_inner_smul_right, zero_smul, inner_zero_right]; ring

/-- `X = h₂ - h₃`. -/
theorem diff_two : ht x j R 2 - ht x j R 3 = j * ⟪yv x, yv x⟫ - ⟪x 3 - x 0, yv x⟫ - R * ⟪yv x, zv x⟫ := by
  have k : ht x j R 2 - ht x j R 3 = -⟪yv x, sv x j R⟫ := by simp only [ht, yv, inner_sub_left]; ring
  rw [k, sv, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 3 - x 0) (yv x)]; ring

/-- `T = h₁ - h₃`. -/
theorem diff_one : ht x j R 1 - ht x j R 3 = j * ⟪yv x, zv x⟫ - ⟪x 3 - x 0, zv x⟫ - R * ⟪zv x, zv x⟫ := by
  have k : ht x j R 1 - ht x j R 3 = -⟪zv x, sv x j R⟫ := by simp only [ht, zv, inner_sub_left]; ring
  rw [k, sv, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 3 - x 0) (zv x), real_inner_comm (yv x)
      (zv x)]; ring

/-- The square of the view. -/
theorem sv_sq : ⟪sv x j R, sv x j R⟫ = ht x j R 3 + j * (ht x j R 2 - ht x j R 3) - R * (ht x j R 1 - ht x j R 3) := by
  have k2 : ht x j R 2 - ht x j R 3 = -⟪yv x, sv x j R⟫ := by simp only [ht, yv, inner_sub_left]; ring
  have k1 : ht x j R 1 - ht x j R 3 = -⟪zv x, sv x j R⟫ := by simp only [ht, zv, inner_sub_left]; ring
  have k : ⟪sv x j R, sv x j R⟫ = ⟪x 3 - x 0, sv x j R⟫ - j * ⟪yv x, sv x j R⟫ + R * ⟪zv x, sv x j R⟫ := by
    conv_lhs => arg 2; rw [sv]
    rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  rw [k, k1, k2, ht]; ring

theorem coords (F : Frame x d b e f g) (j R : ℝ) : ⟪e, sv x j R⟫ = -R ∧ ⟪f, sv x j R⟫ = j ∧ ⟪g, sv x j R⟫ = 1 - j + R := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [sv, yv, zv, inner_add_right, inner_sub_right, real_inner_smul_right, F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3] <;> ring

theorem sv_ne (F : Frame x d b e f g) (hj : j ≠ 0) : sv x j R ≠ 0 := fun h => by
  have := (coords F j R).2.1
  rw [h, inner_zero_right] at this; exact hj this.symm

theorem sq_pos (F : Frame x d b e f g) (hj : j ≠ 0) : 0 < ht x j R 3 + j * (ht x j R 2 - ht x j R 3) - R * (ht x j R 1 - ht x j R 3) := by
  rw [← sv_sq]; exact real_inner_self_pos.2 (sv_ne F hj)

theorem cap_height {i k n p : Fin 7} (C : Cap x d b i k n p) (j R : ℝ) :
    D d b i k n * ht x j R p = -(d i) * ht x j R i + b i k * ht x j R k + b i n * ht x j R n := by
  have := C.inner (sv x j R)
  simpa only [ht, real_inner_comm (sv x j R)] using this

/-! ### The walls -/

/-- The face `024` is visible below this value. -/
noncomputable def R0 (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (j : ℝ) : ℝ := (j - 1) * b 3 1 / (b 3 1 - d 3)

/-- The face `025` is visible below this value. -/
noncomputable def R1 (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (j : ℝ) : ℝ := (j - 1) * d 1 / (d 1 - b 1 3)

/-- The face `035` is visible above this value. -/
noncomputable def Rb (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (j : ℝ) : ℝ := j * d 1 / b 1 2

/-- The face `124` is visible below this value. -/
def Rc (d : Fin 7 → ℝ) (j : ℝ) : ℝ := j + d 3 - 1

/-- The first view of the sweep. -/
noncomputable def Rs (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (j : ℝ) : ℝ := max 0 (j * (1 - d 3 / b 3 2) - 1)

/-! ### The inequalities for a solid that is not locally Rupert -/

/-- The hypotheses of both versions of the theorem. -/
structure Shape (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) : Prop where
  h1 : 1 ≤ d 1
  h2 : 1 ≤ d 2
  h3 : 1 ≤ d 3
  c12 : b 1 2 < d 1
  c13 : b 1 3 < d 1
  c23 : b 2 3 < d 2

structure Rows (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) : Prop where
  b21 : d 2 < b 2 1
  b31 : d 3 < b 3 1
  b32 : d 3 < b 3 2
  V0 : 0 < ⟪x 3 - x 0, yv x⟫
  VA : ⟪x 3 - x 0, yv x⟫ < ⟪yv x, zv x⟫
  BC : ⟪x 3 - x 0, zv x⟫ < ⟪zv x, zv x⟫
  VY : ⟪x 3 - x 0, yv x⟫ < ⟪yv x, yv x⟫
  BV : ⟪x 3 - x 0, zv x⟫ < ⟪x 3 - x 0, yv x⟫
  uA : ⟪yv x, zv x⟫ ≤ d 2 / b 2 1 * ⟪yv x, yv x⟫
  fold : 1 ≤ d 3 / b 3 1 + d 2 / b 2 1
  slope : (1 - d 3 / b 3 2) * (⟪zv x, zv x⟫ - ⟪x 3 - x 0, zv x⟫) ≤ ⟪yv x, zv x⟫ - ⟪x 3 - x 0, yv x⟫
  Mz : 0 ≤ ⟪x 6 - x 0, zv x⟫

theorem rows (F : Frame x d b e f g) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (S : Shape d b) : Rows x d b := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, b31, b32, b21⟩ := Minimality.PathInTheBasePlane.order F.T hx hN S.c12.le S.c13.le S.c23.le
  have V := Minimality.PathInTheBasePlane.acute_base F.T hx hN b21 b32
  have P := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have B21 := F.T.cj.b0
  have B32 := F.T.ck.b1
  have c12 := real_inner_comm (x 1 - x 0) (x 2 - x 0)
  have c13 := real_inner_comm (x 1 - x 0) (x 3 - x 0)
  have c23 := real_inner_comm (x 2 - x 0) (x 3 - x 0)
  have s2 : d 2 / b 2 1 ≤ 1 := (div_le_one B21).2 b21.le
  have s3 : d 3 / b 3 2 ≤ 1 := (div_le_one B32).2 b32.le
  have su : d 1 * (d 2 / b 2 1) ≤ b 1 2 := by
    rw [mul_div_assoc', div_le_iff₀ B21]; exact F.T.ij.le
  have I1 := interval F.T.rot hx hN b21 (s := d 2 / b 2 1) (by rw [mul_div_cancel₀ _ B21.ne']) s2 su
  have I2 := interval F.T hx hN b32 (s := d 3 / b 3 2) (by rw [mul_div_cancel₀ _ B32.ne']) s3
    (by rw [mul_div_assoc', div_le_iff₀ B32]; exact F.T.jk.le)
  have v1 : view x 3 1 2 (1 - d 2 / b 2 1) (d 2 / b 2 1) = (d 2 / b 2 1) • yv x - zv x := by simp only [view, yv, zv]; module
  have v2 : view x 1 2 3 (1 - d 3 / b 3 2) (d 3 / b 3 2) = (1 - d 3 / b 3 2) • zv x - yv x := by simp only [view, yv, zv]; module
  obtain ⟨-, -, k3, -⟩ := I1
  obtain ⟨k5, -⟩ := I2
  rw [v1] at k3
  rw [v2] at k5
  have e3 : x 3 - x 2 = yv x := by simp only [yv]; abel
  have e1 : x 1 - x 0 = (x 3 - x 0) - zv x := by simp only [zv]; abel
  rw [e3, inner_sub_right, real_inner_smul_right] at k3
  rw [e1, inner_sub_right, real_inner_smul_right, inner_sub_left (x 3 - x 0) (zv x), inner_sub_left (x 3 - x 0) (zv x), real_inner_comm (yv x) (zv x)] at k5
  have M := inner_cap_nonneg F.T.rot.rot hx hN b31.le
  have e31 : x 3 - x 1 = zv x := by simp only [zv]; abel
  rw [e31] at M
  have fl := folds F.T.rot hx hN
  refine ⟨b21, b31, b32, ?_, ?_, ?_, ?_, ?_, by linarith, fl, by linarith, M⟩ <;>
    simp only [yv, zv] <;> generalize x 1 - x 0 = l, x 2 - x 0 = m, x 3 - x 0 = w at * <;>
    simp only [inner_sub_left, inner_sub_right] <;> linarith [real_inner_comm l m, real_inner_comm l w, real_inner_comm m w]

/-! ### The first view -/

theorem start_pos (F : Frame x d b e f g) (r : Rows x d b) (hj : 1 < j) :
    0 < ht x j (Rs d b j) 2 - ht x j (Rs d b j) 3 ∧ 0 < ht x j (Rs d b j) 1 - ht x j (Rs d b j) 3 := by
  have d3 := F.T.ck.d0
  have B32 := F.T.ck.b1
  have s0 : 0 < d 3 / b 3 2 := div_pos d3 B32
  have s1 : d 3 / b 3 2 < 1 := (div_lt_one B32).2 r.b32
  have u1 : d 2 / b 2 1 < 1 := (div_lt_one F.T.cj.b0).2 r.b21
  have Y0 : 0 < ⟪yv x, yv x⟫ := r.V0.trans r.VY
  have A0 : 0 < ⟪yv x, zv x⟫ := r.V0.trans r.VA
  have AY : ⟪yv x, zv x⟫ < ⟪yv x, yv x⟫ := by
    have := mul_lt_mul_of_pos_right u1 Y0
    linarith [r.uA]
  have R0' : 0 ≤ Rs d b j := le_max_left _ _
  have Rj : Rs d b j ≤ j - 1 := max_le (by linarith) (by linarith [mul_pos (zero_lt_one.trans hj) s0])
  constructor
  · rw [diff_two]
    have := mul_le_mul_of_nonneg_right Rj A0.le
    have := mul_pos (zero_lt_one.trans hj) (sub_pos.2 AY)
    linarith [r.VA]
  · rw [diff_one]
    have j0 : 0 < j := zero_lt_one.trans hj
    rcases le_total (j * (1 - d 3 / b 3 2) - 1) 0 with h | h
    · rw [show Rs d b j = 0 from max_eq_left h]
      have := mul_lt_mul_of_pos_right hj A0
      linarith [r.VA, r.BV]
    · rw [show Rs d b j = j * (1 - d 3 / b 3 2) - 1 from max_eq_right h]
      have p : 0 < ⟪x 3 - x 0, yv x⟫ - (1 - d 3 / b 3 2) * ⟪x 3 - x 0, zv x⟫ := by
        rcases le_total 0 ⟪x 3 - x 0, zv x⟫ with k | k
        · have := mul_nonneg s0.le k
          linarith [r.BV]
        · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 s1.le) k
          linarith [r.V0]
      have q : 0 ≤ ⟪yv x, zv x⟫ - (1 - d 3 / b 3 2) * ⟪zv x, zv x⟫ := by linarith [r.slope]
      have := mul_nonneg j0.le q
      linarith [r.BC]

/-! ### Affine functions -/

/-- An affine function that is positive at `t > s` is positive on `(a, t]`, where `a = s` or `a` is a zero. -/
theorem after_zero {p q s t : ℝ} (st : s < t) (h : 0 < p + q * t) :
    ∃ a, s ≤ a ∧ a < t ∧ (∀ r, a < r → r ≤ t → 0 < p + q * r) ∧ (a = s ∧ 0 < p + q * a ∨ p + q * a = 0) := by
  rcases lt_or_ge 0 (p + q * s) with hs | hs
  · refine ⟨s, le_rfl, st, fun r r1 r2 => ?_, Or.inl ⟨rfl, hs⟩⟩
    have key : (p + q * r) * (t - s) = (p + q * s) * (t - r) + (p + q * t) * (r - s) := by ring
    have := mul_nonneg hs.le (sub_nonneg.2 r2)
    have := mul_pos h (sub_pos.2 r1)
    exact pos_of_mul_pos_left (by linarith) (sub_pos.2 st).le
  · have q0 : 0 < q := pos_of_mul_pos_left (show 0 < q * (t - s) by linarith) (sub_pos.2 st).le
    have e : p + q * (-p / q) = 0 := by field_simp; ring
    refine ⟨-p / q, ?_, ?_, fun r r1 _ => ?_, Or.inr e⟩
    · rw [le_div_iff₀ q0]; linarith
    · rw [div_lt_iff₀ q0]; linarith
    · have := mul_lt_mul_of_pos_left r1 q0
      linarith

/-! ### The continuation -/

/-- `1` and `2` are higher than `3`, and `3` is higher than `0`, `5`. -/
structure Good (x : Fin 7 → ℝ³) (j R : ℝ) : Prop where
  X : ht x j R 3 < ht x j R 2
  T : ht x j R 3 < ht x j R 1
  N : 0 < ht x j R 3
  E : ht x j R 5 < ht x j R 3

/-- The four kinds of views between `Rs` and the end of the sweep, and what is needed to open each of them. -/
structure Openings (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (j : ℝ) : Prop where
  o1 : ∀ R, Rs d b j < R → R < R1 d b j → R < Rb d b j → R < R0 d b j → R < Rc d j → Good x j R → IsLocallyRupert (univ.image x)
  o2 : ∀ R, Rs d b j < R → R < R1 d b j → R < Rb d b j → R0 d b j < R → R < Rc d j → Good x j R → ht x j R 3 < ht x j R 4 → IsLocallyRupert (univ.image x)
  o3 : ∀ R, Rs d b j < R → R < R1 d b j → R < Rb d b j → R < R0 d b j → Rc d j < R → Good x j R → ht x j R 2 > ht x j R 1 → IsLocallyRupert (univ.image x)
  o4 : ∀ R, Rs d b j < R → R < R1 d b j → R < Rb d b j → R0 d b j < R → Rc d j < R → Good x j R → IsLocallyRupert (univ.image x)

/-- The walls are beyond the first view. -/
theorem Rs_lt (F : Frame x d b e f g) (S : Shape d b) (r : Rows x d b) (hj : 1 < j) :
    Rs d b j < R0 d b j ∧ Rs d b j < R1 d b j ∧ Rs d b j < Rb d b j ∧ Rs d b j < Rc d j := by
  have d3 := F.T.ck.d0
  have s0 : 0 < d 3 / b 3 2 := div_pos d3 F.T.ck.b1
  have j0 : 0 < j := zero_lt_one.trans hj
  have Rj : Rs d b j ≤ j - 1 := max_le (by linarith) (by linarith [mul_pos j0 s0])
  have P := F.T.ci.d0
  have B12 := F.T.ci.b0
  have B13 := F.T.ci.b1
  have k0 : j - 1 < R0 d b j := by
    rw [R0, lt_div_iff₀ (sub_pos.2 r.b31)]
    exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 hj)
  have k1 : j - 1 < R1 d b j := by
    rw [R1, lt_div_iff₀ (sub_pos.2 S.c13)]
    exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 hj)
  have kb : j < Rb d b j := by
    rw [Rb, lt_div_iff₀ B12]; exact mul_lt_mul_of_pos_left S.c12 j0
  have kc : j ≤ Rc d j := by have := S.h3; unfold Rc; linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem continuation (F : Frame x d b e f g) (S : Shape d b) (r : Rows x d b) (hJ : b 1 2 ≤ b 3 2) (hj : 1 < j) (O : Openings x d b j) {t : ℝ}
    (t0 : Rs d b j < t) (t1 : t < R1 d b j) (tb : t < Rb d b j) (G : Good x j t) : IsLocallyRupert (univ.image x) := by
  obtain ⟨w0, w1, wb, wc⟩ := Rs_lt F S r hj
  have j0 : j ≠ 0 := by linarith
  have A0 : 0 < ⟪yv x, zv x⟫ := r.V0.trans r.VA
  have C0 : 0 < ⟪zv x, zv x⟫ := by
    have := F.T.ci.d0
    refine real_inner_self_pos.2 fun h => ?_
    have := r.BC
    rw [h] at this; simp at this
  -- `X` and `T` decrease
  have mono : ∀ R ≤ t, ht x j R 3 < ht x j R 2 ∧ ht x j R 3 < ht x j R 1 := by
    intro R hR
    have X := G.X
    have T := G.T
    rw [← sub_pos, diff_two] at X ⊢
    rw [← sub_pos (b := ht x j R 3), diff_one]
    rw [← sub_pos, diff_one] at T
    have := mul_le_mul_of_nonneg_right hR A0.le
    have := mul_le_mul_of_nonneg_right hR C0.le
    exact ⟨by linarith, by linarith⟩
  have aff : ∀ R : ℝ, ht x j R 3 = ht x j 0 3 + ⟪x 3 - x 0, zv x⟫ * R ∧
      ht x j R 3 - ht x j R 5 = (ht x j 0 3 - ht x j 0 5) + (⟪x 3 - x 0, zv x⟫ - ⟪x 5 - x 0, zv x⟫) * R := by
    intro R
    rw [ht_affine 3 j R, ht_affine 5 j R]; exact ⟨by ring, by ring⟩
  obtain ⟨a1, s1, l1, p1, z1⟩ := after_zero (p := ht x j 0 3) (q := ⟪x 3 - x 0, zv x⟫) t0 (by rw [← (aff t).1]; exact G.N)
  obtain ⟨a2, s2, l2, p2, z2⟩ := after_zero (p := ht x j 0 3 - ht x j 0 5) (q := ⟪x 3 - x 0, zv x⟫ - ⟪x 5 - x 0, zv x⟫) t0
    (by rw [← (aff t).2]; exact sub_pos.2 G.E)
  obtain ⟨a, ea⟩ : ∃ a, a = max a1 a2 := ⟨_, rfl⟩
  have sa : Rs d b j ≤ a := ea ▸ s1.trans (le_max_left _ _)
  have at' : a < t := ea ▸ max_lt l1 l2
  have pos : ∀ R, a < R → R ≤ t → Good x j R := by
    intro R h1 h2
    refine ⟨(mono R h2).1, (mono R h2).2, ?_, ?_⟩
    · rw [(aff R).1]; exact p1 R ((le_max_left _ _).trans_lt (ea ▸ h1)) h2
    · rw [← sub_pos, (aff R).2]; exact p2 R ((le_max_right _ _).trans_lt (ea ▸ h1)) h2
  have cont : ∀ n : Fin 7, Continuous fun R => ht x j R n := fun n => by unfold ht sv; fun_prop
  have ev : ∀ {P : ℝ → ℝ}, Continuous P → 0 < P a → ∀ᶠ R in 𝓝[>] a, 0 < P R := fun c h =>
    (c.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have below : ∀ {c : ℝ}, a < c → ∀ᶠ R in 𝓝[>] a, R < c := fun h => (eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds
  have base : ∀ᶠ R in 𝓝[>] a, a < R ∧ R < t := Filter.Eventually.and self_mem_nhdsWithin (below at')
  have side0 : ∀ᶠ R in 𝓝[>] a, (a < R0 d b j → R < R0 d b j) ∧ (a < Rc d j → R < Rc d j) := by
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : a < R0 d b j
      · exact (below h).mono fun _ k _ => k
      · exact Filter.Eventually.of_forall fun _ k => absurd k h
    · by_cases h : a < Rc d j
      · exact (below h).mono fun _ k _ => k
      · exact Filter.Eventually.of_forall fun _ k => absurd k h
  -- at `a`, if it is not the first view
  have mid : a = Rs d b j ∧ 0 < ht x j a 3 ∧ 0 < ht x j a 3 - ht x j a 5 ∨
      0 < ht x j a 4 - ht x j a 3 ∧ (Rc d j ≤ a → 0 < ht x j a 2 - ht x j a 1) := by
    have N0 : 0 ≤ ht x j a 3 := by
      rw [(aff a).1]
      rcases lt_or_eq_of_le (ea ▸ le_max_left a1 a2 : a1 ≤ a) with h | h
      · exact (p1 a h at'.le).le
      · rw [← h]; rcases z1 with ⟨-, k⟩ | k <;> linarith
    have E0 : 0 ≤ ht x j a 3 - ht x j a 5 := by
      rw [(aff a).2]
      rcases lt_or_eq_of_le (ea ▸ le_max_right a1 a2 : a2 ≤ a) with h | h
      · exact (p2 a h at'.le).le
      · rw [← h]; rcases z2 with ⟨-, k⟩ | k <;> linarith
    have zero : a = Rs d b j ∧ 0 < ht x j a 3 ∧ 0 < ht x j a 3 - ht x j a 5 ∨ ht x j a 3 = 0 ∨ ht x j a 3 - ht x j a 5 = 0 := by
      rcases eq_or_lt_of_le N0 with h | h
      · exact Or.inr (Or.inl h.symm)
      rcases eq_or_lt_of_le E0 with h' | h'
      · exact Or.inr (Or.inr h'.symm)
      refine Or.inl ⟨?_, h, h'⟩
      have k1 : a1 = Rs d b j := by
        rcases z1 with ⟨k, -⟩ | k
        · exact k
        rcases max_choice a1 a2 with m | m
        · rw [← ea] at m; rw [← m, ← (aff a).1] at k; linarith
        · rw [← ea] at m
          rcases z2 with ⟨k2, -⟩ | k2
          · exact le_antisymm (by rw [← k2, ← m, ea]; exact le_max_left _ _) s1
          · rw [← m, ← (aff a).2] at k2; linarith
      have k2 : a2 = Rs d b j := by
        rcases z2 with ⟨k, -⟩ | k
        · exact k
        rcases max_choice a1 a2 with m | m
        · rw [← ea] at m
          exact le_antisymm (by rw [← k1, ← m, ea]; exact le_max_right _ _) s2
        · rw [← ea] at m; rw [← m, ← (aff a).2] at k; linarith
      rw [ea, k1, k2, max_self]
    rcases zero with h | h
    · exact Or.inl h
    refine Or.inr ?_
    have X := (mono a at'.le).1
    have T := (mono a at'.le).2
    have h4 := cap_height F.T.ck j a
    have h5 := cap_height F.T.ci j a
    have D3 := F.T.ck.D0
    have D1 := F.T.ci.D0
    have P := F.T.ci.d0
    have B31 := F.T.ck.b0
    have B32 := F.T.ck.b1
    have c3 := S.h3
    have eD3 : D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 := rfl
    have eD1 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
    have key : D d b 3 1 2 * (ht x j a 4 - ht x j a 3)
        = b 3 1 * (ht x j a 1 - ht x j a 3) + b 3 2 * (ht x j a 2 - ht x j a 3) - ht x j a 3 := by
      rw [mul_sub, h4, eD3]; ring
    have keyE : D d b 1 2 3 * (ht x j a 3 - ht x j a 5)
        = ht x j a 3 + d 1 * (ht x j a 1 - ht x j a 3) - b 1 2 * (ht x j a 2 - ht x j a 3) := by
      rw [mul_sub, h5, eD1]; ring
    have W : 0 < ht x j a 4 - ht x j a 3 := by
      refine pos_of_mul_pos_right (a := D d b 3 1 2) ?_ D3.le
      rw [key]
      have t1 := mul_pos B31 (sub_pos.2 T)
      have t2 := mul_pos B32 (sub_pos.2 X)
      rcases h with h | h
      · linarith
      · rw [h, mul_zero] at keyE
        have t3 := mul_nonneg (sub_nonneg.2 hJ) (sub_pos.2 X).le
        have t4 := mul_pos P (sub_pos.2 T)
        linarith
    refine ⟨W, fun ca => ?_⟩
    have sq := sq_pos (R := a) F j0
    have ja : j ≤ a := le_trans (by unfold Rc; linarith) ca
    have c12 := S.c12
    rcases h with h | h
    · have t1 := mul_le_mul_of_nonneg_right ja (sub_pos.2 T).le
      have : j * (ht x j a 1 - ht x j a 3) < j * (ht x j a 2 - ht x j a 3) := by linarith
      have := lt_of_mul_lt_mul_left this (by linarith)
      linarith
    · rw [h, mul_zero] at keyE
      have eN : ht x j a 3 = b 1 2 * (ht x j a 2 - ht x j a 3) - d 1 * (ht x j a 1 - ht x j a 3) := by linarith
      have t1 := mul_le_mul_of_nonneg_right (show j + d 1 ≤ a + b 1 2 + (d 1 - b 1 2) by linarith) (sub_pos.2 T).le
      have t2 := mul_lt_mul_of_pos_right (show j + b 1 2 < a + d 1 by linarith) (sub_pos.2 T)
      have : (j + b 1 2) * (ht x j a 1 - ht x j a 3) < (j + b 1 2) * (ht x j a 2 - ht x j a 3) := by
        linear_combination sq + t2 + (1 : ℝ) * eN
      have := lt_of_mul_lt_mul_left this (by linarith [F.T.ci.b0])
      linarith
  rcases mid with ⟨h, hN, hE⟩ | ⟨hW, hX⟩
  · have ev' : ∀ᶠ R in 𝓝[>] a, 0 < ht x j R 3 ∧ 0 < ht x j R 3 - ht x j R 5 := (ev (cont 3) hN).and (ev ((cont 3).sub (cont 5)) hE)
    obtain ⟨R, ⟨⟨r1, r2⟩, sd⟩, rN, rE⟩ := ((base.and side0).and ev').exists
    have G' : Good x j R := ⟨(mono R r2.le).1, (mono R r2.le).2, rN, sub_pos.1 rE⟩
    exact O.o1 R (sa.trans_lt r1) (r2.trans t1) (r2.trans tb) (sd.1 (h ▸ w0)) (sd.2 (h ▸ wc)) G'
  · have eW : ∀ᶠ R in 𝓝[>] a, 0 < ht x j R 4 - ht x j R 3 := ev ((cont 4).sub (cont 3)) hW
    have eX : ∀ᶠ R in 𝓝[>] a, Rc d j ≤ a → 0 < ht x j R 2 - ht x j R 1 := by
      by_cases h : Rc d j ≤ a
      · exact (ev ((cont 2).sub (cont 1)) (hX h)).mono fun _ k _ => k
      · exact Filter.Eventually.of_forall fun _ k => absurd k h
    obtain ⟨R, ⟨⟨r1, r2⟩, sd⟩, rW, rX⟩ := ((base.and side0).and (eW.and eX)).exists
    have G' := pos R r1 r2.le
    have s' := sa.trans_lt r1
    rcases lt_or_ge a (R0 d b j) with h0 | h0 <;> rcases lt_or_ge a (Rc d j) with hc | hc
    · exact O.o1 R s' (r2.trans t1) (r2.trans tb) (sd.1 h0) (sd.2 hc) G'
    · exact O.o3 R s' (r2.trans t1) (r2.trans tb) (sd.1 h0) (hc.trans_lt r1) G' (sub_pos.1 (rX hc))
    · exact O.o2 R s' (r2.trans t1) (r2.trans tb) (h0.trans_lt r1) (sd.2 hc) G' (sub_pos.1 rW)
    · exact O.o4 R s' (r2.trans t1) (r2.trans tb) (h0.trans_lt r1) (hc.trans_lt r1) G'

/-! ### The tie -/

/-- The value of `R` at which `1` and `3` are level. -/
noncomputable def RT (x : Fin 7 → ℝ³) (j : ℝ) : ℝ := (j * ⟪yv x, zv x⟫ - ⟪x 3 - x 0, zv x⟫) / ⟪zv x, zv x⟫

theorem zv_pos (r : Rows x d b) : 0 < ⟪zv x, zv x⟫ := by
  refine real_inner_self_pos.2 fun h => ?_
  have := r.BC
  rw [h] at this; simp at this

theorem level_RT (r : Rows x d b) : ht x j (RT x j) 1 - ht x j (RT x j) 3 = 0 := by
  rw [diff_one, RT, div_mul_cancel₀ _ (zv_pos r).ne']; ring

/-- The condition of the metric version: in the view in which `1`, `3` are level, with `j = d₂`, the vertex `5` is lower than `3`. -/
def Tie (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) : Prop := ht x (d 2) (RT x (d 2)) 5 < ht x (d 2) (RT x (d 2)) 3

theorem tie_near (h : Tie x d) : ∀ᶠ j in 𝓝[>] (d 2), ht x j (RT x j) 5 < ht x j (RT x j) 3 := by
  have c : Continuous fun j => ht x j (RT x j) 3 - ht x j (RT x j) 5 := by unfold ht sv RT; fun_prop
  exact ((c.continuousAt.eventually (lt_mem_nhds (sub_pos.2 h))).filter_mono nhdsWithin_le_nhds).mono fun _ k => sub_pos.1 k

/-- **The condition from the slopes.** `b₁₂ (b₂₁ + b₂₃ - d₂) < d₂` says that the tie holds. -/
theorem tie_of_slope (F : Frame x d b e f g) (S : Shape d b) (r : Rows x d b) (slope : b 1 2 * (b 2 1 + b 2 3 - d 2) < d 2)
    (gM : 0 ≤ ⟪x 6 - x 0, (x 3 - x 0) - d 2 • yv x - d 1 • zv x⟫) : Tie x d := by
  have d2 := F.T.cj.d0
  have B21 := F.T.cj.b0
  have B23 := F.T.cj.b1
  have D2 := F.T.cj.D0
  have c2 := S.h2
  have j0 : d 2 ≠ 0 := d2.ne'
  have A0 : 0 < ⟪yv x, zv x⟫ := r.V0.trans r.VA
  have R0' : 0 < RT x (d 2) := by
    refine div_pos ?_ (zv_pos r)
    have := mul_le_mul_of_nonneg_right c2 A0.le
    linarith [r.BV, r.VA]
  have T := level_RT (j := d 2) r
  have sq := sq_pos (R := RT x (d 2)) F j0
  rw [T, mul_zero, sub_zero] at sq
  unfold Tie
  obtain ⟨R, eR⟩ : ∃ R, R = RT x (d 2) := ⟨_, rfl⟩
  rw [← eR] at sq T R0' ⊢
  have h5 := cap_height F.T.ci (d 2) R
  have h6 := cap_height F.T.cj (d 2) R
  have eD1 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
  have eD2 : D d b 2 1 3 = 1 - d 2 + b 2 1 + b 2 3 := rfl
  have keyE : D d b 1 2 3 * (ht x (d 2) R 3 - ht x (d 2) R 5)
      = ht x (d 2) R 3 - b 1 2 * (ht x (d 2) R 2 - ht x (d 2) R 3) := by
    rw [mul_sub, h5, eD1]; linear_combination (d 1) * T
  refine sub_pos.1 (pos_of_mul_pos_right (a := D d b 1 2 3) ?_ F.T.ci.D0.le)
  rw [keyE, sub_pos]
  rcases le_or_gt (ht x (d 2) R 2 - ht x (d 2) R 3) 0 with X | X
  · have := mul_nonpos_of_nonneg_of_nonpos F.T.ci.b0.le X
    have := mul_nonpos_of_nonneg_of_nonpos d2.le X
    linarith
  -- the height of `6` is not negative
  have h60 : 0 ≤ ht x (d 2) R 6 := by
    have Mz := r.Mz
    have e : ht x (d 2) R 6 = ⟪x 6 - x 0, (x 3 - x 0) - d 2 • yv x - d 1 • zv x⟫ + (R + d 1) * ⟪x 6 - x 0, zv x⟫ := by
      simp only [ht, sv, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
    rw [e]
    exact add_nonneg gM (mul_nonneg (by linarith [F.T.ci.d0]) Mz)
  have k : D d b 2 1 3 * ht x (d 2) R 6 = (b 2 1 + b 2 3 - d 2) * ht x (d 2) R 3 - d 2 * (ht x (d 2) R 2 - ht x (d 2) R 3) := by
    rw [h6]; linear_combination (b 2 1) * T
  have k' := mul_nonneg D2.le h60
  rw [k] at k'
  have s0 : 0 < b 2 1 + b 2 3 - d 2 := by linarith [r.b21]
  have N0 : 0 < ht x (d 2) R 3 := pos_of_mul_pos_right ((mul_pos d2 X).trans_le (sub_nonneg.1 k')) s0.le
  have p := mul_lt_mul_of_pos_right slope X
  refine lt_of_mul_lt_mul_right (a := b 2 1 + b 2 3 - d 2) ?_ s0.le
  linear_combination p + sub_nonneg.1 k'

/-- **The first zero.** Up to the end of the sweep the corners `1` and `2` stay higher than `3`. -/
theorem both_pos (F : Frame x d b e f g) (S : Shape d b) (r : Rows x d b) (hJ : b 1 2 ≤ b 3 2) (hj : 1 < j) (O : Openings x d b j)
    (tie : ht x j (RT x j) 5 < ht x j (RT x j) 3) (hN : ¬ IsLocallyRupert (univ.image x)) {t : ℝ} (t1 : t ≤ R1 d b j) (tb : t ≤ Rb d b j) :
    ht x j t 3 < ht x j t 2 ∧ ht x j t 3 < ht x j t 1 := by
  by_contra hn
  have j0 : j ≠ 0 := by linarith
  have A0 : 0 < ⟪yv x, zv x⟫ := r.V0.trans r.VA
  have C0 := zv_pos r
  obtain ⟨X0, T0⟩ := start_pos F r hj
  have eX : ∀ R, ht x j R 2 - ht x j R 3 = (j * ⟪yv x, yv x⟫ - ⟪x 3 - x 0, yv x⟫) + (-⟪yv x, zv x⟫) * R := fun R => by rw [diff_two]; ring
  have eT : ∀ R, ht x j R 1 - ht x j R 3 = (j * ⟪yv x, zv x⟫ - ⟪x 3 - x 0, zv x⟫) + (-⟪zv x, zv x⟫) * R := fun R => by rw [diff_one]; ring
  -- the first zero
  have zero : ∃ a, Rs d b j < a ∧ a ≤ t ∧ 0 ≤ ht x j a 2 - ht x j a 3 ∧ 0 ≤ ht x j a 1 - ht x j a 3 ∧
      (ht x j a 2 - ht x j a 3 = 0 ∨ ht x j a 1 - ht x j a 3 = 0) := by
    have first : ∀ {p q : ℝ}, q < 0 → 0 < p + q * Rs d b j → ∃ a, Rs d b j < a ∧ p + q * a = 0 ∧ ∀ R ≤ a, 0 ≤ p + q * R := by
      intro p q q0 h
      have e : p + q * (-p / q) = 0 := by have := q0.ne; field_simp; ring
      refine ⟨-p / q, ?_, e, fun R hR => ?_⟩
      · rw [lt_div_iff_of_neg q0]; linarith
      · have := mul_le_mul_of_nonpos_left hR q0.le
        linarith
    obtain ⟨a1, s1, z1, p1⟩ := first (neg_neg_of_pos A0) (eX _ ▸ X0)
    obtain ⟨a2, s2, z2, p2⟩ := first (neg_neg_of_pos C0) (eT _ ▸ T0)
    have le : min a1 a2 ≤ t := by
      by_contra h
      push Not at h
      have k1 := h.trans_le (min_le_left _ _)
      have k2 := h.trans_le (min_le_right _ _)
      have m1 := mul_lt_mul_of_neg_left k1 (neg_neg_of_pos A0)
      have m2 := mul_lt_mul_of_neg_left k2 (neg_neg_of_pos C0)
      exact hn ⟨sub_pos.1 (by rw [eX]; linarith), sub_pos.1 (by rw [eT]; linarith)⟩
    refine ⟨min a1 a2, lt_min s1 s2, le, by rw [eX]; exact p1 _ (min_le_left _ _), by rw [eT]; exact p2 _ (min_le_right _ _), ?_⟩
    rcases min_choice a1 a2 with h | h <;> rw [h]
    · exact Or.inl (by rw [eX]; exact z1)
    · exact Or.inr (by rw [eT]; exact z2)
  obtain ⟨a, sa, at', Xa, Ta, za⟩ := zero
  -- at `a` the heights of `0` and `5` are below `3`
  have NE : 0 < ht x j a 3 ∧ ht x j a 5 < ht x j a 3 := by
    have h5 := cap_height F.T.ci j a
    have eD1 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
    have keyE : D d b 1 2 3 * (ht x j a 3 - ht x j a 5)
        = ht x j a 3 + d 1 * (ht x j a 1 - ht x j a 3) - b 1 2 * (ht x j a 2 - ht x j a 3) := by
      rw [mul_sub, h5, eD1]; ring
    have sq := sq_pos (R := a) F j0
    have c12 := F.T.ci.b0
    by_cases T : ht x j a 1 - ht x j a 3 = 0
    · have ea : a = RT x j := by
        rw [eT] at T
        rw [RT, eq_div_iff C0.ne']; linarith
      have E : ht x j a 5 < ht x j a 3 := ea ▸ tie
      refine ⟨?_, E⟩
      rw [T, mul_zero, sub_zero] at sq
      rw [T, mul_zero, add_zero] at keyE
      have := mul_pos F.T.ci.D0 (sub_pos.2 E)
      have := mul_nonneg c12.le Xa
      linarith
    · have Tp : 0 < ht x j a 1 - ht x j a 3 := lt_of_le_of_ne Ta (Ne.symm T)
      have X : ht x j a 2 - ht x j a 3 = 0 := za.resolve_right T
      rw [X, mul_zero, add_zero] at sq
      rw [X, mul_zero, sub_zero] at keyE
      have a0 : 0 ≤ a := (le_max_left _ _).trans sa.le
      have N0 : 0 < ht x j a 3 := by
        have := mul_nonneg a0 Tp.le
        linarith
      have := mul_pos F.T.ci.d0 Tp
      exact ⟨N0, sub_pos.1 (pos_of_mul_pos_right (a := D d b 1 2 3) (by rw [keyE]; linarith) F.T.ci.D0.le)⟩
  -- a view just below `a`
  have cont : ∀ n : Fin 7, Continuous fun R => ht x j R n := fun n => by unfold ht sv; fun_prop
  have ev : ∀ {P : ℝ → ℝ}, Continuous P → 0 < P a → ∀ᶠ R in 𝓝[<] a, 0 < P R := fun c h =>
    (c.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have base : ∀ᶠ R in 𝓝[<] a, Rs d b j < R ∧ R < a :=
    Filter.Eventually.and ((eventually_gt_nhds sa).filter_mono nhdsWithin_le_nhds) self_mem_nhdsWithin
  obtain ⟨R, ⟨r1, r2⟩, rN, rE⟩ := (base.and ((ev (cont 3) NE.1).and (ev ((cont 3).sub (cont 5)) (sub_pos.2 NE.2)))).exists
  have X : ht x j R 3 < ht x j R 2 := by
    have := mul_lt_mul_of_neg_left r2 (neg_neg_of_pos A0)
    rw [eX] at Xa
    exact sub_pos.1 (by rw [eX]; linarith)
  have T : ht x j R 3 < ht x j R 1 := by
    have := mul_lt_mul_of_neg_left r2 (neg_neg_of_pos C0)
    rw [eT] at Ta
    exact sub_pos.1 (by rw [eT]; linarith)
  exact hN (continuation F S r hJ hj O r1 (r2.trans_le (at'.trans t1)) (r2.trans_le (at'.trans tb)) ⟨X, T, rN, sub_pos.1 rE⟩)

end Minimality.TricappedSweep
