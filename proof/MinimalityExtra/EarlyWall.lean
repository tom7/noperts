module

public import MinimalityExtra.HeightsInAFacePlane

/-!
# A bipyramid with an early wall

Proof of `BipyramidWithAViewBehindAVertexIsLocallyRupert` and `BipyramidWithAnEarlyWallIsLocallyRupert`.

- `no_room`, `no_room_vectors`: Five comparisons of heights contradict each other, for numbers and for vectors. `no_room_vectors` holds in every real inner product space.
- `Wall`, `Behind`: The hypotheses for one solid. `Behind.map`: They do not change under a linear bijection.
- `Wall.slope`, `Wall.v4_lt`, `Behind.hb`, `Behind.hR`, `Behind.numbers`: What the signs of the faces say about the coordinates of `4` and `6` and the views `behind x h k`. No length and no angle occurs.
- `Behind.early`: The hypotheses of `HeightsInTheViewsInAFacePlane` are satisfied.
- `Behind.row_u`: The comparison of `4` and `6` in the view in which only the faces at `0` are hidden.
- `Behind.finish`: The theorem for one solid. `Wall.corner`: The simplest case.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.EarlyWall

open Minimality.TricappedViews (on off off')
open PlaneThroughTwoEdges (Bip outer_of)
open TwoWalls (view inner_view near rows outline_a neg_side neg_side')
open EdgeViewOfABipyramid (adjoint_inner)
open AnglesOfABipyramid (bip_of)
open FourWalls (Early Cell side exists_foot)
open HeightsInAFacePlane (heights acute visible nonneg_6 one_lt early_of view_eq)

/-! ### The inequality -/

/-- `D`, `J`, `L` are products of shadows, `W` and `T` are positive or zero products of heights. The hypotheses without `le` are possible: `D = 1`, `J = L = 3 / 4`, `T = 1 / 2`, `W = 1 / 8`, `a = 2`, `d = 1`, `β = 1`, `h = 1 / 4`. -/
theorem no_room {D J L T W a d β h : ℝ} (D0 : 0 ≤ D) (T0 : 0 ≤ T) (W0 : 0 < W) (a0 : 0 < a) (d0 : 0 ≤ d) (β0 : 0 ≤ β) (h0 : 0 ≤ h) (h1 : h ≤ 1) (LJ : L ≤ J) (hJ : D + T ≤ a * J)
    (row : W ≤ (1 - h) * (β + d) * L - ((1 - h) * d + β + d) * J + d * D) (le : (a - 1) * d ≤ β * h) : False := by
  have k1 := mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (add_nonneg β0 d0)) (sub_nonneg.2 LJ)
  have q0 : 0 ≤ d + β * h := add_nonneg d0 (mul_nonneg β0 h0)
  have k2 : W ≤ d * D - (d + β * h) * J := by linarith
  have k3 := mul_le_mul_of_nonneg_left k2 a0.le
  have k4 := mul_le_mul_of_nonneg_left hJ q0
  have k5 := mul_nonneg q0 T0
  have k6 := mul_nonneg (sub_nonneg.2 le) D0
  linarith [mul_pos a0 W0]

section Vectors
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Heights at three views. `P`, `B`, `C` are three vertices, `T` is the edge to an apex and `E` a neighbor on the other side. The view `s • T - E` is perpendicular to `T` (`foot`), and `P` is not lower than the edge there (`angle`). `T` and `P` are at least as high as `C` in the view `C + ρ • T`, and `P` is at least as high as `B` in the view `E - h • P - k • T`.
The hypotheses without `le` are possible: `P = (1, -1, 1)`, `E = (-1, -1, 1)`, `T = (0, 0, 2)`, `C = (1, 0, 1)`, `B = (3 / 2, 1 / 2, 7 / 2)`, `a = 2`, `b = 1`, `m = 1`, `i = 1 / 2`, `d = 1`, `f = 2`, `h = 1 / 8`, `k = 1 / 4`, `s = 1 / 2`, `R = 2`, `ρ = 0`. -/
theorem no_room_vectors {P E T B C : F} {a b m i d f h k s R ρ : ℝ} (hP : P = a • C + b • E - m • T) (hB : B = i • P - d • E + f • T) (ind : ∀ z : ℝ, C - z • T ≠ 0)
    (a1 : 1 < a) (b0 : 0 < b) (d0 : 0 < d) (i1 : i < 1) (L0 : 0 < b * f - d * m) (KL : b * (1 - i) - d * (a - 1) ≤ b * f - d * m) (h0 : 0 < h) (hb : h * b ≤ 1) (R1 : 1 < R) (hs : k + h * R ≤ s) (ρ1 : -1 ≤ ρ)
    (foot : ⟪s • T - E, T⟫ = 0) (angle : 0 ≤ ⟪s • T - E, P⟫) (x0 : 0 ≤ ⟪P, T⟫) (xz : ⟪P, T⟫ ≤ ⟪C, T⟫) (rT : 0 ≤ ⟪C + ρ • T, T - C⟫) (rP : 0 ≤ ⟪C + ρ • T, P - C⟫) (rB : 0 ≤ ⟪E - h • P - k • T, P - B⟫)
    (le : (a - 1) * d ≤ (1 - i) * h * b ^ 2) : False := by
  have G0 : 0 < ⟪T, T⟫ := by
    refine real_inner_self_pos.2 fun e => ?_
    rw [e, smul_zero, add_zero, zero_sub, inner_neg_right] at rT
    have := real_inner_self_pos.2 (ind 0)
    rw [zero_smul, sub_zero] at this
    linarith
  obtain ⟨X, hX⟩ : ∃ X, ⟪P, T⟫ = X * ⟪T, T⟫ := ⟨⟪P, T⟫ / ⟪T, T⟫, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, ⟪C, T⟫ = Z * ⟪T, T⟫ := ⟨⟪C, T⟫ / ⟪T, T⟫, (div_mul_cancel₀ _ G0.ne').symm⟩
  have D0 := real_inner_self_pos.2 (ind Z)
  have hE : b • E = P - a • C + m • T := by rw [hP]; module
  have hu : b • (E - h • P - k • T) = (P - a • C + m • T) - (h * b) • P - (k * b) • T := by rw [← hE]; module
  have hv : b • (P - B) = (b * (1 - i)) • P + d • (P - a • C + m • T) - (b * f) • T := by rw [← hE, hB]; module
  have rB' : 0 ≤ ⟪b • (E - h • P - k • T), b • (P - B)⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]; exact mul_nonneg b0.le (mul_nonneg b0.le rB)
  have foot' : b * ⟪s • T - E, T⟫ = 0 := by rw [foot, mul_zero]
  have angle' := mul_nonneg b0.le angle
  have eE : ∀ y, b * ⟪E, y⟫ = ⟪P, y⟫ - a * ⟪C, y⟫ + m * ⟪T, y⟫ := fun y => by
    rw [← real_inner_smul_left, hE]; simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  have ET := eE T
  have EP := eE P
  have TP := real_inner_comm P T
  have TC := real_inner_comm C T
  have PC := real_inner_comm P C
  rw [hu, hv] at rB'
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, TP, TC, hX, hZ] at D0 foot' angle' ET EP x0 xz rT rP rB'
  simp only [PC] at EP angle' rB' rP
  set G := ⟪T, T⟫
  set cc := ⟪C, C⟫
  set cp := ⟪P, C⟫
  set pp := ⟪P, P⟫
  have X0 : 0 ≤ X := nonneg_of_mul_nonneg_left x0 G0
  have XZ : X ≤ Z := le_of_mul_le_mul_right xz G0
  have hS : b * s = X - a * Z + m := mul_right_cancel₀ G0.ne' (by linear_combination foot' + ET)
  -- `C` is between the ends of the edge
  have N0 : 0 < (Z + ρ) * (1 - Z) := pos_of_mul_pos_left (b := G) (by linarith) G0.le
  have Z1 : Z < 1 := by
    by_contra! h'
    linarith [mul_nonneg (show 0 ≤ Z + ρ by linarith) (sub_nonneg.2 h')]
  have Zρ : 0 < Z + ρ := pos_of_mul_pos_left N0 (sub_pos.2 Z1).le
  have X1 := XZ.trans_lt Z1
  -- the two heights
  have η0 : 0 < s - h * X - k := by linarith [mul_pos h0 (show 0 < R - X by linarith)]
  have Y0 : 0 < (b * f - d * m) + d * (a * Z - X) - b * (1 - i) * X := by
    have k1 := mul_nonneg (mul_pos d0 (one_pos.trans a1)).le (sub_nonneg.2 XZ)
    have k2 := mul_nonneg (sub_nonneg.2 KL) X0
    have k3 := mul_pos L0 (sub_pos.2 X1)
    linarith
  refine no_room (D := a ^ 2 * (cc - Z ^ 2 * G)) (J := a * (cp - X * Z * G)) (L := pp - X ^ 2 * G) (T := a ^ 2 * ((Z + ρ) * (Z - X) * G)) (W := b * (s - h * X - k) * ((b * f - d * m) + d * (a * Z - X) - b * (1 - i) * X) * G)
    (a := a) (d := d) (β := b * (1 - i)) (h := h * b) (mul_nonneg (sq_nonneg a) (by linarith)) (mul_nonneg (sq_nonneg a) (mul_nonneg (mul_nonneg Zρ.le (sub_nonneg.2 XZ)) G0.le)) (mul_pos (mul_pos (mul_pos b0 η0) Y0) G0)
    (one_pos.trans a1) d0.le (mul_pos b0 (sub_pos.2 i1)).le (mul_pos h0 b0).le hb ?_ ?_ ?_ (by linarith)
  · linear_combination angle' - EP + X * G * hS
  · linear_combination a ^ 2 * rP
  · have hS' : b * (s - h * X - k) = X - a * Z + m - h * b * X - k * b := by linear_combination hS
    rw [hS']
    linear_combination rB'

end Vectors

/-! ### The hypotheses -/

variable {x : Fin 7 → ℝ³} {s : ℝ} {U V : Fin 5 → ℝ³} {r a b m i d f h k ρ : ℝ}

/-- The view `(x 2 - x 1) - h • (x 6 - x 1) - k • (x 5 - x 1)`. -/
noncomputable def behind (x : Fin 7 → ℝ³) (h k : ℝ) : ℝ³ := (x 2 - x 1) - h • (x 6 - x 1) - k • (x 5 - x 1)

theorem inner_behind (n : ℝ³) (h k : ℝ) : ⟪n, behind x h k⟫ = ⟪n, x 2 - x 1⟫ - h * ⟪n, x 6 - x 1⟫ - k * ⟪n, x 5 - x 1⟫ := by
  simp only [behind, inner_sub_right, real_inner_smul_right]

/-- The hypotheses about the wall of `346` and the view near the side `01`, and the coordinates of `6` and `4`. -/
structure Wall (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (r a b m i d f ρ : ℝ) : Prop where
  a0 : IsOuterNormal x {0, 1, 5} (U 0)
  a1 : IsOuterNormal x {1, 2, 5} (U 1)
  a2 : IsOuterNormal x {2, 3, 5} (U 2)
  a3 : IsOuterNormal x {3, 4, 5} (U 3)
  a4 : IsOuterNormal x {0, 4, 5} (U 4)
  b0 : IsOuterNormal x {0, 1, 6} (V 0)
  b1 : IsOuterNormal x {1, 2, 6} (V 1)
  b2 : IsOuterNormal x {2, 3, 6} (V 2)
  b3 : IsOuterNormal x {3, 4, 6} (V 3)
  b4 : IsOuterNormal x {0, 4, 6} (V 4)
  h3 : 0 < det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) * det3 (x 3 - x 1) (x 5 - x 1) (x 6 - x 1)
  h4 : det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1) < 0
  v3r : ⟪V 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ = 0
  u3r : ⟪U 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ < 0
  v0r : 0 < ⟪V 0, r • (x 5 - x 1) - (x 2 - x 1)⟫
  v3n : ⟪V 3, x 1 - x 5⟫ < 0
  hm : x 6 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) - m • (x 5 - x 1)
  hB : x 4 - x 1 = i • (x 6 - x 1) - d • (x 2 - x 1) + f • (x 5 - x 1)
  ρ0 : 0 ≤ ρ
  cell : Cell x U V (side x ρ)

/-- The hypotheses of the theorem. -/
structure Behind (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (r a b m i d f h k ρ : ℝ) : Prop where
  C : Wall x U V r a b m i d f ρ
  h0 : 0 ≤ h
  k0 : 0 ≤ k
  u0 : ⟪U 0, behind x h k⟫ < 0
  u4 : ⟪U 4, behind x h k⟫ ≤ 0
  v4 : ⟪V 4, behind x h k⟫ ≤ 0
  v3 : 0 ≤ ⟪V 3, behind x h k⟫
  le : (a - 1) * d ≤ (1 - i) * h * b ^ 2

theorem Behind.map (W : Behind x U V r a b m i d f h k ρ) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Behind (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) r a b m i d f h k ρ := by
  have n : ∀ {t m}, IsOuterNormal x t m → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  have hb : behind (fun i => A (x i)) h k = A (behind x h k) := by simp only [behind, map_sub, map_smul]
  have hs : side (fun i => A (x i)) ρ = A (side x ρ) := by simp only [side, map_sub, map_add, map_smul]
  obtain ⟨z, hz⟩ : ∃ z : ℝ, ∀ p q r, det3 (A p) (A q) (A r) = z * det3 p q r := ⟨_, PairOfOutlines.det3_map (A : ℝ³ →ₗ[ℝ] ℝ³)⟩
  have z0 : z ≠ 0 := by
    rintro rfl
    have := hz (A.symm !₂[1, 0, 0]) (A.symm !₂[0, 1, 0]) (A.symm !₂[0, 0, 1])
    simp [det3] at this
  have zz := mul_self_pos.2 z0
  have e : ∀ p q r p' q' r', det3 (A p) (A q) (A r) * det3 (A p') (A q') (A r') = z * z * (det3 p q r * det3 p' q' r') := fun p q r p' q' r' => by rw [hz, hz]; ring
  have w : ∀ (n : ℝ³) (r : ℝ), ⟪LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) n, r • (A (x 5) - A (x 1)) - (A (x 2) - A (x 1))⟫ = ⟪n, r • (x 5 - x 1) - (x 2 - x 1)⟫ := fun n r => by
    simp only [← map_sub, ← map_smul, adjoint_inner]
  have C := W.C
  exact { C :=
          { a0 := n C.a0, a1 := n C.a1, a2 := n C.a2, a3 := n C.a3, a4 := n C.a4, b0 := n C.b0, b1 := n C.b1, b2 := n C.b2, b3 := n C.b3, b4 := n C.b4
            h3 := by simp only [← map_sub, e]; exact mul_pos zz C.h3
            h4 := by simp only [← map_sub, e]; exact mul_neg_of_pos_of_neg zz C.h4
            v3r := by rw [w]; exact C.v3r
            u3r := by rw [w]; exact C.u3r
            v0r := by rw [w]; exact C.v0r
            v3n := by rw [← map_sub, adjoint_inner]; exact C.v3n
            hm := by simp only [← map_sub, ← map_smul, ← map_add]; rw [C.hm]
            hB := by simp only [← map_sub, ← map_smul, ← map_add]; rw [C.hB]
            ρ0 := C.ρ0
            cell := by
              simp only [Cell, hs, adjoint_inner, ← map_sub, e]
              exact C.cell.imp (fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, mul_pos zz h4⟩) fun ⟨h1, h2, h4⟩ => ⟨h1, h2, mul_pos zz h4⟩ }
          h0 := W.h0, k0 := W.k0
          u0 := by rw [hb, adjoint_inner]; exact W.u0
          u4 := by rw [hb, adjoint_inner]; exact W.u4
          v4 := by rw [hb, adjoint_inner]; exact W.v4
          v3 := by rw [hb, adjoint_inner]; exact W.v3
          le := W.le }

/-! ### The numbers -/

theorem Wall.bip (C : Wall x U V r a b m i d f ρ) : ∃ s, Bip x s 5 6 U V := bip_of C.a0 C.a1 C.a2 C.a3 C.a4 C.b0 C.b1 C.b2 C.b3 C.b4

theorem Wall.ev (C : Wall x U V r a b m i d f ρ) (n : ℝ³) :
    ⟪n, x 6 - x 1⟫ = a * ⟪n, x 0 - x 1⟫ + b * ⟪n, x 2 - x 1⟫ - m * ⟪n, x 5 - x 1⟫ ∧ ⟪n, x 4 - x 1⟫ = i * ⟪n, x 6 - x 1⟫ - d * ⟪n, x 2 - x 1⟫ + f * ⟪n, x 5 - x 1⟫ := by
  constructor
  · conv_lhs => rw [C.hm]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  · conv_lhs => rw [C.hB]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]

theorem same_height {t : Finset (Fin 7)} {n : ℝ³} (hn : IsOuterNormal x t n) (j l : Fin 7) (hj : j ∈ t := by decide) (hl : l ∈ t := by decide) : ⟪n, x j - x 1⟫ = ⟪n, x l - x 1⟫ := by
  have := on hn j l hj hl
  simp only [inner_sub_right] at this ⊢; linarith

theorem lower {t : Finset (Fin 7)} {n : ℝ³} (hn : IsOuterNormal x t n) (j l : Fin 7) (hj : j ∉ t := by decide) (hl : l ∈ t := by decide) : ⟪n, x j - x 1⟫ < ⟪n, x l - x 1⟫ := by
  have := off hn j l hj hl
  simp only [inner_sub_right] at this ⊢; linarith

theorem Wall.a_pos (C : Wall x U V r a b m i d f ρ) : 0 < a := by
  have e := (C.ev (U 1)).1
  rw [on C.a1 2 1, on C.a1 5 1] at e
  exact pos_of_mul_neg_left (b := ⟪U 1, x 0 - x 1⟫) (by linarith [off C.a1 6 1]) (off C.a1 0 1).le

theorem Wall.b_pos (C : Wall x U V r a b m i d f ρ) : 0 < b := by
  have e := (C.ev (U 0)).1
  rw [on C.a0 0 1, on C.a0 5 1] at e
  exact pos_of_mul_neg_left (b := ⟪U 0, x 2 - x 1⟫) (by linarith [off C.a0 6 1]) (off C.a0 2 1).le

theorem Wall.d_pos (C : Wall x U V r a b m i d f ρ) : 0 < d := by
  have e : det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1) = -d * det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) := by
    rw [C.hB]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h := C.h4
  rw [e] at h
  exact pos_of_mul_pos_left (b := det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1)) (by linarith) (mul_self_nonneg _)

theorem Wall.f_pos (C : Wall x U V r a b m i d f ρ) : 0 < f := by
  have e := (C.ev (V 1)).2
  rw [on C.b1 6 1, on C.b1 2 1] at e
  exact pos_of_mul_neg_left (b := ⟪V 1, x 5 - x 1⟫) (by linarith [off C.b1 4 1]) (off C.b1 5 1).le

/-- `016` is visible at the wall of `346`, and `4` is behind its plane. -/
theorem Wall.slope (C : Wall x U V r a b m i d f ρ) : 0 < b * f - d * m ∧ r * b < m := by
  obtain ⟨e1, e2⟩ := C.ev (V 0)
  rw [on C.b0 6 1, on C.b0 0 1] at e1
  rw [on C.b0 6 1] at e2
  have k2 := off C.b0 5 1
  have w := C.v0r
  rw [inner_sub_right, real_inner_smul_right] at w
  constructor
  · refine pos_of_mul_neg_left (b := ⟪V 0, x 5 - x 1⟫) ?_ k2.le
    have : (b * f - d * m) * ⟪V 0, x 5 - x 1⟫ = b * ⟪V 0, x 4 - x 1⟫ := by linear_combination -b * e2 - d * e1
    rw [this]; exact mul_neg_of_pos_of_neg C.b_pos (off C.b0 4 1)
  · refine sub_pos.1 (pos_of_mul_neg_left (b := ⟪V 0, x 5 - x 1⟫) ?_ k2.le)
    linarith [mul_pos C.b_pos w]

theorem Wall.one_lt_a (C : Wall x U V r a b m i d f ρ) : 1 < a := by
  obtain ⟨s, H⟩ := C.bip
  exact one_lt (b := 1 - r) H C.a_pos C.b_pos (m := m) (by rw [C.hm]; module) C.v3n (by rw [← view_eq]; exact C.v3r) (by rw [← view_eq]; exact C.v0r)

/-- The products of the edge `15` and the normals of `346`. -/
theorem Wall.g (C : Wall x U V r a b m i d f ρ) : 0 < ⟪V 3, x 5 - x 1⟫ ∧ ⟪V 3, x 5 - x 1⟫ < ⟪V 3, x 6 - x 1⟫ ∧ r * ⟪V 3, x 5 - x 1⟫ = ⟪V 3, x 2 - x 1⟫ := by
  have h := C.v3n
  have w := C.v3r
  rw [← neg_sub, inner_neg_right] at h
  rw [inner_sub_right, real_inner_smul_right] at w
  exact ⟨by linarith, lower C.b3 5 6, by linarith⟩

/-- Two linear forms with the same value `n`, `n'` at `P` and at `B = i P - d E + f T`. The form without `C` is larger at `E - h P - k T`. Example: `n = n' = 1`, `(e, g) = (1 / 3, 2 / 3)`, `(e', g') = (0, 1 / 2)`, `c = 2 / 3`, `a = 1`, `b = 2`, `m = 1`, `i = 1 / 2`, `d = f = 1`, `k = 0`. -/
theorem compare {n e g c n' e' g' : ℝ} (n0' : 0 < n') (d0 : 0 < d) (a0 : 0 < a) (kf : k * d < f) (L0 : 0 < b * f - d * m) (h1 : n = i * n - d * e + f * g) (h1' : n' = i * n' - d * e' + f * g')
    (h2 : n = a * c + b * e - m * g) (cn : c < n) (h2' : n' = a * n' + b * e' - m * g') : n * (e' - h * n' - k * g') < n' * (e - h * n - k * g) := by
  have r1 : d * (n' * e - n * e') = f * (n' * g - n * g') := by linear_combination n' * h1 - n * h1'
  have r2 : (b * f - d * m) * (n' * g - n * g') = d * (a * (n' * (n - c))) := by linear_combination -d * n' * h2 + d * n * h2' - b * r1
  have Δ : 0 < n' * g - n * g' := pos_of_mul_pos_right (r2 ▸ mul_pos d0 (mul_pos a0 (mul_pos n0' (sub_pos.2 cn)))) L0.le
  have : 0 < d * (n' * e - n * e' - k * (n' * g - n * g')) := by linarith [mul_pos (sub_pos.2 kf) Δ]
  linarith [pos_of_mul_pos_right this d0.le]

/-- In the views `behind x h k`, `346` is more visible than `046`. -/
theorem Wall.v4_lt (C : Wall x U V r a b m i d f ρ) (kr : k ≤ r) (h : ℝ) : ⟪V 3, x 6 - x 1⟫ * ⟪V 4, behind x h k⟫ < ⟪V 4, x 6 - x 1⟫ * ⟪V 3, behind x h k⟫ := by
  obtain ⟨e1, e2⟩ := C.ev (V 3)
  obtain ⟨f1, f2⟩ := C.ev (V 4)
  rw [same_height C.b3 4 6] at e2
  rw [same_height C.b4 4 6] at f2
  rw [same_height C.b4 0 6] at f1
  obtain ⟨L0, rm⟩ := C.slope
  have d0 := C.d_pos
  have b0 := C.b_pos
  have kf : k * d < f := by
    have k1 := mul_le_mul_of_nonneg_right kr (mul_pos b0 d0).le
    have k2 := mul_lt_mul_of_pos_right rm d0
    have : 0 < b * (f - k * d) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right this b0.le)
  rw [inner_behind, inner_behind]
  exact compare (off' C.b4 6 1) d0 C.a_pos kf L0 e2 f2 e1 (lower C.b3 0 6) f1

theorem Behind.pos (W : Behind x U V r a b m i d f h k ρ) : 0 < 1 - i ∧ 0 < h := by
  have p := (mul_pos (sub_pos.2 W.C.one_lt_a) W.C.d_pos).trans_le W.le
  have p' := pos_of_mul_pos_left p (sq_nonneg b)
  exact ⟨pos_of_mul_pos_left p' W.h0, W.h0.lt_of_ne fun e => by rw [← e, mul_zero] at p'; exact lt_irrefl _ p'⟩

theorem Behind.hb (W : Behind x U V r a b m i d f h k ρ) : h * b < 1 := by
  have e := (W.C.ev (U 0)).1
  have w := W.u0
  rw [on W.C.a0 0 1, on W.C.a0 5 1] at e
  rw [inner_behind, on W.C.a0 5 1, e] at w
  exact sub_pos.1 (pos_of_mul_neg_left (b := ⟪U 0, x 2 - x 1⟫) (by linarith) (off W.C.a0 2 1).le)

/-- The view is before the wall of `346`. -/
theorem Behind.hR (W : Behind x U V r a b m i d f h k ρ) : k + h * (⟪V 3, x 6 - x 1⟫ / ⟪V 3, x 5 - x 1⟫) ≤ r := by
  obtain ⟨g0, -, w'⟩ := W.C.g
  have w := W.v3
  rw [inner_behind] at w
  refine le_of_mul_le_mul_right ?_ g0
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ g0.ne']
  linarith

theorem Behind.hkr (W : Behind x U V r a b m i d f h k ρ) : h + k < r := by
  obtain ⟨g0, g1, -⟩ := W.C.g
  linarith [W.hR, mul_pos W.pos.2 (sub_pos.2 ((one_lt_div g0).2 g1))]

/-- `346`, `046` are hidden in the view along the edge `15`. -/
theorem Behind.numbers (W : Behind x U V r a b m i d f h k ρ) : b * (1 - i) - d * (a - 1) ≤ b * f - d * m ∧ ⟪V 4, x 1 - x 5⟫ < 0 := by
  obtain ⟨f1, f2⟩ := W.C.ev (V 4)
  rw [same_height W.C.b4 0 6] at f1
  rw [same_height W.C.b4 4 6] at f2
  have b0 := W.C.b_pos
  have n0 := off' W.C.b4 6 1
  have g1 := lower W.C.b4 5 6
  have L0 := W.C.slope.1
  have K0 : 0 < b * (1 - i) - d * (a - 1) := by
    have k1 := mul_pos (mul_pos (pow_pos b0 2) W.pos.1) (sub_pos.2 W.hb)
    have k2 := mul_le_mul_of_nonneg_left W.le b0.le
    exact pos_of_mul_pos_right (a := b) (by linarith) b0.le
  have e : (b * (1 - i) - d * (a - 1)) * ⟪V 4, x 6 - x 1⟫ = (b * f - d * m) * ⟪V 4, x 5 - x 1⟫ := by linear_combination b * f2 + d * f1
  refine ⟨le_of_mul_le_mul_right (a := ⟪V 4, x 6 - x 1⟫) ?_ n0, ?_⟩
  · rw [e]; exact mul_le_mul_of_nonneg_left g1.le L0.le
  · have : 0 < ⟪V 4, x 5 - x 1⟫ := pos_of_mul_pos_right (e ▸ mul_pos K0 n0) L0.le
    rw [← neg_sub, inner_neg_right]; exact neg_neg_of_pos this

/-- `045` is visible at the wall of `346`. -/
theorem Behind.u4r (W : Behind x U V r a b m i d f h k ρ) : 0 < ⟪U 4, r • (x 5 - x 1) - (x 2 - x 1)⟫ := by
  have w := W.u4
  rw [inner_behind] at w
  rw [inner_sub_right, real_inner_smul_right]
  have k1 := mul_lt_mul_of_pos_right W.hkr (off' W.C.a4 5 1)
  have k2 := mul_lt_mul_of_pos_left (lower W.C.a4 6 5) W.pos.2
  linarith

theorem Behind.early (W : Behind x U V r a b m i d f h k ρ) : ∃ c, Early x U V c (1 - r) := by
  have C := W.C
  refine early_of C.a0 C.a1 C.a2 C.a3 C.a4 C.b0 C.b1 C.b2 C.b3 C.b4 C.h3 C.h4 (by linarith [W.pos.2, W.k0, W.hkr]) ?_ ?_ ?_ ?_ C.v3n <;> rw [← view_eq]
  exacts [C.v3r, C.u3r, W.u4r, C.v0r]

/-! ### The view in which the faces at `0` are hidden -/

/-- `6` is at least as high as `4`. -/
theorem Behind.row_u (W : Behind x U V r a b m i d f h k ρ) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪behind x h k, x 6 - x 4⟫ := by
  have C := W.C
  obtain ⟨-, h0⟩ := W.pos
  have kr : k < r := by linarith [W.hkr]
  have w1 : 0 < ⟪U 1, behind x h k⟫ := by
    rw [inner_behind, on C.a1 2 1, on C.a1 5 1]; linarith [mul_pos h0 (neg_pos.2 (off C.a1 6 1))]
  have z1 : 0 ≤ ⟪V 1, behind x h k⟫ := by
    rw [inner_behind, on C.b1 2 1, on C.b1 6 1]; linarith [mul_nonneg W.k0 (neg_pos.2 (off C.b1 5 1)).le]
  have w3 : 0 < ⟪U 3, behind x h k⟫ := by
    have w := C.u3r
    rw [inner_sub_right, real_inner_smul_right] at w
    rw [inner_behind]
    have k1 := mul_lt_mul_of_pos_right W.hkr (off' C.a3 5 1)
    have k2 := mul_lt_mul_of_pos_left (lower C.a3 6 5) h0
    linarith
  have z0 : ⟪V 0, behind x h k⟫ < 0 := by
    have w := C.v0r
    rw [inner_sub_right, real_inner_smul_right] at w
    rw [inner_behind, on C.b0 6 1]
    linarith [mul_pos (sub_pos.2 kr) (neg_pos.2 (off C.b0 5 1))]
  have L := C.v4_lt kr.le h
  have n3 := off' C.b3 6 1
  have n4 := off' C.b4 6 1
  have P : ∀ {n y : ℝ³}, ⟪n, behind x h k⟫ < 0 ∨ ⟪n, behind x h k⟫ = 0 ∧ ⟪n, y⟫ < 0 → 0 < ⟪n, -behind x h k⟫ ∨ ⟪n, -behind x h k⟫ = 0 ∧ 0 < ⟪n, -y⟫ := fun {n y} h => by
    simpa only [inner_neg_right, neg_pos, neg_eq_zero] using h
  have N : ∀ {n y : ℝ³}, 0 < ⟪n, behind x h k⟫ ∨ 0 = ⟪n, behind x h k⟫ ∧ 0 < ⟪n, y⟫ → 0 < ⟪-n, -behind x h k⟫ ∨ ⟪-n, -behind x h k⟫ = 0 ∧ 0 < ⟪-n, -y⟫ := fun {n y} h => by
    simp only [inner_neg_neg]; exact h.imp id fun e => ⟨e.1.symm, e.2⟩
  -- a tilt that hides `045`, `046` and makes `126`, `346` visible, if they are seen from the side
  obtain ⟨y, y4, y4', y1, y3⟩ : ∃ y : ℝ³, ⟪U 4, y⟫ < 0 ∧ (⟪V 4, behind x h k⟫ < 0 ∨ ⟪V 4, behind x h k⟫ = 0 ∧ ⟪V 4, y⟫ < 0) ∧ 0 < ⟪V 1, y⟫ ∧ (0 < ⟪V 3, behind x h k⟫ ∨ 0 = ⟪V 3, behind x h k⟫ ∧ 0 < ⟪V 3, y⟫) := by
    rcases W.v4.lt_or_eq with e | e
    · exact ⟨x 6 - x 5, off C.a4 6 5, .inl e, off' C.b1 6 5, W.v3.lt_or_eq.imp id fun e' => ⟨e', off' C.b3 6 5⟩⟩
    · refine ⟨x 2 - x 0, off C.a4 2 0, .inr ⟨e, off C.b4 2 0⟩, off' C.b1 2 0, .inl ?_⟩
      rw [e, mul_zero] at L
      exact pos_of_mul_pos_right L n4.le
  have c : -behind x h k ∈ closure {w | HasOutline x w ![1, 5, 4, 6] ∧ 0 ≤ det3 (x 5 - x 1) (x 4 - x 1) w * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1)} := by
    have h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 := by
      obtain ⟨_, E⟩ := W.early
      exact E.h4
    refine near ![U 0, -U 1, -U 3, U 4, V 0, -V 1, -V 3, V 4] _ (-y) ?_ fun w hw =>
      outline_a H h4 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro j
    fin_cases j
    exacts [P (.inl W.u0), N (.inl w1), N (.inl w3), P (W.u4.lt_or_eq.imp id fun e => ⟨e, y4⟩), P (.inl z0), N (z1.lt_or_eq.imp id fun e => ⟨e, y1⟩), N y3, P y4']
  have R := rows (r := ![1, 5, 4, 6]) hL (by decide) c 2 (by decide) 3 (by decide) 4 6 rfl rfl
  rw [inner_neg_left, ← inner_neg_right, neg_sub] at R
  exact R

/-! ### The theorem -/

theorem Behind.finish (W : Behind x U V r a b m i d f h k ρ) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨s, H⟩ := W.C.bip
  obtain ⟨c, E⟩ := W.early
  obtain ⟨KL, v4n⟩ := W.numbers
  obtain ⟨i1, h0⟩ := W.pos
  obtain ⟨g0, g1, -⟩ := W.C.g
  -- the view perpendicular to the edge
  obtain ⟨t, ht⟩ := exists_foot H.hx
  obtain ⟨tb, F⟩ := E.foot H hL ht
  obtain ⟨-, h6⟩ := F (visible E H hL v4n ht)
  obtain ⟨-, zx⟩ := heights H hL W.C.v3n v4n (acute H ht (tb.trans_lt E.hb))
  have x0 := nonneg_6 E H hL ht h6
  have e5 : ∀ y : ℝ³, ⟪y, x 5 - x 1⟫ = -⟪y, x 1 - x 5⟫ := fun y => by rw [← inner_neg_right, neg_sub]
  have ev : (1 - t) • (x 5 - x 1) - (x 2 - x 1) = view x t := by rw [view_eq, sub_sub_cancel]
  have e6 : ⟪view x t, x 6 - x 1⟫ = ⟪view x t, x 6 - x 5⟫ := by
    have : x 6 - x 1 = (x 6 - x 5) - (x 1 - x 5) := by abel
    rw [this, inner_sub_right, ht, sub_zero]
  have xz : ⟪x 6 - x 1, x 5 - x 1⟫ ≤ ⟪x 0 - x 1, x 5 - x 1⟫ := by
    have : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_left] at zx; linarith
  -- the two quadrilaterals
  obtain ⟨r5, r6⟩ := E.row_side H v4n W.C.ρ0 W.C.cell hL
  have ru := W.row_u H hL
  rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel] at r5
  rw [show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel] at r6
  rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel] at ru
  refine no_room_vectors (P := x 6 - x 1) (E := x 2 - x 1) (T := x 5 - x 1) (B := x 4 - x 1) (C := x 0 - x 1) (s := 1 - t) W.C.hm W.C.hB (fun z e => ?_) W.C.one_lt_a W.C.b_pos W.C.d_pos (sub_pos.1 i1) W.C.slope.1 KL h0
    W.hb.le ((one_lt_div g0).2 g1) (W.hR.trans (by linarith)) (by linarith [W.C.ρ0]) (by rw [ev, e5, ht, neg_zero]) (by rw [ev, e6]; exact h6) x0 xz r5 r6 ru W.le
  have := off W.C.a1 0 1
  rw [sub_eq_zero.1 e, real_inner_smul_right, on W.C.a1 5 1, mul_zero] at this
  exact lt_irrefl _ this

theorem Behind.isLocallyRupert (W : Behind x U V r a b m i d f h k ρ) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (x i)) := (W.map A).finish

/-- The first vertex of the region: `346` and `126` are seen from the side. Then `046` is hidden, and `h` is positive. -/
theorem Wall.corner (C : Wall x U V r a b m i d f ρ) (v3 : ⟪V 3, behind x h 0⟫ = 0) (u0 : ⟪U 0, behind x h 0⟫ < 0) (u4 : ⟪U 4, behind x h 0⟫ ≤ 0) (le : (a - 1) * d ≤ (1 - i) * h * b ^ 2) : Behind x U V r a b m i d f h 0 ρ := by
  obtain ⟨g0, g1, w⟩ := C.g
  have v := v3
  rw [inner_behind] at v
  have p := (mul_pos (sub_pos.2 C.one_lt_a) C.d_pos).trans_le le
  have h0 : 0 ≤ h := by
    by_contra! h0
    have e := (C.ev (V 3)).2
    rw [same_height C.b3 4 6] at e
    have n0 := g0.trans g1
    have k1 := mul_pos (mul_pos C.d_pos n0) (neg_pos.2 h0)
    have k2 := mul_pos C.f_pos g0
    have e' : (1 - i) * ⟪V 3, x 6 - x 1⟫ = d * ⟪V 3, x 6 - x 1⟫ * -h + f * ⟪V 3, x 5 - x 1⟫ := by linear_combination e - d * v
    have i1 : 0 < 1 - i := pos_of_mul_pos_left (e' ▸ add_pos k1 k2) n0.le
    linarith [mul_nonneg (mul_nonneg i1.le (neg_pos.2 h0).le) (sq_nonneg b)]
  have r0 : 0 ≤ r := by
    refine nonneg_of_mul_nonneg_left (b := ⟪V 3, x 5 - x 1⟫) ?_ g0
    linarith [mul_nonneg h0 (g0.trans g1).le]
  refine ⟨C, h0, le_rfl, u0, u4, ?_, v3.ge, le⟩
  have L := C.v4_lt r0 h
  rw [v3, mul_zero] at L
  exact (neg_of_mul_neg_right L (g0.trans g1).le).le

theorem _root_.MinimalityExtra.bipyramidWithAViewBehindAVertexIsLocallyRupert : BipyramidWithAViewBehindAVertexIsLocallyRupert := by
  intro x U V r a b m i d f h k ρ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h3 h4 w v3r u3r v0r v3n hm hB v e ρ0 cell u h0 k0 u0 u4 v4 v3 le
  exact Behind.isLocallyRupert ⟨⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, h3, h4, v3r, u3r, v0r, v3n, hm, hB, ρ0, cell⟩, h0, k0, u0, u4, v4, v3, le⟩

theorem _root_.MinimalityExtra.bipyramidWithAnEarlyWallIsLocallyRupert : BipyramidWithAnEarlyWallIsLocallyRupert := by
  intro x U V r a b m i d f h ρ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h3 h4 w v3r u3r v0r v3n hm hB v e ρ0 cell u v3 u0 u4 le
  have hu : u = behind x h 0 := by rw [behind, zero_smul, sub_zero]
  rw [hu] at v3 u0 u4
  exact (Wall.corner ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, h3, h4, v3r, u3r, v0r, v3n, hm, hB, ρ0, cell⟩ v3 u0 u4 le).isLocallyRupert

/-! ### Examples -/

/-- The example of `BipyramidWithAnEarlyWallIsLocallyRupert`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1, -3, 1], !₂[0, 0, 0], !₂[0, 3, 0], !₂[2, 2, 1], !₂[1, -1, 3], !₂[0, 0, 3], !₂[3, 0, 0]]

noncomputable def exU : Fin 5 → ℝ³ := ![!₂[-3, -1, 0], !₂[-1, 0, 0], !₂[0, 1, 1], !₂[1, 1, 2], !₂[-1, -1, 1]]

noncomputable def exV : Fin 5 → ℝ³ := ![!₂[0, -1, -3], !₂[0, 0, -1], !₂[1, 1, -1], !₂[7, 1, 5], !₂[2, -1, 1]]

/-- The example of `BipyramidWithAViewBehindAVertexIsLocallyRupert`. -/
noncomputable def ex' : Fin 7 → ℝ³ :=
  ![!₂[1, -3, 5], !₂[0, 0, 0], !₂[0, 4, 0], !₂[2, 1, 2], !₂[1, -2, 5], !₂[0, 0, 4], !₂[4, 0, 0]]

noncomputable def exU' : Fin 5 → ℝ³ := ![!₂[-3, -1, 0], !₂[-1, 0, 0], !₂[1, 2, 2], !₂[3, 4, 5], !₂[-1, 0, 1]]

noncomputable def exV' : Fin 5 → ℝ³ := ![!₂[0, -5, -3], !₂[0, 0, -1], !₂[2, 2, 1], !₂[9, 4, 7], !₂[5, 0, 3]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, exU, exV, ex', exU', exV', PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))
local macro "sign" : tactic => `(tactic| (simp [ex, exU, exV, ex', exU', exV', side, behind, det3, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))
local macro "point" : tactic => `(tactic| (ext j; fin_cases j <;> simp [ex, ex'] <;> norm_num))

theorem ex_wall : Wall ex exU exV (1 / 5) 3 3 1 (1 / 3) (1 / 3) 1 0 where
  a0 := outer_of 0 (by face)
  a1 := outer_of 0 (by face)
  a2 := outer_of 3 (by face)
  a3 := outer_of 6 (by face)
  a4 := outer_of 3 (by face)
  b0 := outer_of 0 (by face)
  b1 := outer_of 0 (by face)
  b2 := outer_of 3 (by face)
  b3 := outer_of 21 (by face)
  b4 := outer_of 6 (by face)
  h3 := by sign
  h4 := by sign
  v3r := by sign
  u3r := by sign
  v0r := by sign
  v3n := by sign
  hm := by point
  hB := by point
  ρ0 := le_rfl
  cell := .inl ⟨by sign, by sign, by sign, by sign⟩

theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex i)) :=
  (ex_wall.corner (h := 1 / 7) (by sign) (by sign) (by sign) (by norm_num)).isLocallyRupert A

theorem ex'_behind : Behind ex' exU' exV' (4 / 7) 4 3 5 (1 / 4) (1 / 2) (5 / 4) (1 / 4) (1 / 4) 0 where
  C :=
  { a0 := outer_of 0 (by face)
    a1 := outer_of 0 (by face)
    a2 := outer_of 8 (by face)
    a3 := outer_of 20 (by face)
    a4 := outer_of 4 (by face)
    b0 := outer_of 0 (by face)
    b1 := outer_of 0 (by face)
    b2 := outer_of 8 (by face)
    b3 := outer_of 36 (by face)
    b4 := outer_of 20 (by face)
    h3 := by sign
    h4 := by sign
    v3r := by sign
    u3r := by sign
    v0r := by sign
    v3n := by sign
    hm := by point
    hB := by point
    ρ0 := le_rfl
    cell := .inr ⟨by sign, by sign, by sign⟩ }
  h0 := by norm_num
  k0 := by norm_num
  u0 := by sign
  u4 := by sign
  v4 := by sign
  v3 := by sign
  le := by norm_num

theorem ex'_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex' i)) := ex'_behind.isLocallyRupert A

/-- The second example does not satisfy the hypotheses of `BipyramidWithAnEarlyWallIsLocallyRupert` with these names of the vertices: In the view in which `346` and `126` are seen from the side, `045` is visible. -/
theorem ex'_visible : 0 < ⟪exU' 4, behind ex' (4 / 9) 0⟫ := by sign

end MinimalityExtra.EarlyWall
