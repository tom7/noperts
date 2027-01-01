module

public import MinimalityExtra.LinearMotion
public import MinimalityExtra.TricappedInequalities.Statements2

/-!
# The linear motion of a tetrahedron with three caps, with the slopes of the sides

Proof of `TricappedLinearMotionAndSlopesLocally`. The notation, the view and the motion are those of `MinimalityExtra.LinearMotion`.

* `velX`, `velY`: The velocity of a vertex on the screen. `Slopes`: The ten inequalities.
* `Slopes.tests`: They give the ten numbers of `Tests`.
* `isLocallyRupert_of_slopes`: The theorem. `isLocallyRupert_of_slopes'`: The same without the conditions for the view, if the caps are in the right order.
* `exT_isLocallyRupert'`: The example.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews

namespace Minimality.LinearMotion

open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³} {z : ℝ}

/-! ### The slopes of the sides -/

/-- The first coordinate of the velocity of the vertex `j` on the screen, for the basis `m`, `w`. -/
noncomputable def velX (x : Fin 7 → ℝ³) (c1 c3 p : ℝ) (j : Fin 7) : ℝ := p - c1 * ⟪x 3 - x 0, x j - x 0⟫ + c3 * ⟪x 1 - x 0, x j - x 0⟫

/-- The second coordinate of the velocity. The last factor is the height of the vertex. -/
noncomputable def velY (x : Fin 7 → ℝ³) (z c1 c2 c3 q : ℝ) (j : Fin 7) : ℝ :=
  q + (c1 - z * c3) * ⟪x 2 - x 0, x j - x 0⟫ + c2 * (z * ⟪x 3 - x 0, x j - x 0⟫ - ⟪x 1 - x 0, x j - x 0⟫)

/-- The ten inequalities with the slopes `-G`, `B`, `-z`, `D`, `-E` of the sides `06`, `61`, `12`, `25`, `50`. Here `X j`, `Y j` is the velocity of the vertex `j`. -/
structure Slopes (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (z : ℝ) (X Y : Fin 7 → ℝ) : Prop where
  h06 : -((b 2 1 * z + b 2 3) / d 2) * X 0 < Y 0
  h60 : -((b 2 1 * z + b 2 3) / d 2) * X 6 < Y 6
  h61 : Y 6 < (b 2 3 * (z - 1) - (d 2 - 1) * z) / d 2 * X 6
  h16 : Y 1 < (b 2 3 * (z - 1) - (d 2 - 1) * z) / d 2 * X 1
  h12 : Y 1 < -z * X 1
  h21 : Y 2 < -z * X 2
  h25 : (d 1 * z - b 1 3) / (1 + b 1 3 - d 1) * X 2 < Y 2
  h52 : (d 1 * z - b 1 3) / (1 + b 1 3 - d 1) * X 5 < Y 5
  h50 : -((d 1 * z - b 1 3) / b 1 2) * X 5 < Y 5
  h05 : -((d 1 * z - b 1 3) / b 1 2) * X 0 < Y 0

section Slope

variable {c1 c2 c3 p q k a D X Y r s t : ℝ} {j : Fin 7}

/-- A side whose inner side is above it. -/
theorem T_above (k0 : 0 < k) (D0 : 0 < D) (hX : X = -k) (hY : Y = -(k * a)) (hr : D * ⟪x 1 - x 0, x j - x 0⟫ = r) (hs : D * ⟪x 2 - x 0, x j - x 0⟫ = s) (ht : D * ⟪x 3 - x 0, x j - x 0⟫ = t)
    (h : a * velX x c1 c3 p j < velY x z c1 c2 c3 q j) : 0 < T z c1 c2 c3 p q X Y D r s t := by
  refine (mul_pos (mul_pos k0 D0) (sub_pos.2 h)).trans_eq ?_
  rw [T, velX, velY, hX, hY, ← hr, ← hs, ← ht]; ring

/-- A side whose inner side is below it. -/
theorem T_below (k0 : 0 < k) (D0 : 0 < D) (hX : X = k) (hY : Y = k * a) (hr : D * ⟪x 1 - x 0, x j - x 0⟫ = r) (hs : D * ⟪x 2 - x 0, x j - x 0⟫ = s) (ht : D * ⟪x 3 - x 0, x j - x 0⟫ = t)
    (h : velY x z c1 c2 c3 q j < a * velX x c1 c3 p j) : 0 < T z c1 c2 c3 p q X Y D r s t := by
  refine (mul_pos (mul_pos k0 D0) (sub_pos.2 h)).trans_eq ?_
  rw [T, velX, velY, hX, hY, ← hr, ← hs, ← ht]; ring

/-- The inequalities with the slopes give the ten numbers. -/
theorem Slopes.tests (F : Frame x d b e f g) (h13 : d 1 < 1 + b 1 3) (H : Slopes d b z (velX x c1 c3 p) (velY x z c1 c2 c3 q)) :
    Tests d b z c1 c2 c3 p q ⟪x 1 - x 0, x 1 - x 0⟫ ⟪x 1 - x 0, x 2 - x 0⟫ ⟪x 1 - x 0, x 3 - x 0⟫ ⟪x 2 - x 0, x 2 - x 0⟫ ⟪x 2 - x 0, x 3 - x 0⟫ ⟪x 3 - x 0, x 3 - x 0⟫ := by
  have D1 := F.T.ci.D0
  have D2 := F.T.cj.D0
  have i5 := F.T.ci.inner
  have i6 := F.T.cj.inner
  have d2 := F.T.cj.d0
  have b12 := F.T.ci.b0
  have σ := sub_pos.2 h13
  have c21 := real_inner_comm (x 1 - x 0) (x 2 - x 0)
  have c31 := real_inner_comm (x 1 - x 0) (x 3 - x 0)
  have c32 := real_inner_comm (x 2 - x 0) (x 3 - x 0)
  have r0 : ∀ y : ℝ³, 1 * ⟪y, x 0 - x 0⟫ = 0 := fun y => by rw [sub_self, inner_zero_right, mul_zero]
  have eG : b 2 1 * z + b 2 3 = -(d 2 * -((b 2 1 * z + b 2 3) / d 2)) := by field_simp
  have eB : D d b 2 1 3 * z - (b 2 1 * z + b 2 3) = d 2 * ((b 2 3 * (z - 1) - (d 2 - 1) * z) / d 2) := by rw [mul_div_cancel₀ _ d2.ne', D]; ring
  have eD : b 1 3 - d 1 * z = -((1 + b 1 3 - d 1) * ((d 1 * z - b 1 3) / (1 + b 1 3 - d 1))) := by rw [mul_div_cancel₀ _ σ.ne']; ring
  have eE : d 1 * z - b 1 3 = -(b 1 2 * -((d 1 * z - b 1 3) / b 1 2)) := by field_simp
  have eX : b 1 2 - D d b 1 2 3 = -(1 + b 1 3 - d 1) := by rw [D]; ring
  constructor
  · exact T_above d2 one_pos rfl eG (r0 _) (r0 _) (r0 _) H.h06
  · exact T_above d2 D2 rfl eG (by rw [i6]; ring) (by rw [i6, c21]; ring) (by rw [i6, c31, c32]; ring) H.h60
  · exact T_below d2 D2 rfl eB (by rw [i6]; ring) (by rw [i6, c21]; ring) (by rw [i6, c31, c32]; ring) H.h61
  · exact T_below d2 one_pos rfl eB (one_mul _) (by rw [one_mul, c21]) (by rw [one_mul, c31]) H.h16
  · exact T_below one_pos one_pos rfl (one_mul _).symm (one_mul _) (by rw [one_mul, c21]) (by rw [one_mul, c31]) H.h12
  · exact T_below one_pos one_pos rfl (one_mul _).symm (one_mul _) (one_mul _) (by rw [one_mul, c32]) H.h21
  · exact T_above σ one_pos eX eD (one_mul _) (one_mul _) (by rw [one_mul, c32]) H.h25
  · exact T_above σ D1 eX eD (by rw [i5]; ring) (by rw [i5, c21]; ring) (by rw [i5, c31, c32]; ring) H.h52
  · exact T_above b12 D1 rfl eE (by rw [i5]; ring) (by rw [i5, c21]; ring) (by rw [i5, c31, c32]; ring) H.h50
  · exact T_above b12 one_pos rfl eE (r0 _) (r0 _) (r0 _) H.h05

/-- **The motion, with slopes.** -/
theorem isLocallyRupert_of_slopes (hS : Solid x) (F : Frame x d b e f g) (B : Beyond d b z) (h13 : d 1 < 1 + b 1 3) (H : Slopes d b z (velX x c1 c3 p) (velY x z c1 c2 c3 q)) : IsLocallyRupert (univ.image x) :=
  isLocallyRupert_of_tests hS F B (H.tests F h13)

/-- **The motion, with slopes, if the caps are in the right order.** Then every `z > 1` is possible, and the slope `D` is positive. -/
theorem isLocallyRupert_of_slopes' (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : d 3 ≤ 1) (h3' : d 3 < 1 ∨ b 1 2 < d 1) (z1 : 1 < z)
    (H : Slopes d b z (velX x c1 c3 p) (velY x z c1 c2 c3 q)) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have k := not_lt.1 fun h => hN (LevelOfACorner.isLocallyRupert_of_unimodal' hS F h12 h23 h3 h3' h)
  have k1 := pos_of_mul_pos_left ((mul_pos F.T.ci.d0 F.T.ck.b1).trans_le k) F.T.ck.b0.le
  exact hN (isLocallyRupert_of_slopes hS F (beyond_of_not hS F hN h12 h23 h3 z1) (by linarith) H)

end Slope

/-! ### The theorem and the example -/

theorem _root_.MinimalityExtra.tricappedLinearMotionAndSlopesLocally : TricappedLinearMotionAndSlopesLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 z z1 h1 h2 h13 k1 k2 k3 p q g' X Y G B D E s06 s61 s12 s25 s50
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_slopes hS F ⟨z1, h1, h2⟩ h13 (c1 := k1) (c2 := k2) (c3 := k3) (p := p) (q := q) ⟨s06.1, s06.2, s61.1, s61.2, s12.1, s12.2, s25.1, s25.2, s50.1, s50.2⟩

/-- The example satisfies the inequalities with the slopes. -/
theorem exT_isLocallyRupert' : IsLocallyRupert (univ.image exT) := by
  refine tricappedLinearMotionAndSlopesLocally exT (7 / 5) (5 / 4) (4 / 3) (7 / 6) (4 / 3) (3 / 5) (4 / 5) (21 / 5) (8 / 5) exT_solid ?_ ?_ ?_ (5 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (-2) 1 (-2) 19 (-6) ?_ ?_ ?_ ?_ ?_
  on_goal 1 => ext l; fin_cases l <;> norm_num [exT]
  on_goal 1 => ext l; fin_cases l <;> norm_num [exT]
  on_goal 1 => ext l; fin_cases l <;> norm_num [exT]
  all_goals
    have l : exT 1 - exT 0 = !₂[14, 0, 1] := by ext l; fin_cases l <;> norm_num [exT]
    have m : exT 2 - exT 0 = !₂[15, 5, 0] := by ext l; fin_cases l <;> norm_num [exT]
    have w : exT 3 - exT 0 = !₂[1, 0, 6] := by ext l; fin_cases l <;> norm_num [exT]
    have L : exT 5 - exT 0 = !₂[29 / 131, 375 / 131, 396 / 131] := by ext l; fin_cases l <;> norm_num [exT]
    have M : exT 6 - exT 0 = !₂[1, -175 / 53, 148 / 53] := by ext l; fin_cases l <;> norm_num [exT]
    simp only [l, m, w, L, M, sub_self, inner_zero_right, inner3]
    norm_num

end Minimality.LinearMotion
