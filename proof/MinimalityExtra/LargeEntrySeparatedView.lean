module

public import MinimalityExtra.LargeEntryHeights
public import MinimalityExtra.LargeEntryOutlines
public import MinimalityExtra.OutlineSeparation
public import MinimalityExtra.BelowRightAngles

/-!
# One large entry: the separated view at the end of the line `K T ∥ Y Z`

* `product_rows`: the eight rows of a solid that is not locally Rupert, as inequalities between the products of the edges.
* `cap_lower`: `Z` is not higher than `X` at the view `w = p K - A I`. `first_strict`: `X` is lower than `K`.
* `locally_of_heights`: if `K` and `Y` are higher than `T`, `Z`, `X`, `J` at `w`, then the solid is locally Rupert.
* `locally_of_shape`: the theorem for positive orientation.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra

namespace LargeEntryView

open TipPiercing LargeCoordinates Below

variable {x : Fin 7 → ℝ³} {a b d f g h l m n A p α β r₁ r₂ : ℝ} {C : ℝ³}

local notation "𝓜" => M a b d f g h l m n
local notation "𝓿" => vec (x 0 - C) (x 1 - C) (x 2 - C)

/-- A turn in coordinates. -/
local macro "turn" t:term : tactic =>
  `(tactic| (simp only [tri, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith only [$t]))

theorem inner_vec (I J K : ℝ³) (r z : Fin 3 → ℝ) : ⟪vec I J K r, vec I J K z⟫ =
    r 0 * z 0 * ⟪I, I⟫ + (r 0 * z 1 + r 1 * z 0) * ⟪I, J⟫ + (r 0 * z 2 + r 2 * z 0) * ⟪I, K⟫ + r 1 * z 1 * ⟪J, J⟫ +
      (r 1 * z 2 + r 2 * z 1) * ⟪J, K⟫ + r 2 * z 2 * ⟪K, K⟫ := by
  simp only [vec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm I J, real_inner_comm I K,
    real_inner_comm J K]
  ring

theorem det_vec (I J K : ℝ³) (r s z : Fin 3 → ℝ) : det3 (vec I J K r) (vec I J K s) (vec I J K z) =
    (r 0 * (s 1 * z 2 - s 2 * z 1) - r 1 * (s 0 * z 2 - s 2 * z 0) + r 2 * (s 0 * z 1 - s 1 * z 0)) * det3 I J K := by
  simp only [vec, det_lin]

/-! ## The rows -/

/-- A number for the small tilts. -/
theorem exists_tilt (S : Shape a b d f g h l m n) (K0 : 0 < d * h + a * g - d * a) :
    ∃ η : ℝ, 0 < η ∧ Inner a b d f g h l m n ![η * g, -η, 1] ∧
      (η * (n + (1 - l - m)) < n ∧ η * (b * g) < b * (1 - h) ∧ η * (d * (1 - b) + a * d) < a * (1 - f) ∧ η * ((1 - l - n) + m) < m) ∧
      η * ((1 - m - n) + l) < l ∧ η * (a * (1 - f) + a * d) < d * (1 - b) ∧ η * (f * h + h * (1 - d)) < f * (1 - g) := by
  have a0 := one_pos.trans_le S.a1
  have E1 := soon (B := m * g - (1 - l - n)) (.inl S.m0)
  have E2 := soon (B := f * h * g - f * (1 - g)) (.inl (mul_pos S.h0 (sub_pos.2 S.d1)))
  have E3 := soon (B := (f * a + b * h - f * h) * g - (f * g + b * d - b * g)) (.inl K0)
  have E4 := soon (B := a * (1 - f) * g - d * (1 - b)) (.inl (mul_pos a0 S.d0))
  have E5 := soon (B := -(n + (1 - l - m))) (.inl S.n0)
  have E6 := soon (B := -(b * g)) (.inl (mul_pos S.b0 (sub_pos.2 S.h1)))
  have E7 := soon (B := -(d * (1 - b) + a * d)) (.inl (mul_pos a0 (sub_pos.2 S.f1)))
  have E8 := soon (B := -((1 - l - n) + m)) (.inl S.m0)
  have E9 := soon (B := -((1 - m - n) + l)) (.inl S.l0)
  have E10 := soon (B := -(a * (1 - f) + a * d)) (.inl (mul_pos S.d0 (sub_pos.2 S.b1)))
  have E11 := soon (B := -(f * h + h * (1 - d))) (.inl (mul_pos S.f0 (sub_pos.2 S.g1)))
  obtain ⟨η, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, η0⟩ :=
    (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and (E7.and (E8.and (E9.and (E10.and (E11.and self_mem_nhdsWithin))))))))))).exists
  replace η0 : 0 < η := η0
  refine ⟨η, η0, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · linarith only [e1]
  · linarith only [η0]
  · linarith only [e2]
  · exact one_pos
  · linarith only [e3]
  · have h1 := mul_pos η0 (mul_pos (mul_pos S.b0 S.g0) S.h0)
    have h2 := mul_nonneg S.g0.le (sub_nonneg.2 S.a1)
    linarith only [h1, h2]
  · linarith only [e4]
  · exact mul_pos η0 S.g0
  · linarith only [e5]
  · linarith only [e6]
  · linarith only [e7]
  · linarith only [e8]
  · linarith only [e9]
  · linarith only [e10]
  · linarith only [e11]

/-- The guards: the view `v = I - α J + β K` is parallel to the face `K X Y`, and it sees `K I Z X` or is a limit of such views. -/
theorem guard_cell (S : Shape a b d f g h l m n) (W : a * (1 - g) < h * (1 - b)) (F2 : g * (a * (1 - f)) + h * (d * (1 - b)) < a * d)
    (hr1 : r₁ * d = 1 - f) (hr2 : r₂ * a = 1 - b) (hβ : β = α * r₂ - r₁) (β0 : 0 ≤ β) (G1 : α * d ≤ 1)
    (V1 : α * (1 - l - n) ≤ m * (1 + β)) (V2 : b * (1 - h) ≤ α * (b * g) + β * (g * (a - 1))) : Cell a b d f g h l m n ![1, -α, β] := by
  have a0 := one_pos.trans_le S.a1
  have α0 : 0 ≤ α := by
    have h1 : 0 < r₁ := pos_of_mul_pos_left (by rw [hr1]; exact sub_pos.2 S.f1) S.d0.le
    have h2 : 0 < r₂ := pos_of_mul_pos_left (by rw [hr2]; exact sub_pos.2 S.b1) a0.le
    refine nonneg_of_mul_nonneg_left (b := r₂) ?_ h2
    linarith only [hβ, β0, h1]
  have c1 := inner_side hr1 hr2 hβ S.a1 S.b0 S.d0 S.f0 S.h0 S.sY W α0 G1
  have c2 := inner_cap hr1 hr2 hβ S.a1 S.d0 F2 G1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · linarith only [V1]
  · exact neg_nonpos.2 α0
  · linarith only [c1]
  · exact β0
  · linarith only [c2]
  · linarith only [V2]
  · refine le_of_eq ?_
    rw [hβ]; linear_combination a * hr1 - α * d * hr2
  · exact zero_le_one

/-- The rows from the views `I`, `J`, `K` and `I - α J + β K`. The last part is for the case of equal heights. -/
theorem product_rows (H : Coord x C 𝓜) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (T : Faces x) (S : Shape a b d f g h l m n)
    (W : a * (1 - g) < h * (1 - b)) (c : Cell a b d f g h l m n ![1, -α, β]) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    {II IJ IK JK KK : ℝ} (e1 : II = ⟪x 0 - C, x 0 - C⟫) (e2 : IJ = ⟪x 0 - C, x 1 - C⟫) (e3 : IK = ⟪x 0 - C, x 2 - C⟫)
    (e4 : JK = ⟪x 1 - C, x 2 - C⟫) (e5 : KK = ⟪x 2 - C, x 2 - C⟫) :
    ((0 ≤ II - IK ∧ 0 ≤ a * IJ + b * IK - IK) ∧ (0 ≤ d * IJ + f * JK - IJ ∧ 0 ≤ d * IJ + f * JK - JK) ∧
      (0 ≤ KK - IK ∧ 0 ≤ KK - (a * JK + b * KK) ∧ 0 ≤ g * IK + h * JK - (a * JK + b * KK)) ∧
      0 ≤ (IK - II) - α * (JK - IJ) + β * (KK - IK)) ∧
    (KK - (a * JK + b * KK) = 0 → a * IJ + b * IK - IK = 0 → a * ⟪x 1 - C, x 1 - C⟫ + b * JK - JK = 0) := by
  have K0 := cap_pos (one_pos.trans_le S.a1) S.h0 S.b0 S.d0 S.d1 S.g0 S.g1 W
  obtain ⟨η, η0, k, ⟨c1, c2, c3, c4⟩, c5, c6, c7⟩ := exists_tilt S K0
  have W' := sub_pos.2 W
  have sX : 0 < a + b - 1 := by linarith only [S.a1, S.b0]
  have sY := sub_pos.2 S.sY
  have W1 := mul_pos (sub_pos.2 S.b1) W'
  -- the view `I`
  have rI := fun (t : ℝ) (t0 : 0 ≤ t) (tη : t ≤ η) => rowI (z := ![1, 0, -1]) H hD T S t0 tη η0 c1 c2 c3 c4
    (by turn sX) (by turn sX) (by turn sX) (by turn sX) hN
  have rI' := fun (t : ℝ) (t0 : 0 ≤ t) (tη : t ≤ η) => rowI (z := ![0, a, b - 1]) H hD T S t0 tη η0 c1 c2 c3 c4
    (by turn sX) (by turn sX) (by turn sX) (by turn sX) hN
  have R1 := rI 0 le_rfl η0.le
  have R2 := rI' 0 le_rfl η0.le
  have R2' := rI' η η0.le le_rfl
  -- the view `J`
  have R3 := rowJ (z := ![d - 1, 0, f]) H hD T S η0 c1 c5 c6 c7 (by turn sY) (by turn sY) (by turn sY) (by turn sY) hN
  have R4 := rowJ (z := ![d, 0, f - 1]) H hD T S η0 c1 c5 c6 c7 (by turn sY) (by turn sY) (by turn sY) (by turn sY) hN
  -- the view `K`
  have cK : Cell a b d f g h l m n ![0, 0, 1] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · linarith only [S.m0]
    · exact le_rfl
    · linarith only [mul_pos S.h0 (sub_pos.2 S.d1)]
    · exact zero_le_one
    · linarith only [K0]
    · linarith only [mul_nonneg S.g0.le (sub_nonneg.2 S.a1)]
    · linarith only [mul_pos (one_pos.trans_le S.a1) S.d0]
    · exact le_rfl
  have rK := fun r (c : Cell a b d f g h l m n r) => rowK (z := ![-1, 0, 1]) H hD T S c k (by turn W') (by turn W') (by turn W') (by turn W') hN
  have rK' := fun r (c : Cell a b d f g h l m n r) => rowK (z := ![0, -a, 1 - b]) H hD T S c k (by turn W') (by turn W') (by turn W') (by turn W') hN
  have R5 := rK _ cK
  have R6 := rK' _ cK
  have R6' := rK' _ k.cell
  have R7 := rowK (z := ![g, h - a, -b]) H hD T S cK k (by turn W') (by turn W') (by turn W') (by turn W') hN
  have R8 := rK _ c
  simp only [inner_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← e1, ← e2, ← e3, ← e4, ← e5] at R1 R2 R2' R3 R4 R5 R6 R6' R7 R8
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, fun z1 z2 => ?_⟩
  · linarith only [R1]
  · linarith only [R2]
  · linarith only [R3]
  · linarith only [R4]
  · linarith only [R5]
  · linarith only [R6]
  · linarith only [R7]
  · linarith only [R8]
  · refine le_antisymm ?_ ?_ <;> refine le_of_mul_le_mul_left (a := η) ?_ η0
    · linear_combination R2' + z2 + η * z1
    · linear_combination R6' + z1 - η * g * z2

/-- `X` is lower than `K` at the view `p K - A I`, and not only not higher. -/
theorem first_strict (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (b1 : b < 1) (A0 : 0 < A) (p0 : 0 < p)
    (R2 : 0 ≤ a * ⟪x 0 - C, x 1 - C⟫ + b * ⟪x 0 - C, x 2 - C⟫ - ⟪x 0 - C, x 2 - C⟫)
    (R6 : 0 ≤ ⟪x 2 - C, x 2 - C⟫ - (a * ⟪x 1 - C, x 2 - C⟫ + b * ⟪x 2 - C, x 2 - C⟫))
    (E : ⟪x 2 - C, x 2 - C⟫ - (a * ⟪x 1 - C, x 2 - C⟫ + b * ⟪x 2 - C, x 2 - C⟫) = 0 →
      a * ⟪x 0 - C, x 1 - C⟫ + b * ⟪x 0 - C, x 2 - C⟫ - ⟪x 0 - C, x 2 - C⟫ = 0 →
      a * ⟪x 1 - C, x 1 - C⟫ + b * ⟪x 1 - C, x 2 - C⟫ - ⟪x 1 - C, x 2 - C⟫ = 0) :
    p * (a * ⟪x 1 - C, x 2 - C⟫ + b * ⟪x 2 - C, x 2 - C⟫) - A * (a * ⟪x 0 - C, x 1 - C⟫ + b * ⟪x 0 - C, x 2 - C⟫) <
      p * ⟪x 2 - C, x 2 - C⟫ - A * ⟪x 0 - C, x 2 - C⟫ := by
  have h1 := mul_nonneg p0.le R6
  have h2 := mul_nonneg A0.le R2
  by_contra hn
  rw [not_lt] at hn
  have z1 := (mul_eq_zero.1 (le_antisymm (by linarith only [h2, hn]) h1)).resolve_left p0.ne'
  have z2 := (mul_eq_zero.1 (le_antisymm (by linarith only [h1, hn]) h2)).resolve_left A0.ne'
  have z3 := E z1 z2
  have z : ⟪vec (x 0 - C) (x 1 - C) (x 2 - C) ![0, a, b - 1], vec (x 0 - C) (x 1 - C) (x 2 - C) ![0, a, b - 1]⟫ = 0 := by
    rw [inner_vec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination a * z3 - (b - 1) * z1
  have y := det_vec (x 0 - C) (x 1 - C) (x 2 - C) ![1, 0, 0] ![0, 1, 0] ![0, a, b - 1]
  rw [inner_self_eq_zero.1 z] at y
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at y
  have y' : (b - 1) * det3 (x 0 - C) (x 1 - C) (x 2 - C) = 0 := by
    rw [show det3 (vec (x 0 - C) (x 1 - C) (x 2 - C) ![1, 0, 0]) (vec (x 0 - C) (x 1 - C) (x 2 - C) ![0, 1, 0]) 0 = 0 by simp [det3]] at y
    linear_combination -y
  exact (mul_neg_of_neg_of_pos (sub_neg.2 b1) hD).ne y'

/-- The row of the view itself: `Z` is not higher than `X`. -/
theorem cap_lower (H : Coord x C 𝓜) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (T : Faces x) (S : Shape a b d f g h l m n)
    (A0 : 0 < A) (E1 : A < p) (E2 : l * p < (1 - m - n) * A) (E3 : p * (1 - d) < A * f)
    (E4 : (f * a + b * h - f * h) * A < (d * h + a * g - d * a) * p) (D : l * (a + b - h) < g * (1 - m - n))
    (F2 : g * (a * (1 - f)) + h * (d * (1 - b)) < a * d) (T1 : l * (b * (1 - h)) + m * (b * g) + n * (g * (1 - a)) < b * g)
    (T2 : l * (a * (1 - f)) + m * (d * (1 - b)) + n * (a * d) < a * d) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    0 ≤ ⟪𝓿 ![-A, 0, p], 𝓿 ![-g, a - h, b]⟫ := by
  have a0 := one_pos.trans_le S.a1
  refine row (k := 3) (l := ![6, 2, 4, 5, 3, 1]) (by decide) (hexagon H hD T S A0 E1 E2 E3 E4) (fun i => ?_) hN
  have t1 : 0 ≤ tri 𝓜 6 2 4 ![-g, a - h, b] := by
    refine nonneg_of_mul_nonneg_right (a := a) ?_ a0
    have e1 := mul_nonneg (sub_pos.2 (S.h1.trans_le S.a1)).le (sub_pos.2 T2).le
    have e2 := mul_nonneg S.m0.le (sub_pos.2 F2).le
    simp only [tri, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination e1 + e2
  have t2 : 0 ≤ tri 𝓜 2 4 5 ![-g, a - h, b] := by turn F2
  have t3 : 0 ≤ tri 𝓜 4 5 3 ![-g, a - h, b] := by turn F2
  have t4 : 0 ≤ tri 𝓜 5 3 1 ![-g, a - h, b] := by turn F2
  have t5 : 0 ≤ tri 𝓜 3 1 6 ![-g, a - h, b] := by turn T1
  have t6 : 0 ≤ tri 𝓜 1 6 2 ![-g, a - h, b] := by turn D
  fin_cases i
  exacts [turn_ge H hD t1, turn_ge H hD t2, turn_ge H hD t3, turn_ge H hD t4, turn_ge H hD t5, turn_ge H hD t6]

/-! ## The end -/

theorem above_near {u v y : ℝ³} {τ : ℝ} (h : τ < ⟪u, y⟫) : ∀ᶠ s : ℝ in 𝓝[>] 0, τ < ⟪u + s • v, y⟫ := by
  have c : Continuous fun s : ℝ => ⟪u + s • v, y⟫ := by fun_prop
  exact nhdsWithin_le_nhds ((c.tendsto 0).eventually (lt_mem_nhds (by simpa using h)))

theorem below_near {u v y : ℝ³} {τ : ℝ} (h : ⟪u, y⟫ < τ) : ∀ᶠ s : ℝ in 𝓝[>] 0, ⟪u + s • v, y⟫ < τ := by
  have c : Continuous fun s : ℝ => ⟪u + s • v, y⟫ := by fun_prop
  exact nhdsWithin_le_nhds ((c.tendsto 0).eventually (gt_mem_nhds (by simpa using h)))

/-- If `K` and `Y` are higher than the other four corners at the end of the line, then the solid is locally Rupert. Next to the end the sides `T K` and
`Y Z` are parallel on the screen. -/
theorem locally_of_heights (H : Coord x C 𝓜) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (T : Faces x) (S : Shape a b d f g h l m n)
    (hA : A = m * (d - g) + h * l) (hp : p = h * (1 - n) - f * m)
    (A0 : 0 < A) (E1 : A < p) (E2 : l * p < (1 - m - n) * A) (E3 : p * (1 - d) < A * f)
    (E4 : (f * a + b * h - f * h) * A < (d * h + a * g - d * a) * p) {τ : ℝ} (hK : τ < ⟪𝓿 ![-A, 0, p], x 2⟫) (hY : τ < ⟪𝓿 ![-A, 0, p], x 4⟫)
    (hT : ⟪𝓿 ![-A, 0, p], x 6⟫ < τ) (hZ : ⟪𝓿 ![-A, 0, p], x 5⟫ < τ) (hX : ⟪𝓿 ![-A, 0, p], x 3⟫ < τ) (hJ : ⟪𝓿 ![-A, 0, p], x 1⟫ < τ) :
    IsLocallyRupert (Finset.univ.image x) := by
  have p0 := A0.trans E1
  have sides := hexagon H hD T S A0 E1 E2 E3 E4
  obtain ⟨s, o, k, y, t, z, c, j⟩ := ((eventually_all.2 fun i => side_near (sides i)).and ((above_near hK).and ((above_near hY).and
    ((below_near hT).and ((below_near hZ).and ((below_near hX).and (below_near hJ))))))).exists
  have O := outline_of_sides (k := 3) (l := ![6, 2, 4, 5, 3, 1]) o
  have e : ∀ i j : Fin 7, x j - x i = 𝓿 fun t => 𝓜 j t - 𝓜 i t := H.sub
  have dt : ∀ i j : Fin 7, det3 (𝓿 ![-A, 0, p] + s • 𝓿 ![l, m, n - 1]) (x 2 - x 6) (x i - x j) =
      (p * m * (𝓜 i 0 - 𝓜 j 0) + (A * (1 - n) - p * l) * (𝓜 i 1 - 𝓜 j 1) + A * m * (𝓜 i 2 - 𝓜 j 2)) * det3 (x 0 - C) (x 1 - C) (x 2 - C) := by
    intro i j
    have e1 : x 2 - x 6 = -𝓿 ![l, m, n - 1] := by
      rw [e 6 2]; simp only [vec, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
    have e2 : det3 (𝓿 ![-A, 0, p] + s • 𝓿 ![l, m, n - 1]) (-𝓿 ![l, m, n - 1]) (x i - x j) = -det3 (𝓿 ![-A, 0, p]) (𝓿 ![l, m, n - 1]) (x i - x j) := by
      simp only [det3, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e1, e2, e j i, det_vec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have q : 0 < A * (1 - n) - p * l := by linarith only [E2, mul_pos S.m0 A0]
  have neg : ∀ {y : ℝ}, 0 < y → -1 * (y * det3 (x 0 - C) (x 1 - C) (x 2 - C)) < 0 := fun h => by
    linarith only [mul_pos h hD]
  refine parallelSidesAndArcsApartLocally 7 5 x ![6, 2, 4, 5, 3, 1] _ (by decide) O 2 (by decide) (by decide) (-1) τ
    ?_ (.inl ?_) (fun i h1 h2 => ?_) (fun i h1 => ?_) (.inl ⟨fun i h1 h2 => ?_, fun i h1 => ?_⟩)
  · change det3 _ (x 2 - x 6) (x 4 - x 5) = 0
    rw [dt]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hA, hp]; ring
  · change cross (x 2 - x 6) (x 4 - x 5) ≠ 0
    intro z
    have e1 := det3_inner (x 2 - x 6) (x 4 - x 5) (𝓿 ![1, 0, 0])
    rw [z, inner_zero_left, e 6 2, e 5 4, det_vec] at e1
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e1
    refine (mul_pos p0 hD).ne' ?_
    rw [hp]; linear_combination e1
  · obtain rfl : i = 1 := by revert h1 h2; revert i; decide
    change 0 < -1 * det3 _ (x 2 - x 6) (x 2 - x 4)
    rw [dt]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h3 : 0 < m * (d * p - A * (1 - f)) := by
      refine mul_pos S.m0 ?_
      linarith only [mul_pos (sub_pos.2 E1) S.d0, mul_pos A0 (sub_pos.2 S.sY)]
    linarith only [mul_pos h3 hD]
  · obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 := by revert h1; revert i; decide
    · change -1 * det3 _ (x 2 - x 6) (x 5 - x 3) < 0
      rw [dt]
      refine neg ?_
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine pos_of_mul_pos_right (a := h) ?_ S.h0.le
      have h3 := mul_pos S.m0 (sub_pos.2 E4)
      rw [hA, hp] at h3 ⊢
      linear_combination h3
    · change -1 * det3 _ (x 2 - x 6) (x 3 - x 1) < 0
      rw [dt]
      refine neg ?_
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith only [mul_nonneg (sub_nonneg.2 S.a1) q.le, mul_pos (mul_pos A0 S.m0) S.b0]
    · change -1 * det3 _ (x 2 - x 6) (x 1 - x 6) < 0
      rw [dt]
      refine neg ?_
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith only [E2]
  · obtain rfl | rfl : i = 1 ∨ i = 2 := by revert h1 h2; revert i; decide
    exacts [k, y]
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert h1; revert i; decide
    exacts [t, z, c, j]

/-- **The separated view at the end of the line**, for positive orientation. -/
theorem locally_of_shape (H : Coord x C 𝓜) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (T : Faces x) (S : Shape a b d f g h l m n)
    (W : a * (1 - g) < h * (1 - b)) (F2 : g * (a * (1 - f)) + h * (d * (1 - b)) < a * d)
    (T1 : l * (b * (1 - h)) + m * (b * g) + n * (g * (1 - a)) < b * g) (T2 : l * (a * (1 - f)) + m * (d * (1 - b)) + n * (a * d) < a * d)
    (hA : A = m * (d - g) + h * l) (hp : p = h * (1 - n) - f * m) (E1 : A < p) (E2 : l * (h - f) < (d - g) * (1 - m - n))
    (E3 : p * (1 - d) < A * f) (E4 : (f * a + b * h - f * h) * A < (d * h + a * g - d * a) * p)
    (hr1 : r₁ * d = 1 - f) (hr2 : r₂ * a = 1 - b) (hβ : β = α * r₂ - r₁) (β0 : 0 ≤ β) (G1 : α * d ≤ 1) (G2 : (d - l) * α ≤ m)
    (V1 : α * (1 - l - n) ≤ m * (1 + β)) (V2 : b * (1 - h) ≤ α * (b * g) + β * (g * (a - 1))) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have K0 := cap_pos (one_pos.trans_le S.a1) S.h0 S.b0 S.d0 S.d1 S.g0 S.g1 W
  have s1 : l < 1 - m - n := by linarith only [S.sum]
  obtain ⟨A0, V⟩ := view_pos hA hp S.l0 S.m0 s1 E1 E2
  have p0 := A0.trans E1
  have D := tip_turn (S.h1.trans_le S.a1) S.b0 S.f0 S.h0 S.l0 S.g0 (S.l0.trans s1) K0 p0 V E2 E4
  obtain ⟨⟨⟨R1, R2⟩, ⟨R3, R4⟩, ⟨R5, R6, R7⟩, R8⟩, E⟩ := product_rows H hD T S W (guard_cell S W F2 hr1 hr2 hβ β0 G1 V1 V2) hN rfl rfl rfl rfl rfl
  have R9 := cap_lower H hD T S A0 E1 V E3 E4 D F2 T1 T2 hN
  have KK0 : 0 < ⟪x 2 - C, x 2 - C⟫ := real_inner_self_pos.2 fun z => by rw [z] at hD; simp [det3] at hD
  have X := first_strict hD S.b1 A0 p0 R2 R6 E
  obtain ⟨kJ, kT⟩ := first_high A0 E1 S.a1 S.b0 S.l0 S.m0 S.sum KK0 R1 R5 X
  obtain ⟨yX, yJ, yT⟩ := second_high hr1 hr2 hβ A0 E1 S.a1 S.b0 S.b1 S.d0 S.d1 S.f0 S.f1 S.sY S.g0 S.h0 S.h1 S.m0 S.sum F2 T2 β0 G1 G2 KK0
    R1 R2 R3 R4 R5 R6 R7 R8
  have ht : ∀ i, ⟪𝓿 ![-A, 0, p], x i⟫ = ⟪𝓿 ![-A, 0, p], C⟫ + ⟪𝓿 ![-A, 0, p], 𝓿 (𝓜 i)⟫ := fun i => by
    rw [← H i, inner_sub_right]; ring
  simp only [inner_vec, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at R9 ht
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  have h4 := ht 4
  have h5 := ht 5
  have h6 := ht 6
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4 h5 h6
  obtain ⟨τ, t1, t2⟩ := exists_between (show max (max ⟪𝓿 ![-A, 0, p], x 6⟫ ⟪𝓿 ![-A, 0, p], x 5⟫) (max ⟪𝓿 ![-A, 0, p], x 3⟫ ⟪𝓿 ![-A, 0, p], x 1⟫) <
      min ⟪𝓿 ![-A, 0, p], x 2⟫ ⟪𝓿 ![-A, 0, p], x 4⟫ by
    simp only [max_lt_iff, lt_min_iff]
    rw [h1, h2, h3, h4, h5, h6]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith only [kT]
    · linarith only [X, R9]
    · linarith only [X]
    · linarith only [kJ]
    · linarith only [yT]
    · linarith only [yX, R9]
    · linarith only [yX]
    · linarith only [yJ])
  simp only [max_lt_iff, lt_min_iff] at t1 t2
  exact hN (locally_of_heights H hD T S hA hp A0 E1 V E3 E4 t2.1 t2.2 t1.1.1 t1.1.2 t1.2.1 t1.2.2)

end LargeEntryView

end MinimalityExtra
