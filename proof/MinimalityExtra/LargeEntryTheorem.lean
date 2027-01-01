module

public import MinimalityExtra.LargeEntrySeparatedView
public import MinimalityExtra.CappedOctahedron.Statements8
public import MinimalityExtra.EdgeViewLevelLine

/-!
# One large entry: the theorem

* `det_ne`, `faces_of_normals`: the ten faces with their orientation, from outer normals.
* `locally`: the theorem in the order `0`, `1`, `2`. `oneLargeEntrySeparatedViewLocally`: for all orders.
* An example with exact numbers.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace LargeEntryView

open TipPiercing LargeCoordinates
open EdgeViewLevelLine (relabel relabel_injective normal_relabel)

variable {x : Fin 7 → ℝ³} {a b d f g h l m n : ℝ} {C : ℝ³}

local notation "𝓜" => M a b d f g h l m n

/-- All ten faces have outer normals. -/
def Normals (x : Fin 7 → ℝ³) : Prop :=
  ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))),
    ∃ m, IsOuterNormal x s m

/-- A face whose plane contains `C` is perpendicular to its two edges from `C`. -/
theorem normal_zero {s : Finset (Fin 7)} {N : ℝ³} (hN : IsOuterNormal x s N) {i j k o : Fin 7} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (ho : o ∉ s)
    {u v : ℝ} (e : x k - C = u • (x i - C) + v • (x j - C)) (h : 1 < u + v) : ⟪N, x i - C⟫ = 0 ∧ ⟪N, x j - C⟫ = 0 ∧ ⟪N, x o - C⟫ < 0 := by
  have h1 := (hN i hi j).1 hj
  have h2 := (hN i hi k).1 hk
  have h3 := (hN i hi o).2 ho
  have h4 := congrArg (⟪N, ·⟫) e
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right] at h4 ⊢
  have h5 : ⟪N, x i⟫ - ⟪N, C⟫ = 0 := by
    refine (mul_eq_zero.1 (?_ : (u + v - 1) * (⟪N, x i⟫ - ⟪N, C⟫) = 0)).resolve_left (sub_pos.2 h).ne'
    rw [h1, h2] at h4; linear_combination -h4
  exact ⟨h5, by rw [h1]; exact h5, by linarith only [h3, h5]⟩

theorem gram_det (I J K u v w : ℝ³) : det3 I J K * det3 u v w =
    ⟪u, I⟫ * (⟪v, J⟫ * ⟪w, K⟫ - ⟪v, K⟫ * ⟪w, J⟫) - ⟪u, J⟫ * (⟪v, I⟫ * ⟪w, K⟫ - ⟪v, K⟫ * ⟪w, I⟫) + ⟪u, K⟫ * (⟪v, I⟫ * ⟪w, J⟫ - ⟪v, J⟫ * ⟪w, I⟫) := by
  simp [det3, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem det_ne (F : Normals x) (H : Coord x C 𝓜) (S : Shape a b d f g h l m n) : det3 (x 0 - C) (x 1 - C) (x 2 - C) ≠ 0 := by
  obtain ⟨u, hu⟩ := F {1, 2, 3} (by decide)
  obtain ⟨v, hv⟩ := F {0, 2, 4} (by decide)
  obtain ⟨w, hw⟩ := F {0, 1, 5} (by decide)
  have h3 : x 3 - C = a • (x 1 - C) + b • (x 2 - C) := by rw [H 3]; simp [vec, M]
  have h4 : x 4 - C = d • (x 0 - C) + f • (x 2 - C) := by rw [H 4]; simp [vec, M]
  have h5 : x 5 - C = g • (x 0 - C) + h • (x 1 - C) := by rw [H 5]; simp [vec, M]
  obtain ⟨u1, u2, u0⟩ := normal_zero (o := 0) hu (by decide) (by decide) (by decide) (by decide) h3 (by linarith only [S.a1, S.b0])
  obtain ⟨v0, v2, v1⟩ := normal_zero (o := 1) hv (by decide) (by decide) (by decide) (by decide) h4 S.sY
  obtain ⟨w0, w1, w2⟩ := normal_zero (o := 2) hw (by decide) (by decide) (by decide) (by decide) h5 S.sZ
  intro z
  have G := gram_det (x 0 - C) (x 1 - C) (x 2 - C) u v w
  rw [z, u1, u2, v0, v2, w0, w1] at G
  have := mul_neg_of_neg_of_pos u0 (mul_pos_of_neg_of_neg v1 w2)
  linarith only [G, this]

/-- The sign of a vertex against a face, in coordinates. -/
theorem sign_iff (H : Coord x C 𝓜) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (i j k o : Fin 7) :
    det3 (x j - x i) (x k - x i) (x o - x i) < 0 ↔ tri 𝓜 i j k (fun t => 𝓜 o t - 𝓜 i t) < 0 := by
  rw [H.sub i o, H.det]
  exact ⟨fun h => neg_of_mul_neg_left h hD.le, fun h => mul_neg_of_neg_of_pos h hD⟩

/-- Entries of explicit vectors. -/
local macro "cf" : tactic => `(tactic| simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])

theorem faces_of_normals (F : Normals x) (H : Coord x C 𝓜) (S : Shape a b d f g h l m n) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) : Faces x := by
  have a0 := one_pos.trans_le S.a1
  have sX : 0 < a + b - 1 := by linarith only [S.a1, S.b0]
  have sY := sub_pos.2 S.sY
  have sZ := sub_pos.2 S.sZ
  have sT := sub_pos.2 S.sum
  have get : ∀ (i j k o : Fin 7) (s : Finset (Fin 7)), s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))) →
      i ∈ s → j ∈ s → k ∈ s → (∀ o ∈ s, o = i ∨ o = j ∨ o = k) → o ∉ s → tri 𝓜 i j k (fun t => 𝓜 o t - 𝓜 i t) < 0 → Tri x i j k := by
    intro i j k o s hs hi hj hk all ho sign
    obtain ⟨N, hN⟩ := F s hs
    exact tri_of_normal hN hi hj hk all o ho ((sign_iff H hD i j k o).2 sign)
  refine ⟨get 1 0 6 2 {0, 1, 6} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_,
    get 2 1 6 0 {1, 2, 6} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_,
    get 0 2 6 1 {0, 2, 6} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_,
    get 1 2 3 0 {1, 2, 3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_,
    get 2 0 4 1 {0, 2, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_,
    get 0 1 5 2 {0, 1, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_,
    get 0 5 4 2 {0, 4, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_,
    get 1 3 5 0 {1, 3, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_,
    get 2 4 3 0 {2, 3, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_, ?_⟩
  · rw [tIJT]; cf; linarith only [sT]
  · rw [tJKT]; cf; linarith only [sT]
  · rw [tKIT]; cf; linarith only [sT]
  · rw [tJKX]; cf; linarith only [sX]
  · rw [tKIY]; cf; linarith only [sY]
  · rw [tIJZ]; cf; linarith only [sZ]
  · rw [tIZY]; cf; linarith only [mul_pos S.h0 sY]
  · rw [tJXZ]; cf; linarith only [mul_pos S.b0 sZ]
  · rw [tKYX]; cf; linarith only [mul_pos a0 sY]
  · -- the vertices `0` and `2` are not both outside
    by_contra hn
    have out : ∀ o : Fin 7, o ∉ ({3, 4, 5} : Finset (Fin 7)) → 0 ≤ tri 𝓜 3 4 5 (fun t => 𝓜 o t - 𝓜 3 t) := fun o ho => by
      by_contra c
      exact hn (get 3 4 5 o {3, 4, 5} (by decide) (by decide) (by decide) (by decide) (by decide) ho (not_le.1 c))
    have h0 := out 0 (by decide)
    have h2 := out 2 (by decide)
    rw [tXYZ] at h0 h2
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h2
    have V : 0 < a * f * g + b * d * h := add_pos (mul_pos (mul_pos a0 S.f0) S.g0) (mul_pos (mul_pos S.b0 S.d0) S.h0)
    linarith only [mul_nonneg S.d0.le h0, mul_nonneg S.f0.le h2, mul_pos V sY]

theorem normals_neg (F : Normals x) : Normals fun i => -x i := fun s hs => by
  obtain ⟨N, hN⟩ := F s hs
  exact ⟨-N, neg_normal hN⟩

/-- The theorem in the order `0`, `1`, `2`, for positive orientation. -/
theorem locally_pos {A p α β r₁ r₂ : ℝ} (F : Normals x) (H : Coord x C 𝓜) (S : Shape a b d f g h l m n) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C))
    (W : a * (1 - g) < h * (1 - b)) (hA : A = m * (d - g) + h * l) (hp : p = h * (1 - n) - f * m) (E1 : A < p) (E2 : l * p < (1 - m - n) * A)
    (E3 : p * (1 - d) < A * f) (E4 : (f * a + b * h - f * h) * A < (d * h + a * g - d * a) * p)
    (hr1 : r₁ * d = 1 - f) (hr2 : r₂ * a = 1 - b) (hβ : β = α * r₂ - r₁) (β0 : 0 ≤ β) (G1 : α * d ≤ 1) (G2 : (d - l) * α ≤ m)
    (V1 : α * (1 - l - n) ≤ m * (1 + β)) (V2 : b * (1 - h) ≤ α * (b * g) + β * (g * (a - 1))) : IsLocallyRupert (Finset.univ.image x) := by
  have T := faces_of_normals F H S hD
  have F2 := (sign_iff H hD 2 4 3 5).1 (T.kyx 5 (by decide) (by decide) (by decide))
  have T1 := (sign_iff H hD 1 3 5 6).1 (T.jxz 6 (by decide) (by decide) (by decide))
  have T2 := (sign_iff H hD 2 4 3 6).1 (T.kyx 6 (by decide) (by decide) (by decide))
  rw [tKYX] at F2 T2
  rw [tJXZ] at T1
  simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at F2 T1 T2
  refine locally_of_shape H hD T S W ?_ ?_ ?_ hA hp E1 ?_ E3 E4 hr1 hr2 hβ β0 G1 G2 V1 V2
  · linarith only [F2]
  · linarith only [T1]
  · linarith only [T2]
  · refine lt_of_mul_lt_mul_left (a := m) ?_ S.m0.le
    rw [hA, hp] at E2; linarith only [E2]

/-- The theorem in the order `0`, `1`, `2`. -/
theorem locally_any {A p α β r₁ r₂ : ℝ} (F : Normals x) (H : Coord x C 𝓜) (S : Shape a b d f g h l m n)
    (W : a * (1 - g) < h * (1 - b)) (hA : A = m * (d - g) + h * l) (hp : p = h * (1 - n) - f * m) (E1 : A < p) (E2 : l * p < (1 - m - n) * A)
    (E3 : p * (1 - d) < A * f) (E4 : (f * a + b * h - f * h) * A < (d * h + a * g - d * a) * p)
    (hr1 : r₁ * d = 1 - f) (hr2 : r₂ * a = 1 - b) (hβ : β = α * r₂ - r₁) (β0 : 0 ≤ β) (G1 : α * d ≤ 1) (G2 : (d - l) * α ≤ m)
    (V1 : α * (1 - l - n) ≤ m * (1 + β)) (V2 : b * (1 - h) ≤ α * (b * g) + β * (g * (a - 1))) : IsLocallyRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne (det_ne F H S) with hD | hD
  · refine Minimality.Frame.isLocallyRupert_neg _ ?_
    rw [Finset.image_image]
    change IsLocallyRupert (Finset.univ.image fun i => -x i)
    have e : ∀ i, -x i - -C = -(x i - C) := fun i => by abel
    refine locally_pos (C := -C) (normals_neg F) (fun i => ?_) S ?_ W hA hp E1 E2 E3 E4 hr1 hr2 hβ β0 G1 G2 V1 V2
    · rw [e, H i]; simp only [vec, e]; module
    · simp only [e, det_neg]; linarith only [hD]
  · exact locally_pos F H S hD W hA hp E1 E2 E3 E4 hr1 hr2 hβ β0 G1 G2 V1 V2

/-! ## All orders -/

/-- The ten faces are kept by the new labels. -/
theorem ten_relabel : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))),
    s.image (relabel i j k) ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))) := by
  decide +kernel

theorem normals_relabel (F : Normals x) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : Normals (x ∘ relabel i j k) := fun s hs => by
  obtain ⟨N, hN⟩ := F _ (ten_relabel i j k hij hjk hik s hs)
  exact ⟨N, normal_relabel (relabel_injective i j k hij hjk hik) hN⟩

theorem image_relabel {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : Finset.univ.image (x ∘ relabel i j k) = Finset.univ.image x := by
  rw [← Finset.image_image, Finset.image_univ_of_surjective (Finite.surjective_of_injective (relabel_injective i j k hij hjk hik))]

end LargeEntryView

open LargeEntryView
open EdgeViewLevelLine (relabel)

/-- **One large entry**, for all orders of the indices. -/
theorem oneLargeEntrySeparatedViewLocally : OneLargeEntrySeparatedViewLocally := by
  intro x C e c F P Q i j k hij hjk hik hi hj hk ht a1 ⟨b0, b1⟩ ⟨d0, d1⟩ ⟨f0, f1⟩ ⟨g0, g1⟩ ⟨h0, h1⟩ sY sZ c0 sum p r E1 E2 E3 E4 W α β β0 V1 V2 G1 G2
  rw [← image_relabel (x := x) hij hjk hik]
  have hP : ∀ l, x (![0, 1, 2] l) - C = P l := fun l => by fin_cases l <;> rfl
  have hQ : ∀ l, x (![3, 4, 5] l) - C = Q l := fun l => by fin_cases l <;> rfl
  have S : Shape (e i j) (e i k) (e j i) (e j k) (e k i) (e k j) (c i) (c j) (c k) :=
    ⟨a1, b0, b1, d0, d1, f0, f1, g0, g1, h0, h1, c0 i, c0 j, c0 k, sum, sY, sZ⟩
  refine locally_any (C := C) (A := r) (p := p) (α := α) (β := β) (r₁ := (1 - e j k) / e j i) (r₂ := (1 - e i k) / e i j) (normals_relabel F hij hjk hik)
    (fun o => ?_) S W rfl rfl E1 E2 E3 E4 (div_mul_cancel₀ _ d0.ne') (div_mul_cancel₀ _ (one_pos.trans_le a1).ne') rfl β0 G1 G2 V1 V2
  have e0 : (x ∘ relabel i j k) 0 - C = P i := hP i
  have e1 : (x ∘ relabel i j k) 1 - C = P j := hP j
  have e2 : (x ∘ relabel i j k) 2 - C = P k := hP k
  rw [e0, e1, e2]
  fin_cases o
  · refine e0.trans ?_; simp [vec, M]
  · refine e1.trans ?_; simp [vec, M]
  · refine e2.trans ?_; simp [vec, M]
  · refine ((hQ i).trans hi).trans ?_; simp [vec, M]
  · refine ((hQ j).trans hj).trans ?_; simp [vec, M]
  · refine ((hQ k).trans hk).trans ?_; simp [vec, M]
  · refine ht.trans ?_; simp [vec, M]

/-! ## An example -/

namespace LargeEntryView

/-- The vertices, with `C = 0` and right angles at `C`. The large entry is `9 / 8`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[0, 9/8, 1/4], !₂[7/8, 0, 3/4], !₂[3/4, 3/4, 0], !₂[1/8, 3/8, 1/8]]

/-- The coordinates from `C`. -/
noncomputable def exe : Fin 3 → Fin 3 → ℝ := ![![0, 9/8, 1/4], ![7/8, 0, 3/4], ![3/4, 3/4, 0]]

set_option maxHeartbeats 1000000 in
-- seventy comparisons of a vertex with a face
theorem ex_normals : Normals ex := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨!₂[-1/2, -1/8, -1/8], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[-3/8, -3/4, -3/8], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[-1/8, -1/8, -1/2], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[-3/8, 0, 0], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, -5/8, 0], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, 0, -1/2], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[9/16, 3/16, 3/32], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[1/16, 3/16, -3/32], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[9/32, 21/32, 63/64], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[15/32, 19/32, 33/64], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]

/-- The theorem opens this solid, with `α = 1 / 2`. The tests `LocallyOneLargeEntryNegativeVolume` and `LocallyForOneLargeEntryWithFarVertex` do not apply to it. -/
example : IsLocallyRupert (Finset.univ.image ex) := by
  refine oneLargeEntrySeparatedViewLocally ex 0 exe ![1/8, 3/8, 1/8] ex_normals 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (1 / 2) ?_ ?_ ?_ ?_ ?_
  · ext t; fin_cases t <;> norm_num [ex, exe]
  · ext t; fin_cases t <;> norm_num [ex, exe]
  · ext t; fin_cases t <;> norm_num [ex, exe]
  · ext t; fin_cases t <;> norm_num [ex, exe]
  all_goals first | (norm_num [exe]; done) | (intro t; fin_cases t <;> norm_num)

end LargeEntryView

end MinimalityExtra
