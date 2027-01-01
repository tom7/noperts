module

public import MinimalityExtra.LargeEntryTheorem
public import MinimalityExtra.CappedOctahedron.Statements13

/-!
# Views in the planes of two faces of an octahedron with one capped face

The vertices are `x 0, …, x 6`; in the comments `I J K` are `x 0 x 1 x 2`, `X Y Z` are `x 3 x 4 x 5`, and `T` is `x 6`. The planes of the faces with two vertices of `x 0 x 1 x 2` and one of `x 3 x 4 x 5` meet at `C`. In the coordinates
from `C` a view is `r 0 • I + r 1 • J + r 2 • K`.

The statements are in `CappedOctahedron.Statements13`, and their theorems are at the end. The lemmas for the positive orientation are these.

* `across_base_pos`, `along_apex_edge_pos`: views in the plane `XYZ` (or seeing it from behind), with a pentagon or a hexagon as outline.
* `edge_on_both_pos`: the view in the planes `XYZ` and `I K Y`.
* `parallel_sides_pos`: a view in the plane `I J Z` with two parallel sides and the two arcs apart in height.
* `in_side_plane_pos`: views in the plane `K X Y`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra

namespace FacePlaneViews

open TipPiercing LargeCoordinates LargeEntryView
open EdgeViewLevelLine (relabel relabel_injective normal_relabel)

variable {x : Fin 7 → ℝ³} {a b d f g h l m n α β γ s t : ℝ} {C : ℝ³}

local notation "𝓜" => M a b d f g h l m n
local notation "𝓿" => vec (x 0 - C) (x 1 - C) (x 2 - C)

local macro "cf" : tactic => `(tactic| simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])

/-- What is used of the numbers of the shape: the entries are positive, the two entries of a row add to more than `1`, and the tip is below the base. -/
structure Rows (a b d f g h l m n : ℝ) : Prop where
  a0 : 0 < a
  b0 : 0 < b
  d0 : 0 < d
  f0 : 0 < f
  g0 : 0 < g
  h0 : 0 < h
  sX : 1 < a + b
  sY : 1 < d + f
  sZ : 1 < g + h
  sum : l + m + n < 1

/-! ## Faces and orientation -/

theorem det_ne (F : Normals x) (H : Coord x C 𝓜) (S : Rows a b d f g h l m n) : det3 (x 0 - C) (x 1 - C) (x 2 - C) ≠ 0 := by
  obtain ⟨u, hu⟩ := F {1, 2, 3} (by decide)
  obtain ⟨v, hv⟩ := F {0, 2, 4} (by decide)
  obtain ⟨w, hw⟩ := F {0, 1, 5} (by decide)
  have h3 : x 3 - C = a • (x 1 - C) + b • (x 2 - C) := by rw [H 3]; simp [vec, M]
  have h4 : x 4 - C = d • (x 0 - C) + f • (x 2 - C) := by rw [H 4]; simp [vec, M]
  have h5 : x 5 - C = g • (x 0 - C) + h • (x 1 - C) := by rw [H 5]; simp [vec, M]
  obtain ⟨u1, u2, u0⟩ := normal_zero (o := 0) hu (by decide) (by decide) (by decide) (by decide) h3 S.sX
  obtain ⟨v0, v2, v1⟩ := normal_zero (o := 1) hv (by decide) (by decide) (by decide) (by decide) h4 S.sY
  obtain ⟨w0, w1, w2⟩ := normal_zero (o := 2) hw (by decide) (by decide) (by decide) (by decide) h5 S.sZ
  intro z
  have G := gram_det (x 0 - C) (x 1 - C) (x 2 - C) u v w
  rw [z, u1, u2, v0, v2, w0, w1] at G
  have := mul_neg_of_neg_of_pos u0 (mul_pos_of_neg_of_neg v1 w2)
  linarith only [G, this]

theorem faces (F : Normals x) (H : Coord x C 𝓜) (S : Rows a b d f g h l m n) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) : Faces x := by
  have sX := sub_pos.2 S.sX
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
  · rw [tKYX]; cf; linarith only [mul_pos S.a0 sY]
  · -- the vertices `0` and `2` are not both outside
    by_contra hn
    have out : ∀ o : Fin 7, o ∉ ({3, 4, 5} : Finset (Fin 7)) → 0 ≤ tri 𝓜 3 4 5 (fun t => 𝓜 o t - 𝓜 3 t) := fun o ho => by
      by_contra c
      exact hn (get 3 4 5 o {3, 4, 5} (by decide) (by decide) (by decide) (by decide) (by decide) ho (not_le.1 c))
    have h0 := out 0 (by decide)
    have h2 := out 2 (by decide)
    rw [tXYZ] at h0 h2
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h2
    have V : 0 < a * f * g + b * d * h := add_pos (mul_pos (mul_pos S.a0 S.f0) S.g0) (mul_pos (mul_pos S.b0 S.d0) S.h0)
    linarith only [mul_nonneg S.d0.le h0, mul_nonneg S.f0.le h2, mul_pos V sY]

theorem injective (F : Normals x) : Function.Injective x := by
  intro p q e
  by_contra ne
  have key : ∀ p q : Fin 7, p ≠ q → ∃ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))),
      p ∈ s ∧ q ∉ s := by decide +kernel
  obtain ⟨s, hs, hp, hq⟩ := key p q ne
  obtain ⟨N, hN⟩ := F s hs
  have := inner_lt hN hp hq
  rw [e, sub_self, inner_zero_right] at this
  exact lt_irrefl 0 this

theorem ne_zero (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) {r : Fin 3 → ℝ} (h2 : r 2 ≠ 0) : 𝓿 r ≠ 0 := by
  intro z
  have e := det_vec (x 0 - C) (x 1 - C) (x 2 - C) ![1, 0, 0] ![0, 1, 0] r
  have e0 : det3 (𝓿 ![1, 0, 0]) (𝓿 ![0, 1, 0]) 0 = 0 := by simp [det3]
  rw [z, e0] at e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e
  exact mul_ne_zero h2 hD.ne' (by linear_combination -e)

/-- Both orientations from the positive one. `Z` is what is asked of the differences of the heights. -/
theorem orient (F : Normals x) (H : Coord x C 𝓜) (S : Rows a b d f g h l m n) (r : Fin 3 → ℝ) (Z : (Fin 7 → Fin 7 → ℝ) → Prop)
    (hz : Z fun p q => ⟪𝓿 r, x p - x q⟫)
    (key : ∀ (y : Fin 7 → ℝ³) (D : ℝ³), Normals y → Coord y D 𝓜 → 0 < det3 (y 0 - D) (y 1 - D) (y 2 - D) →
      (Z fun p q => ⟪vec (y 0 - D) (y 1 - D) (y 2 - D) r, y p - y q⟫) → IsLocallyRupert (Finset.univ.image y)) :
    IsLocallyRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne (det_ne F H S) with hD | hD
  · refine Minimality.Frame.isLocallyRupert_neg _ ?_
    rw [Finset.image_image]
    change IsLocallyRupert (Finset.univ.image fun i => -x i)
    have e : ∀ i, -x i - -C = -(x i - C) := fun i => by abel
    have ev : vec (-x 0 - -C) (-x 1 - -C) (-x 2 - -C) r = -𝓿 r := by simp only [vec, e]; module
    refine key _ (-C) (normals_neg F) (fun i => ?_) ?_ ?_
    · rw [e, H i]; simp only [vec, e]; module
    · simp only [e, det_neg]; linarith only [hD]
    · have hh : (fun p q => ⟪vec (-x 0 - -C) (-x 1 - -C) (-x 2 - -C) r, -x p - -x q⟫) = fun p q => ⟪𝓿 r, x p - x q⟫ := by
        funext p q
        rw [ev, show -x p - -x q = -(x p - x q) by abel, inner_neg_neg]
      rw [hh]; exact hz
  · exact key x C F H hD hz

theorem lower {u : ℝ³} {p q : Fin 7} (h : 0 < ⟪u, x p - x q⟫) : ⟪x q, u⟫ < ⟪x p, u⟫ := by
  rw [inner_sub_right, sub_pos, real_inner_comm, real_inner_comm (x p)] at h; exact h

/-! ## The numbers of the plane `XYZ` -/

theorem plane_numbers (e1 : β * a + γ * b = 1) (e2 : α * d + γ * f = 1) (e3 : α * g + β * h = 1) :
    (a * f * g + b * d * h) * α = f * a + b * h - f * h ∧ (a * f * g + b * d * h) * β = f * g + b * d - b * g ∧
      (a * f * g + b * d * h) * γ = d * h + a * g - d * a :=
  ⟨by linear_combination (-(f * h)) * e1 + b * h * e2 + a * f * e3, by linear_combination f * g * e1 - b * g * e2 + b * d * e3,
    by linear_combination d * h * e1 + a * g * e2 - a * d * e3⟩

theorem volume_pos (S : Rows a b d f g h l m n) : 0 < a * f * g + b * d * h :=
  add_pos (mul_pos (mul_pos S.a0 S.f0) S.g0) (mul_pos (mul_pos S.b0 S.d0) S.h0)

/-- `J` and `K` are on the inner side of the face `XYZ`. -/
theorem below_base (H : Coord x C 𝓜) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (T : Faces x) (S : Rows a b d f g h l m n)
    (e1 : β * a + γ * b = 1) (e2 : α * d + γ * f = 1) (e3 : α * g + β * h = 1) : β < 1 ∧ γ < 1 := by
  have V := volume_pos S
  obtain ⟨-, hQ, hR⟩ := plane_numbers e1 e2 e3
  have hJ := (sign_iff H hD 3 4 5 1).1 (T.xyz 1 (by decide) (by decide) (by decide))
  have hK := (sign_iff H hD 3 4 5 2).1 (T.xyz 2 (by decide) (by decide) (by decide))
  rw [tXYZ] at hJ hK
  simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hJ hK
  rw [← hQ, ← hR] at hJ hK
  constructor
  · have : (a * f * g + b * d * h) * (β - 1) < 0 := by
      linear_combination hJ + (a * f * g + b * d * h) * e1
    linarith only [neg_of_mul_neg_right this V.le]
  · have : (a * f * g + b * d * h) * (γ - 1) < 0 := by
      linear_combination hK + (a * f * g + b * d * h) * e1
    linarith only [neg_of_mul_neg_right this V.le]

/-- A tilt that sees `XYZ` from behind and lowers the second coordinate. -/
theorem exists_tilt {P Q R : ℝ} (h : P ≠ 0 ∨ R ≠ 0) : ∃ z : Fin 3 → ℝ, z 1 < 0 ∧ P * z 0 + Q * z 1 + R * z 2 < 0 := by
  have q : 0 < P ^ 2 + R ^ 2 := by
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  refine ⟨![-((|Q| + 1) / (P ^ 2 + R ^ 2)) * P, -1, -((|Q| + 1) / (P ^ 2 + R ^ 2)) * R], ?_, ?_⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · norm_num
  · have e : P * (-((|Q| + 1) / (P ^ 2 + R ^ 2)) * P) + Q * -1 + R * (-((|Q| + 1) / (P ^ 2 + R ^ 2)) * R) = -(|Q| + 1) - Q := by
      field_simp; ring
    rw [e]; linarith only [neg_abs_le Q]

theorem tilt_base (S : Rows a b d f g h l m n) (e2 : α * d + γ * f = 1) (e1 : β * a + γ * b = 1) (e3 : α * g + β * h = 1) :
    ∃ z : Fin 3 → ℝ, z 1 < 0 ∧ (f * a + b * h - f * h) * z 0 + (f * g + b * d - b * g) * z 1 + (d * h + a * g - d * a) * z 2 < 0 := by
  have V := volume_pos S
  obtain ⟨hP, -, hR⟩ := plane_numbers e1 e2 e3
  refine exists_tilt ?_
  by_contra c
  rw [not_or, not_not, not_not, ← hP, ← hR] at c
  have a0 : α = 0 := (mul_eq_zero.1 c.1).resolve_left V.ne'
  have c0 : γ = 0 := (mul_eq_zero.1 c.2).resolve_left V.ne'
  rw [a0, c0] at e2
  norm_num at e2

/-! ## Views in the plane `XYZ`, or seeing `XYZ` from behind -/

/-- The pentagon `I Y X J T`. -/
theorem across_base_pos (F : Normals x) (H : Coord x C 𝓜) (S : Rows a b d f g h l m n) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C))
    (e1 : β * a + γ * b = 1) (e2 : α * d + γ * f = 1) (e3 : α * g + β * h = 1) (base : α * s + β * t + γ ≤ 0) (hs : s < 0) (ht : t ≤ 0)
    (ikt : m * s + (1 - l - n) * t + m < 0) (jkt : (1 - m - n) * s + l * t + l < 0) (ijt : 0 < n * s + n * t + (1 - l - m))
    (kxy : 0 < a * (1 - f) * s + d * (1 - b) * t + a * d) (iyz : f * h * s + f * (1 - g) * t + h * (1 - d) < 0)
    (jxz : b * (1 - h) * s + b * g * t - g * (a - 1) < 0)
    (XJ : 0 < ⟪𝓿 ![s, t, 1], x 3 - x 1⟫) (JT : 0 < ⟪𝓿 ![s, t, 1], x 1 - x 6⟫)
    (I : 0 < ⟪𝓿 ![s, t, 1], x 4 - x 0⟫ ∨ 0 < ⟪𝓿 ![s, t, 1], x 6 - x 0⟫) : IsLocallyRupert (Finset.univ.image x) := by
  have T := faces F H S hD
  have V := volume_pos S
  obtain ⟨hP, hQ, hR⟩ := plane_numbers e1 e2 e3
  obtain ⟨z, z1, zb⟩ := tilt_base S e2 e1 e3
  have xyz : tri 𝓜 3 4 5 ![s, t, 1] ≤ 0 := by
    rw [tXYZ]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hP, ← hQ, ← hR]
    linarith only [mul_nonpos_of_nonneg_of_nonpos V.le base]
  have S1 : Side x (𝓿 ![s, t, 1]) (𝓿 z) 0 4 := by
    refine side H hD T.kiy.rot T.izy.rot.rot ?_ (.inl ?_)
    · rw [tri_rot, tKIY, tri_rot, tKIY]; cf
      rcases ht.lt_or_eq with c | c
      · exact .inl (neg_pos.2 (mul_neg_of_pos_of_neg (sub_pos.2 S.sY) c))
      · exact .inr ⟨by rw [c, mul_zero, neg_zero], neg_pos.2 (mul_neg_of_pos_of_neg (sub_pos.2 S.sY) z1)⟩
    · rw [tri_rot, tri_rot, tIZY]; cf; linarith only [iyz]
  have S2 : Side x (𝓿 ![s, t, 1]) (𝓿 z) 4 3 := by
    refine side H hD T.kyx.rot T.xyz (.inl ?_) ?_
    · rw [tri_rot, tKYX]; cf; linarith only [kxy]
    · rcases xyz.lt_or_eq with c | c
      · exact .inl c
      · exact .inr ⟨c, by rw [tXYZ]; exact zb⟩
  have S3 : Side x (𝓿 ![s, t, 1]) (𝓿 z) 3 1 := by
    refine side H hD T.jkx.rot.rot T.jxz (.inl ?_) (.inl ?_)
    · rw [tri_rot, tri_rot, tJKX]; cf; exact neg_pos.2 (mul_neg_of_pos_of_neg (sub_pos.2 S.sX) hs)
    · rw [tJXZ]; cf; linarith only [jxz]
  have S4 : Side x (𝓿 ![s, t, 1]) (𝓿 z) 1 6 := by
    refine side H hD T.jkt.rot T.ijt.rot.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tJKT]; cf; linarith only [jkt]
    · rw [tri_rot, tri_rot, tIJT]; cf; linarith only [ijt]
  have S5 : Side x (𝓿 ![s, t, 1]) (𝓿 z) 6 0 := by
    refine side H hD T.kit.rot.rot T.ijt.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tri_rot, tKIT]; cf; linarith only [ikt]
    · rw [tri_rot, tIJT]; cf; linarith only [ijt]
  refine rim (v := 𝓿 z) (injective F) (ne_zero (r := ![s, t, 1]) hD (by simp)) 5 (by omega) (![0, 4, 3, 1, 6] : Fin 5 → Fin 7) (by decide : Function.Injective (![0, 4, 3, 1, 6] : Fin 5 → Fin 7))
    (fun i => ?_) (fun i j h1 h2 h3 p q p' q' => ?_)
  · revert i
    change ∀ i : Fin 5, _
    intro i; fin_cases i
    exacts [S1, S2, S3, S4, S5]
  · have XJ' := lower XJ
    have JT' := lower JT
    have peak : ∀ i : Fin 5, ⟪x ((![0, 4, 3, 1, 6] : Fin 5 → Fin 7) (i - 1)), 𝓿 ![s, t, 1]⟫ ≤ ⟪x ((![0, 4, 3, 1, 6] : Fin 5 → Fin 7) i), 𝓿 ![s, t, 1]⟫ →
        ⟪x ((![0, 4, 3, 1, 6] : Fin 5 → Fin 7) (i + 1)), 𝓿 ![s, t, 1]⟫ ≤ ⟪x ((![0, 4, 3, 1, 6] : Fin 5 → Fin 7) i), 𝓿 ![s, t, 1]⟫ → i = 1 ∨ i = 2 := by
      intro i p q
      fin_cases i
      · change ⟪x 6, 𝓿 ![s, t, 1]⟫ ≤ ⟪x 0, 𝓿 ![s, t, 1]⟫ at p
        change ⟪x 4, 𝓿 ![s, t, 1]⟫ ≤ ⟪x 0, 𝓿 ![s, t, 1]⟫ at q
        rcases I with I | I
        · exact absurd q (not_le.2 (lower I))
        · exact absurd p (not_le.2 (lower I))
      · exact .inl rfl
      · exact .inr rfl
      · change ⟪x 3, 𝓿 ![s, t, 1]⟫ ≤ ⟪x 1, 𝓿 ![s, t, 1]⟫ at p
        exact absurd p (not_le.2 XJ')
      · change ⟪x 1, 𝓿 ![s, t, 1]⟫ ≤ ⟪x 6, 𝓿 ![s, t, 1]⟫ at p
        exact absurd p (not_le.2 JT')
    have fin : ∀ i j : Fin 5, (i = 1 ∨ i = 2) → (j = 1 ∨ j = 2) → j ≠ i → j ≠ i + 1 → i ≠ j + 1 → False := by decide
    exact fin i j (peak i p q) (peak j p' q') h1 h2 h3

/-- The hexagon `I K Y X J T`. -/
theorem along_apex_edge_pos (F : Normals x) (H : Coord x C 𝓜) (S : Rows a b d f g h l m n) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C))
    (e1 : β * a + γ * b = 1) (e2 : α * d + γ * f = 1) (e3 : α * g + β * h = 1) (base : α * s + β * t + γ ≤ 0) (hs : s < 0) (ht : 0 < t)
    (ikt : m * s + (1 - l - n) * t + m < 0) (jkt : (1 - m - n) * s + l * t + l < 0) (ijt : 0 < n * s + n * t + (1 - l - m))
    (kxy : 0 < a * (1 - f) * s + d * (1 - b) * t + a * d) (jxz : b * (1 - h) * s + b * g * t - g * (a - 1) < 0)
    (YX : 0 < ⟪𝓿 ![s, t, 1], x 4 - x 3⟫) (XJ : 0 < ⟪𝓿 ![s, t, 1], x 3 - x 1⟫) (JT : 0 < ⟪𝓿 ![s, t, 1], x 1 - x 6⟫)
    (I : 0 < ⟪𝓿 ![s, t, 1], x 2 - x 0⟫ ∨ 0 < ⟪𝓿 ![s, t, 1], x 6 - x 0⟫) : IsLocallyRupert (Finset.univ.image x) := by
  have T := faces F H S hD
  have V := volume_pos S
  obtain ⟨hP, hQ, hR⟩ := plane_numbers e1 e2 e3
  obtain ⟨z, -, zb⟩ := tilt_base S e2 e1 e3
  have xyz : tri 𝓜 3 4 5 ![s, t, 1] ≤ 0 := by
    rw [tXYZ]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hP, ← hQ, ← hR]
    linarith only [mul_nonpos_of_nonneg_of_nonpos V.le base]
  have iky : 0 < (d + f - 1) * t := mul_pos (sub_pos.2 S.sY) ht
  have S1 : Side x (𝓿 ![s, t, 1]) (𝓿 z) 0 2 := by
    refine side H hD T.kit T.kiy (.inl ?_) (.inl ?_)
    · rw [tKIT]; cf; linarith only [ikt]
    · rw [tKIY]; cf; linarith only [iky]
  have S2 : Side x (𝓿 ![s, t, 1]) (𝓿 z) 2 4 := by
    refine side H hD T.kyx T.kiy.rot.rot (.inl ?_) (.inl ?_)
    · rw [tKYX]; cf; linarith only [kxy]
    · rw [tri_rot, tri_rot, tKIY]; cf; linarith only [iky]
  have S3 : Side x (𝓿 ![s, t, 1]) (𝓿 z) 4 3 := by
    refine side H hD T.kyx.rot T.xyz (.inl ?_) ?_
    · rw [tri_rot, tKYX]; cf; linarith only [kxy]
    · rcases xyz.lt_or_eq with c | c
      · exact .inl c
      · exact .inr ⟨c, by rw [tXYZ]; exact zb⟩
  have S4 : Side x (𝓿 ![s, t, 1]) (𝓿 z) 3 1 := by
    refine side H hD T.jkx.rot.rot T.jxz (.inl ?_) (.inl ?_)
    · rw [tri_rot, tri_rot, tJKX]; cf; exact neg_pos.2 (mul_neg_of_pos_of_neg (sub_pos.2 S.sX) hs)
    · rw [tJXZ]; cf; linarith only [jxz]
  have S5 : Side x (𝓿 ![s, t, 1]) (𝓿 z) 1 6 := by
    refine side H hD T.jkt.rot T.ijt.rot.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tJKT]; cf; linarith only [jkt]
    · rw [tri_rot, tri_rot, tIJT]; cf; linarith only [ijt]
  have S6 : Side x (𝓿 ![s, t, 1]) (𝓿 z) 6 0 := by
    refine side H hD T.kit.rot.rot T.ijt.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tri_rot, tKIT]; cf; linarith only [ikt]
    · rw [tri_rot, tIJT]; cf; linarith only [ijt]
  refine rim (v := 𝓿 z) (injective F) (ne_zero (r := ![s, t, 1]) hD (by simp)) 6 (by omega) (![0, 2, 4, 3, 1, 6] : Fin 6 → Fin 7) (by decide : Function.Injective (![0, 2, 4, 3, 1, 6] : Fin 6 → Fin 7))
    (fun i => ?_) (fun i j h1 h2 h3 p q p' q' => ?_)
  · revert i
    change ∀ i : Fin 6, _
    intro i; fin_cases i
    exacts [S1, S2, S3, S4, S5, S6]
  · have YX' := lower YX
    have XJ' := lower XJ
    have JT' := lower JT
    have peak : ∀ i : Fin 6, ⟪x ((![0, 2, 4, 3, 1, 6] : Fin 6 → Fin 7) (i - 1)), 𝓿 ![s, t, 1]⟫ ≤ ⟪x ((![0, 2, 4, 3, 1, 6] : Fin 6 → Fin 7) i), 𝓿 ![s, t, 1]⟫ →
        ⟪x ((![0, 2, 4, 3, 1, 6] : Fin 6 → Fin 7) (i + 1)), 𝓿 ![s, t, 1]⟫ ≤ ⟪x ((![0, 2, 4, 3, 1, 6] : Fin 6 → Fin 7) i), 𝓿 ![s, t, 1]⟫ → i = 1 ∨ i = 2 := by
      intro i p q
      fin_cases i
      · change ⟪x 6, 𝓿 ![s, t, 1]⟫ ≤ ⟪x 0, 𝓿 ![s, t, 1]⟫ at p
        change ⟪x 2, 𝓿 ![s, t, 1]⟫ ≤ ⟪x 0, 𝓿 ![s, t, 1]⟫ at q
        rcases I with I | I
        · exact absurd q (not_le.2 (lower I))
        · exact absurd p (not_le.2 (lower I))
      · exact .inl rfl
      · exact .inr rfl
      · change ⟪x 4, 𝓿 ![s, t, 1]⟫ ≤ ⟪x 3, 𝓿 ![s, t, 1]⟫ at p
        exact absurd p (not_le.2 YX')
      · change ⟪x 3, 𝓿 ![s, t, 1]⟫ ≤ ⟪x 1, 𝓿 ![s, t, 1]⟫ at p
        exact absurd p (not_le.2 XJ')
      · change ⟪x 1, 𝓿 ![s, t, 1]⟫ ≤ ⟪x 6, 𝓿 ![s, t, 1]⟫ at p
        exact absurd p (not_le.2 JT')
    have fin : ∀ i j : Fin 6, (i = 1 ∨ i = 2) → (j = 1 ∨ j = 2) → j ≠ i → j ≠ i + 1 → i ≠ j + 1 → False := by decide
    exact fin i j (peak i p q) (peak j p' q') h1 h2 h3

/-- The view in the planes `XYZ` and `I K Y`. -/
theorem edge_on_both_pos (F : Normals x) (H : Coord x C 𝓜) (S : Rows a b d f g h l m n) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C))
    (ha : h < a) (l0 : 0 ≤ l) (m0 : 0 < m)
    (e1 : β * a + γ * b = 1) (e2 : α * d + γ * f = 1) (e3 : α * g + β * h = 1) (α0 : 0 < α) (αγ : α < γ) (cap : n * γ < (1 - l - m) * α)
    (XJ : 0 < ⟪𝓿 ![-γ, 0, α], x 3 - x 1⟫) (JT : 0 < ⟪𝓿 ![-γ, 0, α], x 1 - x 6⟫)
    (I : 0 < ⟪𝓿 ![-γ, 0, α], x 4 - x 0⟫ ∨ 0 < ⟪𝓿 ![-γ, 0, α], x 6 - x 0⟫) : IsLocallyRupert (Finset.univ.image x) := by
  have T := faces F H S hD
  obtain ⟨β1, γ1⟩ := below_base H hD T S e1 e2 e3
  have α1 := αγ.trans γ1
  have es : α * (-γ / α) = -γ := by field_simp
  have s0 : -γ / α < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (α0.trans αγ)) α0
  have s1 : -γ / α < -1 := by rw [div_lt_iff₀ α0]; linarith only [αγ]
  have scale : ∀ w : ℝ³, ⟪𝓿 ![-γ, 0, α], w⟫ = α * ⟪𝓿 ![-γ / α, 0, 1], w⟫ := fun w => by
    have : 𝓿 ![-γ, 0, α] = α • 𝓿 ![-γ / α, 0, 1] := by
      simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add, smul_smul, es, zero_smul, smul_zero, one_smul]
    rw [this, real_inner_smul_left]
  rw [scale] at XJ JT
  rw [scale, scale] at I
  have key : ∀ {k : ℝ}, 0 < α * k → 0 < k := fun c => pos_of_mul_pos_right c α0.le
  have neg : ∀ {k : ℝ}, α * k < 0 → k < 0 := fun c => neg_of_mul_neg_right c α0.le
  refine across_base_pos F H S hD e1 e2 e3 (s := -γ / α) (t := 0) ?_ s0 le_rfl ?_ ?_ ?_ ?_ ?_ ?_ (key XJ) (key JT) (I.imp key key)
  · rw [es]; linarith only
  · linarith only [mul_neg_of_pos_of_neg m0 (show -γ / α + 1 < 0 by linarith only [s1])]
  · refine neg ?_
    have h1 := mul_le_mul_of_nonneg_left αγ.le l0
    have h2 := mul_pos (show 0 < 1 - m - n - l by linarith only [S.sum]) (α0.trans αγ)
    have e : α * ((1 - m - n) * (-γ / α) + l * 0 + l) = (1 - m - n) * (α * (-γ / α)) + l * α := by ring
    rw [e, es]; linarith only [h1, h2]
  · refine key ?_
    have e : α * (n * (-γ / α) + n * 0 + (1 - l - m)) = n * (α * (-γ / α)) + (1 - l - m) * α := by ring
    rw [e, es]; linarith only [cap]
  · refine key ?_
    have e : α * (a * (1 - f) * (-γ / α) + d * (1 - b) * 0 + a * d) = a * (1 - f) * (α * (-γ / α)) + a * d * α := by ring
    have e' : a * (1 - f) * -γ + a * d * α = a * (1 - γ) := by linear_combination a * e2
    rw [e, es, e']; exact mul_pos S.a0 (sub_pos.2 γ1)
  · refine neg ?_
    have e : α * (f * h * (-γ / α) + f * (1 - g) * 0 + h * (1 - d)) = f * h * (α * (-γ / α)) + h * (1 - d) * α := by ring
    have e' : f * h * -γ + h * (1 - d) * α = h * (α - 1) := by linear_combination (-h) * e2
    rw [e, es, e']; exact mul_neg_of_pos_of_neg S.h0 (sub_neg.2 α1)
  · refine neg ?_
    have e : α * (b * (1 - h) * (-γ / α) + b * g * 0 - g * (a - 1)) = b * (1 - h) * (α * (-γ / α)) - g * (a - 1) * α := by ring
    have e' : b * (1 - h) * -γ - g * (a - 1) * α = (h - a) * (1 - β) := by linear_combination (h - 1) * e1 + (1 - a) * e3
    rw [e, es, e']; exact mul_neg_of_neg_of_pos (sub_neg.2 ha) (sub_pos.2 β1)

/-! ## A view with two parallel sides -/

/-- The pentagon `K Y Z J T`, with `KY` parallel to `JT` on the screen. -/
theorem parallel_sides_pos (F : Normals x) (H : Coord x C 𝓜) (S : Rows a b d f g h l m n) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C))
    (f1 : f < 1) (l0 : 0 ≤ l) (m0 : 0 < m) (n0 : 0 < n) {A B : ℝ} (hA : A = n * d + (1 - f) * l) (hB : B = (1 - f) * (1 - m))
    (e1 : β * a + γ * b = 1) (e2 : α * d + γ * f = 1) (e3 : α * g + β * h = 1)
    (AB : A < B) (iyz : (1 - g) * B < h * A) (kxy : a * (1 - f) * A < d * (1 - b) * B) (xyz : α * A < β * B)
    {τ : ℝ} (hK : ⟪𝓿 ![-A, B, 0], x 2⟫ < τ) (hT : ⟪𝓿 ![-A, B, 0], x 6⟫ < τ) (hY : τ < ⟪𝓿 ![-A, B, 0], x 4⟫)
    (hZ : τ < ⟪𝓿 ![-A, B, 0], x 5⟫) (hJ : τ < ⟪𝓿 ![-A, B, 0], x 1⟫) : IsLocallyRupert (Finset.univ.image x) := by
  have T := faces F H S hD
  have V := volume_pos S
  obtain ⟨hP, hQ, -⟩ := plane_numbers e1 e2 e3
  have f1' := sub_pos.2 f1
  have m1 : 0 < 1 - m := by linarith only [S.sum, l0, n0]
  have B0 : 0 < B := by rw [hB]; exact mul_pos f1' m1
  have dY : 1 - f < d := by linarith only [S.sY]
  have tip : 0 < d * (1 - m - n) - (1 - f) * l := by
    have h1 := mul_le_mul_of_nonneg_right dY.le l0
    have h2 := mul_pos S.d0 (show 0 < 1 - m - n - l by linarith only [S.sum])
    linarith only [h1, h2]
  have jxz : (1 - h) * A < g * B := by
    have h1 := mul_pos S.h0 (sub_pos.2 AB)
    nlinarith only [h1, iyz, AB]
  -- `Z` is on the inner side of the face `K X Y`
  have KXY := (sign_iff H hD 2 4 3 5).1 (T.kyx 5 (by decide) (by decide) (by decide))
  rw [tKYX] at KXY
  simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at KXY
  have atY : h * A + g * B < d * (1 - m) := by
    have h1 : a * d * (h * A + g * B) * (1 - f) < a * d * (d * B) := by
      have p1 := mul_lt_mul_of_pos_left kxy (mul_pos S.h0 S.d0)
      have p2 : d * B * (a * (1 - f) * g + d * (1 - b) * h) < d * B * (a * d) :=
        mul_lt_mul_of_pos_left (by linarith only [KXY]) (mul_pos S.d0 B0)
      nlinarith only [p1, p2]
    have h2 : (h * A + g * B) * (1 - f) < d * B := lt_of_mul_lt_mul_left (by linear_combination h1) (mul_pos S.a0 S.d0).le
    refine lt_of_mul_lt_mul_right ?_ f1'.le
    rw [hB] at h2 ⊢; linear_combination h2
  have hz : (𝓜 2 - 𝓜 4 : Fin 3 → ℝ) = ![-d, 0, 1 - f] := by
    funext i; fin_cases i <;> simp [M]
  have S1 : Side x (𝓿 ![-A, B, 0]) (𝓿 ![-d, 0, 1 - f]) 2 4 := by
    refine side H hD T.kyx T.kiy.rot.rot (.inl ?_) (.inl ?_)
    · rw [tKYX]; cf; linarith only [kxy]
    · rw [tri_rot, tri_rot, tKIY]; cf; linarith only [mul_pos (sub_pos.2 S.sY) B0]
  have S2 : Side x (𝓿 ![-A, B, 0]) (𝓿 ![-d, 0, 1 - f]) 4 5 := by
    refine side H hD T.xyz.rot T.izy.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tXYZ]; cf
      rw [← hP, ← hQ]
      linarith only [mul_lt_mul_of_pos_left xyz V]
    · rw [tri_rot, tIZY]; cf; linarith only [mul_lt_mul_of_pos_left iyz S.f0]
  have S3 : Side x (𝓿 ![-A, B, 0]) (𝓿 ![-d, 0, 1 - f]) 5 1 := by
    refine side H hD T.jxz.rot.rot T.ijz.rot (.inl ?_) (.inr ⟨?_, ?_⟩)
    · rw [tri_rot, tri_rot, tJXZ]; cf; linarith only [mul_lt_mul_of_pos_left jxz S.b0]
    · rw [tri_rot, tIJZ]; cf; ring
    · rw [tri_rot, tIJZ]; cf; linarith only [mul_pos (sub_pos.2 S.sZ) f1']
  have S4 : Side x (𝓿 ![-A, B, 0]) (𝓿 ![-d, 0, 1 - f]) 1 6 := by
    refine side H hD T.jkt.rot T.ijt.rot.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tJKT]; cf
      have e : -((1 - m - n) * -A + l * B + l * 0) = n * (d * (1 - m - n) - (1 - f) * l) := by rw [hA, hB]; ring
      rw [e]; exact mul_pos n0 tip
    · rw [tri_rot, tri_rot, tIJT]; cf; linarith only [mul_lt_mul_of_pos_left AB n0]
  have S5 : Side x (𝓿 ![-A, B, 0]) (𝓿 ![-d, 0, 1 - f]) 6 2 := by
    refine side H hD T.jkt.rot.rot T.kit.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tri_rot, tJKT]; cf
      have e : -((1 - m - n) * -A + l * B + l * 0) = n * (d * (1 - m - n) - (1 - f) * l) := by rw [hA, hB]; ring
      rw [e]; exact mul_pos n0 tip
    · rw [tri_rot, tKIT]; cf
      have h1 := mul_lt_mul_of_pos_left AB m0
      have h2 := mul_pos (show 0 < 1 - l - n - m by linarith only [S.sum]) B0
      linarith only [h1, h2]
  have sides : ∀ i : Fin 5, Side x (𝓿 ![-A, B, 0]) (𝓿 ![-d, 0, 1 - f]) ((![2, 4, 5, 1, 6] : Fin 5 → Fin 7) i) ((![2, 4, 5, 1, 6] : Fin 5 → Fin 7) (i + 1)) := by
    intro i; fin_cases i
    exacts [S1, S2, S3, S4, S5]
  obtain ⟨ε, o, k, t6, y, z, j⟩ := ((eventually_all.2 fun i => side_near (sides i)).and ((below_near hK).and ((below_near hT).and
    ((above_near hY).and ((above_near hZ).and (above_near hJ)))))).exists
  have O := outline_of_sides (k := 2) (l := ![2, 4, 5, 1, 6]) o
  have dt : ∀ i j : Fin 7, det3 (𝓿 ![-A, B, 0] + ε • 𝓿 ![-d, 0, 1 - f]) (x 4 - x 2) (x i - x j) =
      (-((1 - f) * B * (𝓜 i 0 - 𝓜 j 0) + (1 - f) * A * (𝓜 i 1 - 𝓜 j 1) + d * B * (𝓜 i 2 - 𝓜 j 2))) * det3 (x 0 - C) (x 1 - C) (x 2 - C) := by
    intro i j
    have e : 𝓿 ![-A, B, 0] + ε • 𝓿 ![-d, 0, 1 - f] = 𝓿 ![-A - ε * d, B, ε * (1 - f)] := by
      simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
    rw [e, H.sub 2 4, H.sub j i, det_vec]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have turn : ∀ {c : ℝ}, c < 0 → -1 * (c * det3 (x 0 - C) (x 1 - C) (x 2 - C)) > 0 := fun c0 => by
    linarith only [mul_neg_of_neg_of_pos c0 hD]
  have turn' : ∀ {c : ℝ}, 0 < c → -1 * (c * det3 (x 0 - C) (x 1 - C) (x 2 - C)) < 0 := fun c0 => by
    linarith only [mul_pos c0 hD]
  refine parallelSidesAndArcsApartLocally 7 4 x ![2, 4, 5, 1, 6] _ (by decide) O 3 (by decide) (by decide) (-1) τ
    ?_ (.inl ?_) (fun i h1 h2 => ?_) (fun i h1 => ?_) (.inl ⟨fun i h1 h2 => ?_, fun i h1 => ?_⟩)
  · change det3 _ (x 4 - x 2) (x 1 - x 6) = 0
    rw [dt]
    refine mul_eq_zero_of_left ?_ _
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hA, hB]; ring
  · change cross (x 4 - x 2) (x 1 - x 6) ≠ 0
    intro c
    have e := det3_inner (x 4 - x 2) (x 1 - x 6) (𝓿 ![0, 0, 1])
    rw [c, inner_zero_left, H.sub 2 4, H.sub 6 1, det_vec] at e
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e
    refine (mul_pos (mul_pos S.d0 m1) hD).ne' ?_
    linear_combination e
  · obtain rfl | rfl : i = 1 ∨ i = 2 := by revert h1 h2; revert i; decide
    · change -1 * det3 _ (x 4 - x 2) (x 4 - x 5) > 0
      rw [dt]
      refine turn ?_
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 := mul_lt_mul_of_pos_left atY f1'
      rw [hB] at h1 ⊢
      linear_combination h1
    · change -1 * det3 _ (x 4 - x 2) (x 5 - x 1) > 0
      rw [dt]
      refine turn ?_
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith only [mul_lt_mul_of_pos_left jxz f1']
  · obtain rfl : i = 4 := by revert h1; revert i; decide
    change -1 * det3 _ (x 4 - x 2) (x 6 - x 2) < 0
    rw [dt]
    refine turn' ?_
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have e : (1 - f) * B * (l - 0) + (1 - f) * A * (m - 0) + d * B * (n - 1) = -((1 - f) * (d * (1 - m - n) - (1 - f) * l)) := by
      rw [hA, hB]; ring
    have e' : (1 - f) * B * (l - 0) + (1 - f) * A * (m - 0) + d * B * (n - 1) < 0 := by
      rw [e]; exact neg_neg_of_pos (mul_pos f1' tip)
    linarith only [e']
  · obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by revert h1 h2; revert i; decide
    exacts [y, z, j]
  · obtain rfl | rfl : i = 0 ∨ i = 4 := by revert h1; revert i; decide
    exacts [k, t6]

/-! ## Views in the plane `K X Y` -/

/-- The pentagon `I K X J Z`. -/
theorem in_side_plane_pos (F : Normals x) (H : Coord x C 𝓜) (S : Rows a b d f g h l m n) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C))
    {p q w : ℝ} (side0 : a * (1 - f) * p + d * (1 - b) * q + a * d * w ≤ 0) (p0 : p < 0) (q0 : 0 < q) (w0 : w < 0)
    (ikt : m * p + (1 - l - n) * q + m * w < 0) (iyz : f * h * p + f * (1 - g) * q + h * (1 - d) * w < 0)
    (jxz : b * (1 - h) * p + b * g * q - g * (a - 1) * w < 0)
    (KI : 0 < ⟪𝓿 ![p, q, w], x 2 - x 0⟫) (XK : 0 < ⟪𝓿 ![p, q, w], x 3 - x 2⟫)
    (Z : 0 < ⟪𝓿 ![p, q, w], x 0 - x 5⟫ ∨ 0 < ⟪𝓿 ![p, q, w], x 1 - x 5⟫) : IsLocallyRupert (Finset.univ.image x) := by
  have T := faces F H S hD
  have ad := mul_pos S.a0 S.d0
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℝ, z = ![0, 0, -1] := ⟨_, rfl⟩
  have kz : tri 𝓜 2 4 3 z < 0 := by rw [tKYX, hz]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith only [ad]
  have S1 : Side x (𝓿 ![p, q, w]) (𝓿 z) 0 2 := by
    refine side H hD T.kit T.kiy (.inl ?_) (.inl ?_)
    · rw [tKIT]; cf; linarith only [ikt]
    · rw [tKIY]; cf; linarith only [mul_pos (sub_pos.2 S.sY) q0]
  have S2 : Side x (𝓿 ![p, q, w]) (𝓿 z) 2 3 := by
    refine side H hD T.jkx.rot T.kyx.rot.rot (.inl ?_) ?_
    · rw [tri_rot, tJKX]; cf; exact neg_pos.2 (mul_neg_of_pos_of_neg (sub_pos.2 S.sX) p0)
    · rw [tri_rot, tri_rot]
      have c : tri 𝓜 2 4 3 ![p, q, w] ≤ 0 := by rw [tKYX]; exact side0
      rcases c.lt_or_eq with c | c
      · exact .inl c
      · exact .inr ⟨c, by rw [tri_rot, tri_rot]; exact kz⟩
  have S3 : Side x (𝓿 ![p, q, w]) (𝓿 z) 3 1 := by
    refine side H hD T.jkx.rot.rot T.jxz (.inl ?_) (.inl ?_)
    · rw [tri_rot, tri_rot, tJKX]; cf; exact neg_pos.2 (mul_neg_of_pos_of_neg (sub_pos.2 S.sX) p0)
    · rw [tJXZ]; cf; linarith only [jxz]
  have S4 : Side x (𝓿 ![p, q, w]) (𝓿 z) 1 5 := by
    refine side H hD T.ijz.rot T.jxz.rot.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tIJZ]; cf; exact neg_pos.2 (mul_neg_of_pos_of_neg (sub_pos.2 S.sZ) w0)
    · rw [tri_rot, tri_rot, tJXZ]; cf; linarith only [jxz]
  have S5 : Side x (𝓿 ![p, q, w]) (𝓿 z) 5 0 := by
    refine side H hD T.ijz.rot.rot T.izy (.inl ?_) (.inl ?_)
    · rw [tri_rot, tri_rot, tIJZ]; cf; exact neg_pos.2 (mul_neg_of_pos_of_neg (sub_pos.2 S.sZ) w0)
    · rw [tIZY]; cf; linarith only [iyz]
  refine rim (v := 𝓿 z) (injective F) (ne_zero (r := ![p, q, w]) hD (by simpa using w0.ne)) 5 (by omega) (![0, 2, 3, 1, 5] : Fin 5 → Fin 7) (by decide : Function.Injective (![0, 2, 3, 1, 5] : Fin 5 → Fin 7))
    (fun i => ?_) (fun i j h1 h2 h3 p1 q1 p' q' => ?_)
  · revert i
    change ∀ i : Fin 5, _
    intro i; fin_cases i
    exacts [S1, S2, S3, S4, S5]
  · have KI' := lower KI
    have XK' := lower XK
    have peak : ∀ i : Fin 5, ⟪x ((![0, 2, 3, 1, 5] : Fin 5 → Fin 7) (i - 1)), 𝓿 ![p, q, w]⟫ ≤ ⟪x ((![0, 2, 3, 1, 5] : Fin 5 → Fin 7) i), 𝓿 ![p, q, w]⟫ →
        ⟪x ((![0, 2, 3, 1, 5] : Fin 5 → Fin 7) (i + 1)), 𝓿 ![p, q, w]⟫ ≤ ⟪x ((![0, 2, 3, 1, 5] : Fin 5 → Fin 7) i), 𝓿 ![p, q, w]⟫ → i = 2 ∨ i = 3 := by
      intro i u1 u2
      fin_cases i
      · change ⟪x 2, 𝓿 ![p, q, w]⟫ ≤ ⟪x 0, 𝓿 ![p, q, w]⟫ at u2
        exact absurd u2 (not_le.2 KI')
      · change ⟪x 3, 𝓿 ![p, q, w]⟫ ≤ ⟪x 2, 𝓿 ![p, q, w]⟫ at u2
        exact absurd u2 (not_le.2 XK')
      · exact .inl rfl
      · exact .inr rfl
      · change ⟪x 1, 𝓿 ![p, q, w]⟫ ≤ ⟪x 5, 𝓿 ![p, q, w]⟫ at u1
        change ⟪x 0, 𝓿 ![p, q, w]⟫ ≤ ⟪x 5, 𝓿 ![p, q, w]⟫ at u2
        rcases Z with Z | Z
        · exact absurd u2 (not_le.2 (lower Z))
        · exact absurd u1 (not_le.2 (lower Z))
    have fin : ∀ i j : Fin 5, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) → j ≠ i → j ≠ i + 1 → i ≠ j + 1 → False := by decide
    exact fin i j (peak i p1 q1) (peak j p' q') h1 h2 h3

/-! ## All orders -/

/-- An octahedron with one capped face, in the coordinates from the point `C`, with the indices in the order `i`, `j`, `k`. The base of the cap is
`x 0 x 1 x 2`, the opposite face is `x 3 x 4 x 5`, and `x 6` is the tip. The planes of the faces with two vertices of the base and one of the opposite face
meet at `C`, and `e p q` is the coordinate of the vertex `x (3 + p)` along `x q`. -/
structure Setting (x : Fin 7 → ℝ³) (C : ℝ³) (e : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (i j k : Fin 3) : Prop where
  normals : Normals x
  hij : i ≠ j
  hjk : j ≠ k
  hik : i ≠ k
  qi : ![x 3, x 4, x 5] i - C = e i j • (![x 0, x 1, x 2] j - C) + e i k • (![x 0, x 1, x 2] k - C)
  qj : ![x 3, x 4, x 5] j - C = e j i • (![x 0, x 1, x 2] i - C) + e j k • (![x 0, x 1, x 2] k - C)
  qk : ![x 3, x 4, x 5] k - C = e k i • (![x 0, x 1, x 2] i - C) + e k j • (![x 0, x 1, x 2] j - C)
  tip : x 6 - C = c i • (![x 0, x 1, x 2] i - C) + c j • (![x 0, x 1, x 2] j - C) + c k • (![x 0, x 1, x 2] k - C)
  ij : 0 < e i j
  ik : 0 < e i k
  ji : 0 < e j i
  jk : 0 < e j k
  ki : 0 < e k i
  kj : 0 < e k j
  rowi : 1 < e i j + e i k
  rowj : 1 < e j i + e j k
  rowk : 1 < e k i + e k j
  sum : c i + c j + c k < 1

variable {e : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} {i j k : Fin 3}

/-- The same solid with the new labels, in coordinates. -/
theorem canonical (W : Setting x C e c i j k) : ∃ y : Fin 7 → ℝ³,
    Finset.univ.image y = Finset.univ.image x ∧ Normals y ∧ Coord y C (M (e i j) (e i k) (e j i) (e j k) (e k i) (e k j) (c i) (c j) (c k)) ∧
    Rows (e i j) (e i k) (e j i) (e j k) (e k i) (e k j) (c i) (c j) (c k) ∧
    y 0 = ![x 0, x 1, x 2] i ∧ y 1 = ![x 0, x 1, x 2] j ∧ y 2 = ![x 0, x 1, x 2] k ∧
    y 3 = ![x 3, x 4, x 5] i ∧ y 4 = ![x 3, x 4, x 5] j ∧ y 5 = ![x 3, x 4, x 5] k ∧ y 6 = x 6 := by
  have hP : ∀ l, x (![0, 1, 2] l) = ![x 0, x 1, x 2] l := fun l => by fin_cases l <;> rfl
  have hQ : ∀ l, x (![3, 4, 5] l) = ![x 3, x 4, x 5] l := fun l => by fin_cases l <;> rfl
  have e0 : (x ∘ relabel i j k) 0 = ![x 0, x 1, x 2] i := hP i
  have e1 : (x ∘ relabel i j k) 1 = ![x 0, x 1, x 2] j := hP j
  have e2 : (x ∘ relabel i j k) 2 = ![x 0, x 1, x 2] k := hP k
  have e3 : (x ∘ relabel i j k) 3 = ![x 3, x 4, x 5] i := hQ i
  have e4 : (x ∘ relabel i j k) 4 = ![x 3, x 4, x 5] j := hQ j
  have e5 : (x ∘ relabel i j k) 5 = ![x 3, x 4, x 5] k := hQ k
  have e6 : (x ∘ relabel i j k) 6 = x 6 := rfl
  refine ⟨x ∘ relabel i j k, image_relabel W.hij W.hjk W.hik, normals_relabel W.normals W.hij W.hjk W.hik, fun o => ?_,
    ⟨W.ij, W.ik, W.ji, W.jk, W.ki, W.kj, W.rowi, W.rowj, W.rowk, W.sum⟩, e0, e1, e2, e3, e4, e5, e6⟩
  rw [e0, e1, e2]
  fin_cases o
  · refine (congrArg (· - C) e0).trans ?_; simp [vec, M]
  · refine (congrArg (· - C) e1).trans ?_; simp [vec, M]
  · refine (congrArg (· - C) e2).trans ?_; simp [vec, M]
  · refine ((congrArg (· - C) e3).trans W.qi).trans ?_; simp [vec, M]
  · refine ((congrArg (· - C) e4).trans W.qj).trans ?_; simp [vec, M]
  · refine ((congrArg (· - C) e5).trans W.qk).trans ?_; simp [vec, M]
  · refine ((congrArg (· - C) e6).trans W.tip).trans ?_; simp [vec, M]

open LargeCoordinates LargeEntryView

section
variable {x : Fin 7 → ℝ³} {C : ℝ³} {e : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} {i j k : Fin 3} {α β γ s t p q w : ℝ}

/-- **The view in the planes of the two faces at an apex edge that are furthest from each other.** `α`, `β`, `γ` are the numbers of the plane of the face
`Q Q Q`: this plane is `α x_i + β x_j + γ x_k = 1`. The view `u = α (P k - C) - γ (P i - C)` is parallel to it and to the face `C P i P k` (which contains
`Q j`), so both faces are edge-on. Suppose `α < γ` and that the tip is on the right side (`c k γ < (1 - c i - c j) α`). If `Q i` is higher than `P j`, which
is higher than the tip, and `Q j` or the tip is higher than `P i`, then the solid is locally Rupert. -/
theorem octahedronViewAlongBaseAndSideFaceLocally (W : Setting x C e c i j k) (big : e k j < e i j) (ci : 0 ≤ c i) (cj : 0 < c j)
    (h1 : β * e i j + γ * e i k = 1) (h2 : α * e j i + γ * e j k = 1) (h3 : α * e k i + β * e k j = 1) (α0 : 0 < α) (αγ : α < γ)
    (cap : c k * γ < (1 - c i - c j) * α) :
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := α • (P k - C) - γ • (P i - C)
    0 < ⟪u, Q i - P j⟫ → 0 < ⟪u, P j - x 6⟫ → (0 < ⟪u, Q j - P i⟫ ∨ 0 < ⟪u, x 6 - P i⟫) → IsLocallyRupert (Finset.univ.image x) := by
  intro P Q u XJ JT I
  obtain ⟨y, im, F, H, S, y0, y1, y2, y3, y4, y5, y6⟩ := canonical W
  rw [← im]
  have ev : vec (y 0 - C) (y 1 - C) (y 2 - C) ![-γ, 0, α] = u := by
    simp only [vec, y0, y1, y2, u, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
  refine orient F H S ![-γ, 0, α] (fun d => 0 < d 3 1 ∧ 0 < d 1 6 ∧ (0 < d 4 0 ∨ 0 < d 6 0)) ?_ ?_
  · simp only [ev]
    simp only [y0, y1, y3, y4, y6]; exact ⟨XJ, JT, I⟩
  · intro z D F' H' hD hz
    exact edge_on_both_pos F' H' S hD big ci cj h1 h2 h3 α0 αγ cap hz.1 hz.2.1 hz.2.2

/-- The same read backwards. -/
theorem octahedronViewAlongBaseAndSideFaceNotLocally (W : Setting x C e c i j k) (big : e k j < e i j) (ci : 0 ≤ c i) (cj : 0 < c j)
    (h1 : β * e i j + γ * e i k = 1) (h2 : α * e j i + γ * e j k = 1) (h3 : α * e k i + β * e k j = 1) (α0 : 0 < α) (αγ : α < γ)
    (cap : c k * γ < (1 - c i - c j) * α) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := α • (P k - C) - γ • (P i - C)
    ⟪u, Q i⟫ ≤ ⟪u, P j⟫ ∨ ⟪u, P j⟫ ≤ ⟪u, x 6⟫ ∨ (⟪u, Q j⟫ ≤ ⟪u, P i⟫ ∧ ⟪u, x 6⟫ ≤ ⟪u, P i⟫) := by
  intro P Q u
  by_contra con
  simp only [not_or, not_and_or, not_le] at con
  have d : ∀ {a b : ℝ³}, ⟪u, b⟫ < ⟪u, a⟫ → 0 < ⟪u, a - b⟫ := fun h => by rw [inner_sub_right]; exact sub_pos.2 h
  exact hN (octahedronViewAlongBaseAndSideFaceLocally W big ci cj h1 h2 h3 α0 αγ cap (d con.1) (d con.2.1) (con.2.2.imp d d))

/-- **A pentagon view parallel to the face `Q Q Q`, or seeing it from behind.** The view is `u = s (P i - C) + t (P j - C) + (P k - C)` with `s < 0` and
`t ≤ 0`. The six inequalities say which faces are seen: the outline is `P i, Q j, Q i, P j, x 6`. The face `C P i P k` is seen, or edge-on for `t = 0`.
The heights are as in `octahedronViewAlongBaseAndSideFaceLocally`. No entry has to be large. -/
theorem octahedronPentagonViewAlongBaseLocally (W : Setting x C e c i j k)
    (h1 : β * e i j + γ * e i k = 1) (h2 : α * e j i + γ * e j k = 1) (h3 : α * e k i + β * e k j = 1) (base : α * s + β * t + γ ≤ 0)
    (hs : s < 0) (ht : t ≤ 0) (ikt : c j * s + (1 - c i - c k) * t + c j < 0) (jkt : (1 - c j - c k) * s + c i * t + c i < 0)
    (ijt : 0 < c k * s + c k * t + (1 - c i - c j)) (kxy : 0 < e i j * (1 - e j k) * s + e j i * (1 - e i k) * t + e i j * e j i)
    (iyz : e j k * e k j * s + e j k * (1 - e k i) * t + e k j * (1 - e j i) < 0)
    (jxz : e i k * (1 - e k j) * s + e i k * e k i * t - e k i * (e i j - 1) < 0) :
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := s • (P i - C) + t • (P j - C) + (P k - C)
    0 < ⟪u, Q i - P j⟫ → 0 < ⟪u, P j - x 6⟫ → (0 < ⟪u, Q j - P i⟫ ∨ 0 < ⟪u, x 6 - P i⟫) → IsLocallyRupert (Finset.univ.image x) := by
  intro P Q u XJ JT I
  obtain ⟨y, im, F, H, S, y0, y1, y2, y3, y4, y5, y6⟩ := canonical W
  rw [← im]
  have ev : vec (y 0 - C) (y 1 - C) (y 2 - C) ![s, t, 1] = u := by
    simp only [vec, y0, y1, y2, u, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul]
  refine orient F H S ![s, t, 1] (fun d => 0 < d 3 1 ∧ 0 < d 1 6 ∧ (0 < d 4 0 ∨ 0 < d 6 0)) ?_ ?_
  · simp only [ev]
    simp only [y0, y1, y3, y4, y6]; exact ⟨XJ, JT, I⟩
  · intro z D F' H' hD hz
    exact across_base_pos F' H' S hD h1 h2 h3 base hs ht ikt jkt ijt kxy iyz jxz hz.1 hz.2.1 hz.2.2

/-- **A hexagon view parallel to the face `Q Q Q`, or seeing it from behind.** As in `octahedronPentagonViewAlongBaseLocally`, but `t > 0`, so that the
outline is `P i, P k, Q j, Q i, P j, x 6`. The heights increase from the tip to `P j`, `Q i`, `Q j`, and `P i` is lower than `P k` or than the tip. -/
theorem octahedronHexagonViewAlongBaseLocally (W : Setting x C e c i j k)
    (h1 : β * e i j + γ * e i k = 1) (h2 : α * e j i + γ * e j k = 1) (h3 : α * e k i + β * e k j = 1) (base : α * s + β * t + γ ≤ 0)
    (hs : s < 0) (ht : 0 < t) (ikt : c j * s + (1 - c i - c k) * t + c j < 0) (jkt : (1 - c j - c k) * s + c i * t + c i < 0)
    (ijt : 0 < c k * s + c k * t + (1 - c i - c j)) (kxy : 0 < e i j * (1 - e j k) * s + e j i * (1 - e i k) * t + e i j * e j i)
    (jxz : e i k * (1 - e k j) * s + e i k * e k i * t - e k i * (e i j - 1) < 0) :
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := s • (P i - C) + t • (P j - C) + (P k - C)
    0 < ⟪u, Q j - Q i⟫ → 0 < ⟪u, Q i - P j⟫ → 0 < ⟪u, P j - x 6⟫ → (0 < ⟪u, P k - P i⟫ ∨ 0 < ⟪u, x 6 - P i⟫) →
      IsLocallyRupert (Finset.univ.image x) := by
  intro P Q u YX XJ JT I
  obtain ⟨y, im, F, H, S, y0, y1, y2, y3, y4, y5, y6⟩ := canonical W
  rw [← im]
  have ev : vec (y 0 - C) (y 1 - C) (y 2 - C) ![s, t, 1] = u := by
    simp only [vec, y0, y1, y2, u, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul]
  refine orient F H S ![s, t, 1] (fun d => 0 < d 4 3 ∧ 0 < d 3 1 ∧ 0 < d 1 6 ∧ (0 < d 2 0 ∨ 0 < d 6 0)) ?_ ?_
  · simp only [ev]
    simp only [y0, y1, y2, y3, y4, y6]; exact ⟨YX, XJ, JT, I⟩
  · intro z D F' H' hD hz
    exact along_apex_edge_pos F' H' S hD h1 h2 h3 base hs ht ikt jkt ijt kxy jxz hz.1 hz.2.1 hz.2.2.1 hz.2.2.2

/-- **A pentagon view parallel to the face `C P i P j` that contains `Q k`, turned by a level pair of parallel sides.** The view is
`u = B (P j - C) - A (P i - C)` with the two numbers below, so that the side `Q j P k` is parallel to the side `x 6 P j` on the screen. Suppose that
the four inequalities of the cell hold, and that `P k` and the tip are lower than `Q j`, `Q k`, and `P k` lower than `P j`. Then the solid is
locally Rupert. No entry has to be large. -/
theorem octahedronViewWithParallelSidesLocally (W : Setting x C e c i j k) (q1 : e j k < 1) (ci : 0 ≤ c i) (cj : 0 < c j) (ck : 0 < c k)
    (h1 : β * e i j + γ * e i k = 1) (h2 : α * e j i + γ * e j k = 1) (h3 : α * e k i + β * e k j = 1) :
    let A := c k * e j i + (1 - e j k) * c i
    let B := (1 - e j k) * (1 - c j)
    A < B → (1 - e k i) * B < e k j * A → e i j * (1 - e j k) * A < e j i * (1 - e i k) * B → α * A < β * B →
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := B • (P j - C) - A • (P i - C)
    0 < ⟪u, Q j - P k⟫ → 0 < ⟪u, Q j - x 6⟫ → 0 < ⟪u, Q k - P k⟫ → 0 < ⟪u, Q k - x 6⟫ → 0 < ⟪u, P j - P k⟫ →
      IsLocallyRupert (Finset.univ.image x) := by
  intro A B AB iyz kxy xyz P Q u Yk Yt Zk Zt Jk
  have f1 := sub_pos.2 q1
  have B0 : 0 < B := mul_pos f1 (by linarith only [W.sum, ci, ck])
  have A0 : 0 < A := add_pos_of_pos_of_nonneg (mul_pos ck W.ji) (mul_nonneg f1.le ci)
  have Jt : 0 < ⟪u, P j - x 6⟫ := by
    have id : (1 - e j k) • (P j - x 6) = u + c k • (Q j - P k) := by
      have a : P j - x 6 = (P j - C) - (x 6 - C) := by abel
      have b : Q j - P k = (Q j - C) - (P k - C) := by abel
      rw [a, b]
      simp only [P, Q, u, A, B, W.tip, W.qj]
      module
    have u0 : u ≠ 0 := fun z => by rw [z, inner_zero_left] at Jk; exact lt_irrefl 0 Jk
    refine pos_of_mul_pos_right (a := 1 - e j k) ?_ f1.le
    rw [← real_inner_smul_right, id, inner_add_right, real_inner_smul_right]
    exact add_pos (real_inner_self_pos.2 u0) (mul_pos ck Yk)
  obtain ⟨y, im, F, H, S, y0, y1, y2, y3, y4, y5, y6⟩ := canonical W
  rw [← im]
  have ev : vec (y 0 - C) (y 1 - C) (y 2 - C) ![-A, B, 0] = u := by
    simp only [vec, y0, y1, y2, u, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
  refine orient F H S ![-A, B, 0] (fun d => 0 < d 4 2 ∧ 0 < d 4 6 ∧ 0 < d 5 2 ∧ 0 < d 5 6 ∧ 0 < d 1 2 ∧ 0 < d 1 6) ?_ ?_
  · simp only [ev]
    simp only [y1, y2, y4, y5, y6]; exact ⟨Yk, Yt, Zk, Zt, Jk, Jt⟩
  · intro z D F' H' hD ⟨a1, a2, a3, a4, a5, a6⟩
    set v := vec (z 0 - D) (z 1 - D) (z 2 - D) ![-A, B, 0] with hv
    have d : ∀ {p q : Fin 7}, 0 < ⟪v, z p - z q⟫ → ⟪v, z q⟫ < ⟪v, z p⟫ := fun h => by rwa [inner_sub_right, sub_pos] at h
    have lt : max ⟪v, z 2⟫ ⟪v, z 6⟫ < min (min ⟪v, z 4⟫ ⟪v, z 5⟫) ⟪v, z 1⟫ :=
      max_lt (lt_min (lt_min (d a1) (d a3)) (d a5)) (lt_min (lt_min (d a2) (d a4)) (d a6))
    obtain ⟨τ, t1, t2⟩ := exists_between lt
    have t2' := lt_min_iff.1 t2
    have t2'' := lt_min_iff.1 t2'.1
    exact parallel_sides_pos F' H' S hD q1 ci cj ck rfl rfl h1 h2 h3 AB iyz kxy xyz ((le_max_left _ _).trans_lt t1)
      ((le_max_right _ _).trans_lt t1) t2''.1 t2''.2 t2'.2

/-- With the two rows `P j ≥ Q k` and `P k ≥ tip` at this view, only two heights are left. -/
theorem octahedronViewWithParallelSidesNotLocally (W : Setting x C e c i j k) (q1 : e j k < 1) (ci : 0 ≤ c i) (cj : 0 < c j) (ck : 0 < c k)
    (h1 : β * e i j + γ * e i k = 1) (h2 : α * e j i + γ * e j k = 1) (h3 : α * e k i + β * e k j = 1) :
    let A := c k * e j i + (1 - e j k) * c i
    let B := (1 - e j k) * (1 - c j)
    A < B → (1 - e k i) * B < e k j * A → e i j * (1 - e j k) * A < e j i * (1 - e i k) * B → α * A < β * B →
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := B • (P j - C) - A • (P i - C)
    ⟪u, Q k⟫ ≤ ⟪u, P j⟫ → ⟪u, x 6⟫ ≤ ⟪u, P k⟫ → ¬ IsLocallyRupert (Finset.univ.image x) → ⟪u, Q k⟫ ≤ ⟪u, P k⟫ ∨ ⟪u, Q j⟫ ≤ ⟪u, P k⟫ := by
  intro A B AB iyz kxy xyz P Q u r1 r2 hN
  by_contra con
  simp only [not_or, not_le] at con
  have d : ∀ {a b : ℝ³}, ⟪u, b⟫ < ⟪u, a⟫ → 0 < ⟪u, a - b⟫ := fun h => by rw [inner_sub_right]; exact sub_pos.2 h
  exact hN (octahedronViewWithParallelSidesLocally W q1 ci cj ck h1 h2 h3 AB iyz kxy xyz (d con.2) (d (r2.trans_lt con.2)) (d con.1)
    (d (r2.trans_lt con.1)) (d (con.1.trans_le r1)))

/-- **A pentagon view parallel to the face `K X Y`, or seeing it from behind.** Here `K X Y` is the face `P k Q j Q i`. The view is
`u = p (P i - C) + q (P j - C) + w (P k - C)`, and the outline is `P i, P k, Q i, P j, Q k`. If the heights increase from `P i` to `P k` and `Q i`, and
`Q k` is lower than `P i` or than `P j`, then the solid is locally Rupert. No entry has to be large. -/
theorem octahedronPentagonViewAlongSideLocally (W : Setting x C e c i j k)
    (side0 : e i j * (1 - e j k) * p + e j i * (1 - e i k) * q + e i j * e j i * w ≤ 0) (p0 : p < 0) (q0 : 0 < q) (w0 : w < 0)
    (ikt : c j * p + (1 - c i - c k) * q + c j * w < 0) (iyz : e j k * e k j * p + e j k * (1 - e k i) * q + e k j * (1 - e j i) * w < 0)
    (jxz : e i k * (1 - e k j) * p + e i k * e k i * q - e k i * (e i j - 1) * w < 0) :
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := p • (P i - C) + q • (P j - C) + w • (P k - C)
    0 < ⟪u, P k - P i⟫ → 0 < ⟪u, Q i - P k⟫ → (0 < ⟪u, P i - Q k⟫ ∨ 0 < ⟪u, P j - Q k⟫) → IsLocallyRupert (Finset.univ.image x) := by
  intro P Q u KI XK Z
  obtain ⟨y, im, F, H, S, y0, y1, y2, y3, y4, y5, y6⟩ := canonical W
  rw [← im]
  have ev : vec (y 0 - C) (y 1 - C) (y 2 - C) ![p, q, w] = u := by
    simp only [vec, y0, y1, y2, u, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine orient F H S ![p, q, w] (fun d => 0 < d 2 0 ∧ 0 < d 3 2 ∧ (0 < d 0 5 ∨ 0 < d 1 5)) ?_ ?_
  · simp only [ev]
    simp only [y0, y1, y2, y3, y5]; exact ⟨KI, XK, Z⟩
  · intro z D F' H' hD hz
    exact in_side_plane_pos F' H' S hD side0 p0 q0 w0 ikt iyz jxz hz.1 hz.2.1 hz.2.2

end

/-! ## The statements -/

theorem sum_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∑ m, f m = f i + f j + f k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by revert hij hjk hik; revert i j k; decide
  rw [h, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, add_assoc]

/-- The setting of the statements is the setting of the proofs. -/
theorem setting {x : Fin 7 → ℝ³} {C : ℝ³} {q : Fin 3 → Fin 3 → ℝ} {d : Fin 3 → ℝ} (F : Normals x)
    (hQ : ∀ i, ![x 3, x 4, x 5] i - C = ∑ j, q i j • (![x 0, x 1, x 2] j - C)) (h0 : ∀ i, q i i = 0) (pos : ∀ i j, i ≠ j → 0 < q i j)
    (row : ∀ i, 1 < ∑ j, q i j) (ht : x 6 - C = ∑ j, d j • (![x 0, x 1, x 2] j - C)) (hd : ∑ j, d j < 1)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : Setting x C q d i j k := by
  have two : ∀ {a b c : Fin 3}, a ≠ b → b ≠ c → a ≠ c →
      ![x 3, x 4, x 5] a - C = q a b • (![x 0, x 1, x 2] b - C) + q a c • (![x 0, x 1, x 2] c - C) ∧ 1 < q a b + q a c := by
    intro a b c hab hbc hac
    constructor
    · rw [hQ a, sum_three _ hab hbc hac, h0 a, zero_smul, zero_add]
    · have := row a
      rwa [sum_three _ hab hbc hac, h0 a, zero_add] at this
  have qi := two hij hjk hik
  have qj := two hij.symm hik hjk
  have qk := two hik.symm hij hjk.symm
  exact ⟨F, hij, hjk, hik, qi.1, qj.1, qk.1, ht.trans (sum_three _ hij hjk hik), pos _ _ hij, pos _ _ hik, pos _ _ hij.symm, pos _ _ hjk,
    pos _ _ hik.symm, pos _ _ hjk.symm, qi.2, qj.2, qk.2, by rwa [sum_three _ hij hjk hik] at hd⟩

end FacePlaneViews

open FacePlaneViews LargeCoordinates LargeEntryView

theorem cappedOctahedronViewAlongTwoFacesLocally : CappedOctahedronViewAlongTwoFacesLocally := by
  intro x C q d F hQ h0 pos row ht hd i j k hij hjk hik α β γ h1 h2 h3 big ci cj α0 αγ cap
  exact octahedronViewAlongBaseAndSideFaceLocally (setting F hQ h0 pos row ht hd hij hjk hik) big ci cj h1 h2 h3 α0 αγ cap

theorem cappedOctahedronHeightsAtTheViewAlongTwoFaces : CappedOctahedronHeightsAtTheViewAlongTwoFaces := by
  intro x C q d F hQ h0 pos row ht hd i j k hij hjk hik α β γ h1 h2 h3 big ci cj α0 αγ cap P Q u hN
  exact octahedronViewAlongBaseAndSideFaceNotLocally (setting F hQ h0 pos row ht hd hij hjk hik) big ci cj h1 h2 h3 α0 αγ cap hN

theorem cappedOctahedronViewAlongTheOppositeFaceLocally : CappedOctahedronViewAlongTheOppositeFaceLocally := by
  intro x C q d F hQ h0 pos row ht hd i j k hij hjk hik α β γ s t h1 h2 h3 base hs ikt jkt ijt kxy jxz P Q u
  have W := setting F hQ h0 pos row ht hd hij hjk hik
  exact ⟨fun t0 iyz => octahedronPentagonViewAlongBaseLocally W h1 h2 h3 base hs t0 ikt jkt ijt kxy iyz jxz,
    fun t0 => octahedronHexagonViewAlongBaseLocally W h1 h2 h3 base hs t0 ikt jkt ijt kxy jxz⟩

theorem cappedOctahedronViewWithParallelSidesLocally : CappedOctahedronViewWithParallelSidesLocally := by
  intro x C q d F hQ h0 pos row ht hd i j k hij hjk hik α β γ h1 h2 h3 q1 ci cj ck
  exact octahedronViewWithParallelSidesLocally (setting F hQ h0 pos row ht hd hij hjk hik) q1 ci cj ck h1 h2 h3

theorem cappedOctahedronHeightsAtTheViewWithParallelSides : CappedOctahedronHeightsAtTheViewWithParallelSides := by
  intro x C q d F hQ h0 pos row ht hd i j k hij hjk hik α β γ h1 h2 h3 q1 ci cj ck
  exact octahedronViewWithParallelSidesNotLocally (setting F hQ h0 pos row ht hd hij hjk hik) q1 ci cj ck h1 h2 h3

theorem cappedOctahedronPentagonViewAlongASideFaceLocally : CappedOctahedronPentagonViewAlongASideFaceLocally := by
  intro x C q d F hQ h0 pos row ht hd i j k hij hjk hik a b w side0 a0 b0 w0 ikt iyz jxz
  exact octahedronPentagonViewAlongSideLocally (setting F hQ h0 pos row ht hd hij hjk hik) side0 a0 b0 w0 ikt iyz jxz

/-! ## Examples: the hypotheses can be met -/

namespace FacePlaneViews

/-- A linear image keeps the faces. -/
theorem normals_linear {y : Fin 7 → ℝ³} (F : Normals y) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : Normals fun o => L (y o) := fun s hs => by
  obtain ⟨N, hN⟩ := F s hs
  refine ⟨LinearMap.adjoint L.symm.toLinearMap N, fun a ha b => ?_⟩
  have key : ∀ o, ⟪LinearMap.adjoint L.symm.toLinearMap N, L (y o)⟫ = ⟪N, y o⟫ := fun o => by
    rw [LinearMap.adjoint_inner_left, LinearEquiv.coe_toLinearMap, L.symm_apply_apply]
  simp only [key]
  exact hN a ha b

/-- The linear map with the rows `r`. -/
noncomputable def rowsMap (r : Fin 3 → Fin 3 → ℝ) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun v := !₂[r 0 0 * v 0 + r 0 1 * v 1 + r 0 2 * v 2, r 1 0 * v 0 + r 1 1 * v 1 + r 1 2 * v 2, r 2 0 * v 0 + r 2 1 * v 1 + r 2 2 * v 2]
  map_add' v w := by ext t; fin_cases t <;> simp <;> ring
  map_smul' a v := by ext t; fin_cases t <;> simp <;> ring

/-- A linear image of the solid `ex` is an example of the setting, with the same numbers. -/
theorem ex_setting (L : ℝ³ →ₗ[ℝ] ℝ³) (inj : Function.Injective L) :
    Setting (fun o => L (ex o)) 0 exe ![1/8, 3/8, 1/8] 0 1 2 := by
  have n := normals_linear ex_normals (LinearEquiv.ofInjectiveEndo L inj)
  have h3 : ex 3 = (9/8 : ℝ) • ex 1 + (1/4 : ℝ) • ex 2 := by ext t; fin_cases t <;> norm_num [ex]
  have h4 : ex 4 = (7/8 : ℝ) • ex 0 + (3/4 : ℝ) • ex 2 := by ext t; fin_cases t <;> norm_num [ex]
  have h5 : ex 5 = (3/4 : ℝ) • ex 0 + (3/4 : ℝ) • ex 1 := by ext t; fin_cases t <;> norm_num [ex]
  have h6 : ex 6 = (1/8 : ℝ) • ex 0 + (3/8 : ℝ) • ex 1 + (1/8 : ℝ) • ex 2 := by ext t; fin_cases t <;> norm_num [ex]
  refine ⟨n, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [exe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
  · rw [h3, map_add, map_smul, map_smul]
  · rw [h4, map_add, map_smul, map_smul]
  · rw [h5, map_add, map_smul, map_smul]
  · rw [h6, map_add, map_add, map_smul, map_smul, map_smul]
  all_goals norm_num

theorem rowsMap_injective {r : Fin 3 → Fin 3 → ℝ} (h : ∀ a b c : ℝ, r 0 0 * a + r 0 1 * b + r 0 2 * c = 0 → r 1 0 * a + r 1 1 * b + r 1 2 * c = 0 →
    r 2 0 * a + r 2 1 * b + r 2 2 * c = 0 → a = 0 ∧ b = 0 ∧ c = 0) : Function.Injective (rowsMap r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have z : ∀ t, rowsMap r v t = 0 := fun t => by rw [hv]; rfl
  have z0 := z 0
  have z1 := z 1
  have z2 := z 2
  simp [rowsMap] at z0 z1 z2
  obtain ⟨a, b, c⟩ := h _ _ _ z0 z1 z2
  ext t; fin_cases t <;> assumption

/-- Heights and vectors of an example, in numbers. -/
local macro "num" : tactic => `(tactic| norm_num [rowsMap, ex, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])

/-- `octahedronViewAlongBaseAndSideFaceLocally` opens `ex`. -/
example : IsLocallyRupert (Finset.univ.image ex) := by
  have W := ex_setting LinearMap.id fun _ _ h => h
  refine octahedronViewAlongBaseAndSideFaceLocally (α := 10/17) (β := 38/51) (γ := 11/17) W ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl ?_)
  all_goals try simp only [exe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
  all_goals num

/-- The pentagon view along the base at the same view. -/
example : IsLocallyRupert (Finset.univ.image ex) := by
  have W := ex_setting LinearMap.id fun _ _ h => h
  refine octahedronPentagonViewAlongBaseLocally (α := 10/17) (β := 38/51) (γ := 11/17) (s := -11/10) (t := 0) W ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ (.inl ?_)
  all_goals try simp only [exe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
  all_goals num

/-- The hexagon view along the base, on a linear image of `ex`. -/
example : IsLocallyRupert (Finset.univ.image fun o => rowsMap ![![1, 0, 2], ![0, 5, -1], ![0, 1, 4]] (ex o)) := by
  have W := ex_setting (rowsMap ![![1, 0, 2], ![0, 5, -1], ![0, 1, 4]]) (rowsMap_injective fun a b c h0 h1 h2 => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩)
  refine octahedronHexagonViewAlongBaseLocally (α := 10/17) (β := 38/51) (γ := 11/17) (s := -2) (t := 1/5) W ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ (.inl ?_)
  all_goals try simp only [exe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
  all_goals num

/-- The view with parallel sides, on a linear image of `ex`. -/
example : IsLocallyRupert (Finset.univ.image fun o => rowsMap ![![10, 9, 0], ![0, 0, 1], ![1, 1, 0]] (ex o)) := by
  have W := ex_setting (rowsMap ![![10, 9, 0], ![0, 0, 1], ![1, 1, 0]]) (rowsMap_injective fun a b c h0 h1 h2 => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩)
  refine octahedronViewWithParallelSidesLocally (α := 10/17) (β := 38/51) (γ := 11/17) W ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [exe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
  all_goals num

/-- The pentagon view along a side face, on a linear image of `ex`. -/
example : IsLocallyRupert (Finset.univ.image fun o => rowsMap ![![1, 10, 0], ![0, 3, 2], ![-1, 1, 0]] (ex o)) := by
  have W := ex_setting (rowsMap ![![1, 10, 0], ![0, 3, 2], ![-1, 1, 0]]) (rowsMap_injective fun a b c h0 h1 h2 => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩)
  refine octahedronPentagonViewAlongSideLocally (p := -2) (q := 1/5) (w := -3/10) W ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ?_)
  all_goals try simp only [exe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
  all_goals num

end FacePlaneViews

end MinimalityExtra

/-- info: 'MinimalityExtra.cappedOctahedronViewAlongTwoFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronViewAlongTwoFacesLocally

/-- info: 'MinimalityExtra.cappedOctahedronHeightsAtTheViewAlongTwoFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronHeightsAtTheViewAlongTwoFaces

/-- info: 'MinimalityExtra.cappedOctahedronViewAlongTheOppositeFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronViewAlongTheOppositeFaceLocally

/-- info: 'MinimalityExtra.cappedOctahedronViewWithParallelSidesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronViewWithParallelSidesLocally

/-- info: 'MinimalityExtra.cappedOctahedronHeightsAtTheViewWithParallelSides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronHeightsAtTheViewWithParallelSides

/-- info: 'MinimalityExtra.cappedOctahedronPentagonViewAlongASideFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronPentagonViewAlongASideFaceLocally
