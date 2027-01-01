module

public import MinimalityExtra.LargeCoordinates
public import MinimalityExtra.Below

/-!
# One large entry: faces, outlines and rows in the frame of the common point

`x 0, x 1, x 2` are `C + I`, `C + J`, `C + K`, and `M a b d f g h l m n` are the coordinates of the seven vertices. All signs are signs of
`tri`, a polynomial in the coordinates, if `I`, `J`, `K` are positively oriented.

* `Tri x i j k`: the triangle `x i, x j, x k` is a face, counterclockwise from outside. `tri_of_normal`: from an outer normal and one sign.
* `side_of_tri`: a side of an outline, from the two faces next to it.
* `rowI`, `rowJ`, `rowK`, `rowHex`: the rows of the outlines `I J X K`, `I J K Y`, `K I Z X` and `T K Y Z X J`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra

namespace LargeEntryView

open TipPiercing LargeCoordinates

variable {x : Fin 7 → ℝ³} {i j k o : Fin 7} {u v w : ℝ³}

/-! ## Faces -/

/-- The triangle is a face, counterclockwise from outside. -/
def Tri (x : Fin 7 → ℝ³) (i j k : Fin 7) : Prop :=
  ∀ o, o ≠ i → o ≠ j → o ≠ k → det3 (x j - x i) (x k - x i) (x o - x i) < 0

theorem det3_inner (a b c : ℝ³) : det3 a b c = ⟪cross a b, c⟫ := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem Tri.rot (h : Tri x i j k) : Tri x j k i := fun o h1 h2 h3 => by
  have e : det3 (x k - x j) (x i - x j) (x o - x j) = det3 (x j - x i) (x k - x i) (x o - x i) := by
    simp only [det3, PiLp.sub_apply]; ring
  rw [e]; exact h o h3 h1 h2

theorem Tri.normal (h : Tri x i j k) : IsOuterNormal x {i, j, k} (cross (x j - x i) (x k - x i)) := by
  have e1 : det3 (x j - x i) (x k - x i) (x j - x i) = 0 := by simp only [det3]; ring
  have e2 : det3 (x j - x i) (x k - x i) (x k - x i) = 0 := by simp only [det3]; ring
  rw [det3_inner, inner_sub_right, sub_eq_zero] at e1 e2
  have same : ∀ o ∈ ({i, j, k} : Finset (Fin 7)), ⟪cross (x j - x i) (x k - x i), x o⟫ = ⟪cross (x j - x i) (x k - x i), x i⟫ := by
    intro o ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl
    exacts [rfl, e1, e2]
  intro a ha b
  rw [same a ha]
  refine ⟨fun hb => same b hb, fun hb => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have := h b hb.1 hb.2.1 hb.2.2
  rwa [det3_inner, inner_sub_right, sub_neg] at this

/-- An outer normal and one sign give the face with its orientation. -/
theorem tri_of_normal {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hs : ∀ o ∈ s, o = i ∨ o = j ∨ o = k)
    (o : Fin 7) (ho : o ∉ s) (sign : det3 (x j - x i) (x k - x i) (x o - x i) < 0) : Tri x i j k := by
  intro b h1 h2 h3
  have hb : b ∉ s := fun c => by rcases hs b c with r | r | r <;> contradiction
  have e1 := inner_eq h hi hj
  have e2 := inner_eq h hi hk
  have no := inner_lt h hi ho
  have nb := inner_lt h hi hb
  have c := congrArg (⟪m, ·⟫) (LargeCoordinates.cramer (x j - x i) (x k - x i) (x o - x i) (x b - x i))
  simp only [inner_add_right, real_inner_smul_right, e1, e2, mul_zero, zero_add] at c
  by_contra hn
  have h4 := mul_pos_of_neg_of_neg sign nb
  have h5 := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hn) no.le
  linarith only [h4, h5, c]

/-- A side of the outline: the face `i j k` is visible, and the face `j i o` is hidden. -/
theorem side_of_tri (h1 : Tri x i j k) (h2 : Tri x j i o) (d : ({i, j, k} : Finset (Fin 7)) ∩ {j, i, o} = {i, j})
    (ho : o ≠ i ∧ o ≠ j ∧ o ≠ k)
    (F : 0 < det3 (x j - x i) (x k - x i) u ∨ det3 (x j - x i) (x k - x i) u = 0 ∧ 0 < det3 (x j - x i) (x k - x i) v)
    (G : det3 (x i - x j) (x o - x j) u < 0 ∨ det3 (x i - x j) (x o - x j) u = 0 ∧ det3 (x i - x j) (x o - x j) v < 0) : Side x u v i j := by
  refine ⟨_, _, _, _, h1.normal, h2.normal, d, ?_, by simpa only [det3_inner] using F, by simpa only [det3_inner] using G⟩
  have n := h1 o ho.1 ho.2.1 ho.2.2
  have e : det3 (cross (x j - x i) (x k - x i)) (cross (x i - x j) (x o - x j)) (x j - x i) =
      -det3 (x j - x i) (x k - x i) (x o - x i) * ((x j 0 - x i 0) ^ 2 + (x j 1 - x i 1) ^ 2 + (x j 2 - x i 2) ^ 2) := by
    simp [det3, cross]; ring
  rw [e]
  refine mul_pos (neg_pos.2 n) ((by positivity : (0 : ℝ) ≤ _).lt_of_ne fun z => n.ne ?_)
  have z0 : x j 0 - x i 0 = 0 := by nlinarith only [z, sq_nonneg (x j 0 - x i 0), sq_nonneg (x j 1 - x i 1), sq_nonneg (x j 2 - x i 2)]
  have z1 : x j 1 - x i 1 = 0 := by nlinarith only [z, sq_nonneg (x j 0 - x i 0), sq_nonneg (x j 1 - x i 1), sq_nonneg (x j 2 - x i 2)]
  have z2 : x j 2 - x i 2 = 0 := by nlinarith only [z, sq_nonneg (x j 0 - x i 0), sq_nonneg (x j 1 - x i 1), sq_nonneg (x j 2 - x i 2)]
  simp only [det3, PiLp.sub_apply, z0, z1, z2]; ring

/-! ## Coordinates -/

/-- The coordinates of the seven vertices. -/
def M (a b d f g h l m n : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, a, b], ![d, 0, f], ![g, h, 0], ![l, m, n]]

/-- The determinant of `x j - x i`, `x k - x i` and a third vector, in coordinates. -/
def tri (N : Fin 7 → Fin 3 → ℝ) (i j k : Fin 7) (u : Fin 3 → ℝ) : ℝ :=
  ((N j 1 - N i 1) * (N k 2 - N i 2) - (N j 2 - N i 2) * (N k 1 - N i 1)) * u 0 +
  ((N j 2 - N i 2) * (N k 0 - N i 0) - (N j 0 - N i 0) * (N k 2 - N i 2)) * u 1 +
  ((N j 0 - N i 0) * (N k 1 - N i 1) - (N j 1 - N i 1) * (N k 0 - N i 0)) * u 2

/-- The vector with the coordinates `u`. -/
def vec (I J K : ℝ³) (u : Fin 3 → ℝ) : ℝ³ := u 0 • I + u 1 • J + u 2 • K

section coordinates
variable {C : ℝ³} {N : Fin 7 → Fin 3 → ℝ} {r s z : Fin 3 → ℝ}

/-- The seven vertices have the coordinates `N` from `C`, with the basis `x 0 - C`, `x 1 - C`, `x 2 - C`. -/
def Coord (x : Fin 7 → ℝ³) (C : ℝ³) (N : Fin 7 → Fin 3 → ℝ) : Prop :=
  ∀ i, x i - C = vec (x 0 - C) (x 1 - C) (x 2 - C) (N i)

theorem Coord.sub (H : Coord x C N) (i j : Fin 7) : x j - x i = vec (x 0 - C) (x 1 - C) (x 2 - C) fun t => N j t - N i t := by
  rw [← sub_sub_sub_cancel_right (x j) (x i) C, H j, H i]
  simp only [vec]; module

theorem Coord.det (H : Coord x C N) (i j k : Fin 7) (u : Fin 3 → ℝ) :
    det3 (x j - x i) (x k - x i) (vec (x 0 - C) (x 1 - C) (x 2 - C) u) = tri N i j k u * det3 (x 0 - C) (x 1 - C) (x 2 - C) := by
  rw [H.sub i j, H.sub i k]
  simp only [vec, det_lin, tri]; ring

theorem Coord.turn (H : Coord x C N) (i j k : Fin 7) (u : Fin 3 → ℝ) :
    det3 (x j - x i) (x k - x j) (vec (x 0 - C) (x 1 - C) (x 2 - C) u) = tri N i j k u * det3 (x 0 - C) (x 1 - C) (x 2 - C) := by
  rw [← H.det]; simp only [det3, PiLp.sub_apply]; ring

/-- A side of the outline, with the signs in coordinates. -/
theorem side (H : Coord x C N) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (h1 : Tri x i j k) (h2 : Tri x j i o)
    (F : 0 < tri N i j k r ∨ tri N i j k r = 0 ∧ 0 < tri N i j k s) (G : tri N j i o r < 0 ∨ tri N j i o r = 0 ∧ tri N j i o s < 0)
    (d : ({i, j, k} : Finset (Fin 7)) ∩ {j, i, o} = {i, j} := by decide) (ho : o ≠ i ∧ o ≠ j ∧ o ≠ k := by decide) :
    Side x (vec (x 0 - C) (x 1 - C) (x 2 - C) r) (vec (x 0 - C) (x 1 - C) (x 2 - C) s) i j := by
  refine side_of_tri h1 h2 d ho ?_ ?_ <;> rw [H.det, H.det]
  · exact F.imp (fun h => mul_pos h hD) fun h => ⟨by rw [h.1, zero_mul], mul_pos h.2 hD⟩
  · exact G.imp (fun h => mul_neg_of_neg_of_pos h hD) fun h => ⟨by rw [h.1, zero_mul], mul_neg_of_neg_of_pos h.2 hD⟩

/-- The same for a closed cell with an inner view `s`. -/
theorem side_le (H : Coord x C N) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (h1 : Tri x i j k) (h2 : Tri x j i o)
    (F : 0 ≤ tri N i j k r) (F' : 0 < tri N i j k s) (G : tri N j i o r ≤ 0) (G' : tri N j i o s < 0)
    (d : ({i, j, k} : Finset (Fin 7)) ∩ {j, i, o} = {i, j} := by decide) (ho : o ≠ i ∧ o ≠ j ∧ o ≠ k := by decide) :
    Side x (vec (x 0 - C) (x 1 - C) (x 2 - C) r) (vec (x 0 - C) (x 1 - C) (x 2 - C) s) i j :=
  side H hD h1 h2 (F.lt_or_eq.imp id fun h => ⟨h.symm, F'⟩) (G.lt_or_eq.imp id fun h => ⟨h, G'⟩) d ho

theorem turn_ge (H : Coord x C N) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (h : 0 ≤ tri N i j k z) :
    0 ≤ det3 (x j - x i) (x k - x j) (vec (x 0 - C) (x 1 - C) (x 2 - C) z) := by
  rw [H.turn]; exact mul_nonneg h hD.le

end coordinates

/-! ## The ten faces in coordinates -/

section table
variable {a b d f g h l m n : ℝ} (r : Fin 3 → ℝ)

local notation "𝓜" => M a b d f g h l m n

theorem tri_rot (N : Fin 7 → Fin 3 → ℝ) (i j k : Fin 7) : tri N j k i r = tri N i j k r := by unfold tri; ring

theorem tIJT : tri 𝓜 1 0 6 r = -(n * r 0 + n * r 1 + (1 - l - m) * r 2) := by simp [tri, M]; ring
theorem tJKT : tri 𝓜 2 1 6 r = -((1 - m - n) * r 0 + l * r 1 + l * r 2) := by simp [tri, M]; ring
theorem tKIT : tri 𝓜 0 2 6 r = -(m * r 0 + (1 - l - n) * r 1 + m * r 2) := by simp [tri, M]; ring
theorem tJKX : tri 𝓜 1 2 3 r = -((a + b - 1) * r 0) := by simp [tri, M]; ring
theorem tKIY : tri 𝓜 2 0 4 r = -((d + f - 1) * r 1) := by simp [tri, M]; ring
theorem tIJZ : tri 𝓜 0 1 5 r = -((g + h - 1) * r 2) := by simp [tri, M]; ring
theorem tIZY : tri 𝓜 0 5 4 r = f * h * r 0 + f * (1 - g) * r 1 + h * (1 - d) * r 2 := by simp [tri, M]; ring
theorem tJXZ : tri 𝓜 1 3 5 r = b * (1 - h) * r 0 + b * g * r 1 - g * (a - 1) * r 2 := by simp [tri, M]; ring
theorem tKYX : tri 𝓜 2 4 3 r = a * (1 - f) * r 0 + d * (1 - b) * r 1 + a * d * r 2 := by simp [tri, M]; ring
theorem tXYZ : tri 𝓜 3 4 5 r = (f * a + b * h - f * h) * r 0 + (f * g + b * d - b * g) * r 1 + (d * h + a * g - d * a) * r 2 := by
  simp [tri, M]; ring

/-- The ten faces. -/
structure Faces (x : Fin 7 → ℝ³) : Prop where
  ijt : Tri x 1 0 6
  jkt : Tri x 2 1 6
  kit : Tri x 0 2 6
  jkx : Tri x 1 2 3
  kiy : Tri x 2 0 4
  ijz : Tri x 0 1 5
  izy : Tri x 0 5 4
  jxz : Tri x 1 3 5
  kyx : Tri x 2 4 3
  xyz : Tri x 3 4 5

/-- The numbers of the shape. -/
structure Shape (a b d f g h l m n : ℝ) : Prop where
  a1 : 1 ≤ a
  b0 : 0 < b
  b1 : b < 1
  d0 : 0 < d
  d1 : d < 1
  f0 : 0 < f
  f1 : f < 1
  g0 : 0 < g
  g1 : g < 1
  h0 : 0 < h
  h1 : h < 1
  l0 : 0 < l
  m0 : 0 < m
  n0 : 0 < n
  sum : l + m + n < 1
  sY : 1 < d + f
  sZ : 1 < g + h

/-- The closed cell of the views with the outline `K I Z X`. -/
structure Cell (a b d f g h l m n : ℝ) (r : Fin 3 → ℝ) : Prop where
  kit : 0 ≤ m * r 0 + (1 - l - n) * r 1 + m * r 2
  kiy : r 1 ≤ 0
  izy : 0 ≤ f * h * r 0 + f * (1 - g) * r 1 + h * (1 - d) * r 2
  ijz : 0 ≤ r 2
  xyz : 0 ≤ (f * a + b * h - f * h) * r 0 + (f * g + b * d - b * g) * r 1 + (d * h + a * g - d * a) * r 2
  jxz : b * (1 - h) * r 0 + b * g * r 1 - g * (a - 1) * r 2 ≤ 0
  kyx : 0 ≤ a * (1 - f) * r 0 + d * (1 - b) * r 1 + a * d * r 2
  jkx : 0 ≤ r 0

/-- The open cell. -/
structure Inner (a b d f g h l m n : ℝ) (r : Fin 3 → ℝ) : Prop where
  kit : 0 < m * r 0 + (1 - l - n) * r 1 + m * r 2
  kiy : r 1 < 0
  izy : 0 < f * h * r 0 + f * (1 - g) * r 1 + h * (1 - d) * r 2
  ijz : 0 < r 2
  xyz : 0 < (f * a + b * h - f * h) * r 0 + (f * g + b * d - b * g) * r 1 + (d * h + a * g - d * a) * r 2
  jxz : b * (1 - h) * r 0 + b * g * r 1 - g * (a - 1) * r 2 < 0
  kyx : 0 < a * (1 - f) * r 0 + d * (1 - b) * r 1 + a * d * r 2
  jkx : 0 < r 0

end table

theorem Inner.cell {a b d f g h l m n : ℝ} {r : Fin 3 → ℝ} (S : Inner a b d f g h l m n r) : Cell a b d f g h l m n r :=
  ⟨S.kit.le, S.kiy.le, S.izy.le, S.ijz.le, S.xyz.le, S.jxz.le, S.kyx.le, S.jkx.le⟩

/-! ## The rows -/

/-- Entries of explicit vectors. -/
local macro "cf" : tactic => `(tactic| simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])

section rows
variable {a b d f g h l m n : ℝ} {C : ℝ³} {r s z : Fin 3 → ℝ}

local notation "𝓜" => M a b d f g h l m n
local notation "𝓿" => vec (x 0 - C) (x 1 - C) (x 2 - C)

/-- The row of the outline `K I Z X`. -/
theorem rowK (H : Coord x C 𝓜) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (T : Faces x) (S : Shape a b d f g h l m n)
    (c : Cell a b d f g h l m n r) (c' : Inner a b d f g h l m n s)
    (t1 : 0 ≤ tri 𝓜 2 0 5 z) (t2 : 0 ≤ tri 𝓜 0 5 3 z) (t3 : 0 ≤ tri 𝓜 5 3 2 z) (t4 : 0 ≤ tri 𝓜 3 2 0 z)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : 0 ≤ ⟪𝓿 r, 𝓿 z⟫ := by
  have sY := sub_pos.2 S.sY
  have sZ := sub_pos.2 S.sZ
  have sX : 0 < a + b - 1 := by linarith only [S.a1, S.b0]
  refine row4 (v := 𝓿 s) (i := 2) (j := 0) (k := 5) (l := 3) (by decide) (side_le H hD T.kiy T.kit ?_ ?_ ?_ ?_)
    (side_le H hD T.izy T.ijz.rot.rot ?_ ?_ ?_ ?_) (side_le H hD T.xyz.rot.rot T.jxz.rot ?_ ?_ ?_ ?_)
    (side_le H hD T.kyx.rot.rot T.jkx.rot ?_ ?_ ?_ ?_) (turn_ge H hD t1) (turn_ge H hD t2) (turn_ge H hD t3) (turn_ge H hD t4) hN
  · rw [tKIY]; linarith only [mul_nonneg sY.le (neg_nonneg.2 c.kiy)]
  · rw [tKIY]; linarith only [mul_pos sY (neg_pos.2 c'.kiy)]
  · rw [tKIT]; exact neg_nonpos.2 c.kit
  · rw [tKIT]; exact neg_neg_iff_pos.2 c'.kit
  · rw [tIZY]; exact c.izy
  · rw [tIZY]; exact c'.izy
  · rw [tri_rot, tri_rot, tIJZ]; exact neg_nonpos.2 (mul_nonneg sZ.le c.ijz |>.trans_eq (by ring))
  · rw [tri_rot, tri_rot, tIJZ]; exact neg_neg_iff_pos.2 (mul_pos sZ c'.ijz)
  · rw [tri_rot, tri_rot, tXYZ]; exact c.xyz
  · rw [tri_rot, tri_rot, tXYZ]; exact c'.xyz
  · rw [tri_rot, tJXZ]; exact c.jxz
  · rw [tri_rot, tJXZ]; exact c'.jxz
  · rw [tri_rot, tri_rot, tKYX]; exact c.kyx
  · rw [tri_rot, tri_rot, tKYX]; exact c'.kyx
  · rw [tri_rot, tJKX]; exact neg_nonpos.2 (mul_nonneg sX.le c.jkx)
  · rw [tri_rot, tJKX]; exact neg_neg_iff_pos.2 (mul_pos sX c'.jkx)

/-- The view `I`, tilted away from `J` and `K`. -/
theorem rowI (H : Coord x C 𝓜) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (T : Faces x) (S : Shape a b d f g h l m n) {t η : ℝ}
    (t0 : 0 ≤ t) (tη : t ≤ η) (η0 : 0 < η) (c1 : η * (n + (1 - l - m)) < n) (c2 : η * (b * g) < b * (1 - h))
    (c3 : η * (d * (1 - b) + a * d) < a * (1 - f)) (c4 : η * ((1 - l - n) + m) < m)
    (t1 : 0 ≤ tri 𝓜 0 1 3 z) (t2 : 0 ≤ tri 𝓜 1 3 2 z) (t3 : 0 ≤ tri 𝓜 3 2 0 z) (t4 : 0 ≤ tri 𝓜 2 0 1 z)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : 0 ≤ ⟪𝓿 ![1, -t, -t], 𝓿 z⟫ := by
  have sY := sub_pos.2 S.sY
  have sZ := sub_pos.2 S.sZ
  have sX : 0 < a + b - 1 := by linarith only [S.a1, S.b0]
  have a0 := one_pos.trans_le S.a1
  have q1 : 0 < n + (1 - l - m) := by linarith only [S.sum, S.n0, S.n0]
  have q2 := mul_pos S.b0 S.g0
  have q3 : 0 < d * (1 - b) + a * d := add_pos (mul_pos S.d0 (sub_pos.2 S.b1)) (mul_pos a0 S.d0)
  have q4 : 0 < (1 - l - n) + m := by linarith only [S.sum, S.m0]
  have q5 := mul_nonneg S.g0.le (sub_nonneg.2 S.a1)
  have w1 := mul_le_mul_of_nonneg_right tη q1.le
  have w2 := mul_le_mul_of_nonneg_right tη q2.le
  have w3 := mul_le_mul_of_nonneg_right tη q3.le
  have w4 := mul_le_mul_of_nonneg_right tη q4.le
  refine row4 (v := 𝓿 ![1, -η, -η]) (i := 0) (j := 1) (k := 3) (l := 2) (by decide) (side_le H hD T.ijz T.ijt ?_ ?_ ?_ ?_)
    (side_le H hD T.jxz T.jkx.rot.rot ?_ ?_ ?_ ?_) (side_le H hD T.kyx.rot.rot T.jkx.rot ?_ ?_ ?_ ?_)
    (side_le H hD T.kiy T.kit ?_ ?_ ?_ ?_) (turn_ge H hD t1) (turn_ge H hD t2) (turn_ge H hD t3) (turn_ge H hD t4) hN
  · rw [tIJZ]; cf; linarith only [mul_nonneg sZ.le t0]
  · rw [tIJZ]; cf; linarith only [mul_pos sZ η0]
  · rw [tIJT]; cf; linarith only [w1, c1]
  · rw [tIJT]; cf; linarith only [c1]
  · rw [tJXZ]; cf; linarith only [w2, c2, mul_nonneg q5 t0]
  · rw [tJXZ]; cf; linarith only [c2, mul_nonneg q5 η0.le]
  · rw [tri_rot, tri_rot, tJKX]; cf; linarith only [sX]
  · rw [tri_rot, tri_rot, tJKX]; cf; linarith only [sX]
  · rw [tri_rot, tri_rot, tKYX]; cf; linarith only [w3, c3]
  · rw [tri_rot, tri_rot, tKYX]; cf; linarith only [c3]
  · rw [tri_rot, tJKX]; cf; linarith only [sX]
  · rw [tri_rot, tJKX]; cf; linarith only [sX]
  · rw [tKIY]; cf; linarith only [mul_nonneg sY.le t0]
  · rw [tKIY]; cf; linarith only [mul_pos sY η0]
  · rw [tKIT]; cf; linarith only [w4, c4]
  · rw [tKIT]; cf; linarith only [c4]

/-- The view `J`. -/
theorem rowJ (H : Coord x C 𝓜) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (T : Faces x) (S : Shape a b d f g h l m n) {η : ℝ}
    (η0 : 0 < η) (c1 : η * (n + (1 - l - m)) < n) (c2 : η * ((1 - m - n) + l) < l)
    (c3 : η * (a * (1 - f) + a * d) < d * (1 - b)) (c4 : η * (f * h + h * (1 - d)) < f * (1 - g))
    (t1 : 0 ≤ tri 𝓜 0 1 2 z) (t2 : 0 ≤ tri 𝓜 1 2 4 z) (t3 : 0 ≤ tri 𝓜 2 4 0 z) (t4 : 0 ≤ tri 𝓜 4 0 1 z)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : 0 ≤ ⟪𝓿 ![0, 1, 0], 𝓿 z⟫ := by
  have sY := sub_pos.2 S.sY
  have sZ := sub_pos.2 S.sZ
  have sX : 0 < a + b - 1 := by linarith only [S.a1, S.b0]
  refine row4 (v := 𝓿 ![-η, 1, -η]) (i := 0) (j := 1) (k := 2) (l := 4) (by decide) (side_le H hD T.ijz T.ijt ?_ ?_ ?_ ?_)
    (side_le H hD T.jkx T.jkt ?_ ?_ ?_ ?_) (side_le H hD T.kyx T.kiy.rot.rot ?_ ?_ ?_ ?_)
    (side_le H hD T.izy.rot.rot T.kiy.rot ?_ ?_ ?_ ?_) (turn_ge H hD t1) (turn_ge H hD t2) (turn_ge H hD t3) (turn_ge H hD t4) hN
  · rw [tIJZ]; cf; linarith only
  · rw [tIJZ]; cf; linarith only [mul_pos sZ η0]
  · rw [tIJT]; cf; linarith only [S.n0]
  · rw [tIJT]; cf; linarith only [c1]
  · rw [tJKX]; cf; linarith only
  · rw [tJKX]; cf; linarith only [mul_pos sX η0]
  · rw [tJKT]; cf; linarith only [S.l0]
  · rw [tJKT]; cf; linarith only [c2]
  · rw [tKYX]; cf; linarith only [mul_pos S.d0 (sub_pos.2 S.b1)]
  · rw [tKYX]; cf; linarith only [c3]
  · rw [tri_rot, tri_rot, tKIY]; cf; linarith only [sY]
  · rw [tri_rot, tri_rot, tKIY]; cf; linarith only [sY]
  · rw [tri_rot, tri_rot, tIZY]; cf; linarith only [mul_pos S.f0 (sub_pos.2 S.g1)]
  · rw [tri_rot, tri_rot, tIZY]; cf; linarith only [c4]
  · rw [tri_rot, tKIY]; cf; linarith only [sY]
  · rw [tri_rot, tKIY]; cf; linarith only [sY]

/-- The signs of the view `p K - A I` at the end of the line, and the six sides of its outline. -/
theorem hexagon (H : Coord x C 𝓜) (hD : 0 < det3 (x 0 - C) (x 1 - C) (x 2 - C)) (T : Faces x) (S : Shape a b d f g h l m n) {A p : ℝ}
    (A0 : 0 < A) (E1 : A < p) (E2 : l * p < (1 - m - n) * A) (E3 : p * (1 - d) < A * f)
    (E4 : (f * a + b * h - f * h) * A < (d * h + a * g - d * a) * p) (i : Fin 6) :
    Side x (𝓿 ![-A, 0, p]) (𝓿 ![l, m, n - 1]) ((![6, 2, 4, 5, 3, 1] : Fin 6 → Fin 7) i) ((![6, 2, 4, 5, 3, 1] : Fin 6 → Fin 7) (i + 1)) := by
  have p0 := A0.trans E1
  have a0 := one_pos.trans_le S.a1
  have sX : 0 < a + b - 1 := by linarith only [S.a1, S.b0]
  have e1 : 0 < a * (d * p - A * (1 - f)) := by
    refine mul_pos a0 ?_
    have h1 := mul_pos (sub_pos.2 E1) S.d0
    have h2 := mul_pos A0 (sub_pos.2 S.sY)
    linarith only [h1, h2]
  have e2 := mul_pos S.h0 (sub_pos.2 E3)
  have e3 : 0 < A * (b * (1 - h)) + g * (a - 1) * p :=
    add_pos_of_pos_of_nonneg (mul_pos A0 (mul_pos S.b0 (sub_pos.2 S.h1))) (mul_nonneg (mul_nonneg S.g0.le (sub_nonneg.2 S.a1)) p0.le)
  have e4 : 0 < (1 - l - m) * p - n * A := by
    have h1 := mul_pos (sub_pos.2 S.sum) p0
    have h2 := mul_pos S.n0 (sub_pos.2 E1)
    linarith only [h1, h2]
  have s1 : Side x (𝓿 ![-A, 0, p]) (𝓿 ![l, m, n - 1]) 6 2 := by
    refine side H hD T.jkt.rot.rot T.kit.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tri_rot, tJKT]; cf; linarith only [E2]
    · rw [tri_rot, tKIT]; cf; linarith only [mul_pos S.m0 (sub_pos.2 E1)]
  have s2 : Side x (𝓿 ![-A, 0, p]) (𝓿 ![l, m, n - 1]) 2 4 := by
    refine side H hD T.kyx T.kiy.rot.rot (.inl ?_) (.inr ⟨?_, ?_⟩)
    · rw [tKYX]; cf; linarith only [e1]
    · rw [tri_rot, tri_rot, tKIY]; cf; ring
    · rw [tri_rot, tri_rot, tKIY]; cf; linarith only [mul_pos (sub_pos.2 S.sY) S.m0]
  have s3 : Side x (𝓿 ![-A, 0, p]) (𝓿 ![l, m, n - 1]) 4 5 := by
    refine side H hD T.xyz.rot T.izy.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tXYZ]; cf; linarith only [E4]
    · rw [tri_rot, tIZY]; cf; linarith only [e2]
  have s4 : Side x (𝓿 ![-A, 0, p]) (𝓿 ![l, m, n - 1]) 5 3 := by
    refine side H hD T.xyz.rot.rot T.jxz.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tri_rot, tXYZ]; cf; linarith only [E4]
    · rw [tri_rot, tJXZ]; cf; linarith only [e3]
  have s5 : Side x (𝓿 ![-A, 0, p]) (𝓿 ![l, m, n - 1]) 3 1 := by
    refine side H hD T.jkx.rot.rot T.jxz (.inl ?_) (.inl ?_)
    · rw [tri_rot, tri_rot, tJKX]; cf; linarith only [mul_pos sX A0]
    · rw [tJXZ]; cf; linarith only [e3]
  have s6 : Side x (𝓿 ![-A, 0, p]) (𝓿 ![l, m, n - 1]) 1 6 := by
    refine side H hD T.jkt.rot T.ijt.rot.rot (.inl ?_) (.inl ?_)
    · rw [tri_rot, tJKT]; cf; linarith only [E2]
    · rw [tri_rot, tri_rot, tIJT]; cf; linarith only [e4]
  fin_cases i
  exacts [s1, s2, s3, s4, s5, s6]

end rows

end LargeEntryView

end MinimalityExtra
