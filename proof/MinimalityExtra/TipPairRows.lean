module

public import MinimalityExtra.TwoRowSameRow

/-!
# Six vertices and a tip: two opposing rows at the tip

The notation is that of `MinimalityExtra/TwoRowFaces.lean`: the origin is the common point of the three planes `J K X`, `I K Y`, `I J Z`, where
`I, J, K = P 0, P 1, P 2` are a basis, `X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c₁ I + c₂ J + c₃ K`. The points are
numbered `I, J, K, X, Y, Z, T` from `0` to `6`. Here `a ≥ 1`, `u ≥ 1`, `b < 1`, `p < 1`, and there is no upper bound for `v` and `q`
(`TwoLarge`).

* `Face` and `side_of_faces`: a side of an outline from the signs of the two faces at it.
* `tip_rows`: the view `I - y J` with the outline `I`, `T`, `K`, `X`, `Z` and the vector `K - T - λ J`, and the view `I - x J - z K` with the
  outline `J`, `T`, `K`, `X` and the vector `T - K`. The terms with `I · I` cancel in the sum of these two rows.
* `row_K`, `row_K'`: the view `K - w J` with the outline `I`, `K`, `X`, `Z`, and the vector `I - K`, or `s I - J` for `w = 0`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoRowStar

open MinimalityExtra.TiePair

variable {N : Nums} {P : Fin 3 → ℝ³}

/-- The determinant of a side, as a polynomial. -/
local macro "sidecalc" : tactic => `(tactic| (simp only [cdet, Nums.e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, Pi.zero_apply, zero_add]; ring))

/-- A point on the left of a side, with the given positive number. -/
local macro "left_of" h:term : tactic => `(tactic| (left; refine lt_of_lt_of_eq $h ?_; sidecalc))

/-- A point on the left of a side, or on it and on the left after the tilt, with the given numbers. -/
local macro "lex_of" h:term:max k:term:max : tactic => `(tactic| (
  rcases (show _ ≤ _ from $h).lt_or_eq with h1 | h1
  · left; refine lt_of_lt_of_eq h1 ?_; sidecalc
  · right; constructor
    · refine Eq.trans ?_ h1.symm; sidecalc
    · refine lt_of_lt_of_eq $k ?_; sidecalc))

/-- A positive number of a face. -/
local macro "face_of" h:term : tactic => `(tactic| (refine lt_of_lt_of_eq $h ?_; sidecalc))

/-- A turn that is equal to the given number. -/
local macro "turn_of" h:term : tactic => `(tactic| (refine le_of_le_of_eq $h ?_; sidecalc))

/-- A turn that is zero. -/
local macro "turn_zero" : tactic => `(tactic| (refine le_of_eq ?_; sidecalc))

/-! ## The solid -/

/-- Two large coefficients in one row, with no upper bound for `v` and `q`. The inequality `IYZ` is that of the face `I Y Z`. -/
structure TwoLarge (N : Nums) : Prop extends Base N where
  a1 : 1 ≤ N.a
  u1 : 1 ≤ N.u
  b1 : N.b < 1
  p1 : N.p < 1
  IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q

theorem SameRow.twoLarge (S : SameRow N) : TwoLarge N := ⟨S.toBase, S.a1, S.u1, S.b1, S.p1, S.IYZ⟩

theorem TwoLarge.mirrored (S : TwoLarge N) : TwoLarge (mirror N) where
  a := S.u
  u := S.a
  b := S.p
  v := S.q
  p := S.b
  q := S.v
  c₁ := S.c₁
  c₂ := S.c₃
  c₃ := S.c₂
  sum := by have := S.sum; simp only [mirror]; linarith
  pq := S.bv
  au := by have := S.au; simp only [mirror]; linarith
  bv := S.pq
  a1 := S.u1
  u1 := S.a1
  b1 := S.p1
  p1 := S.b1
  IYZ := by have := S.IYZ; simp only [mirror]; linarith

theorem TwoLarge.rest (S : TwoLarge N) : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]

theorem TwoLarge.qa (S : TwoLarge N) : 0 < N.q - N.a * (1 - N.p) := by
  have h := mul_pos (mul_pos S.u S.q) (sub_pos.2 S.b1)
  have : N.v * (N.a * (1 - N.p)) < N.v * N.q := by linarith [S.IYZ]
  exact sub_pos.2 (lt_of_mul_lt_mul_left this S.v.le)

/-- The face `J X Z`. -/
theorem TwoLarge.JXZ (S : TwoLarge N) : 0 < N.p * N.u + N.v * N.p * (N.a - 1) - N.b * N.u * (1 - N.q) := by
  have h1 := mul_nonneg (mul_pos S.v S.p).le (sub_nonneg.2 S.a1)
  have h2 : N.b * (1 - N.q) < N.p := by
    have h3 := mul_pos S.b (sub_pos.2 S.pq)
    have h4 := mul_pos S.p (sub_pos.2 S.b1)
    linarith
  have h5 := mul_lt_mul_of_pos_left h2 S.u
  linarith

/-- The face `K X Y`. -/
theorem TwoLarge.KXY (S : TwoLarge N) : 0 < N.a * N.b - N.p * N.a * (1 - N.v) + N.q * N.b * (N.u - 1) := by
  have h1 := mul_nonneg (mul_pos S.q S.b).le (sub_nonneg.2 S.u1)
  have h2 : N.p * (1 - N.v) < N.b := by
    have h3 := mul_pos S.p (sub_pos.2 S.bv)
    have h4 := mul_pos S.b (sub_pos.2 S.p1)
    linarith
  have h5 := mul_lt_mul_of_pos_left h2 S.a
  linarith

/-- The plane `X Y Z` and the vector `J`. -/
theorem TwoLarge.planeJ (S : TwoLarge N) : 0 < N.b * N.u - N.p * N.u + N.p * N.v := by
  have h1 := mul_pos S.p (sub_pos.2 S.IYZ)
  have h2 : 0 < (1 - N.p) * (N.p * N.v * N.a + N.q * N.b * N.u) :=
    mul_pos (sub_pos.2 S.p1) (add_pos (mul_pos (mul_pos S.p S.v) S.a) (mul_pos (mul_pos S.q S.b) S.u))
  have : 0 < N.q * (N.b * N.u - N.p * N.u + N.p * N.v) := by linarith
  exact pos_of_mul_pos_right this S.q.le

/-! ## A side from two faces -/

/-- All other points are strictly on the inner side of the plane `s t A`, whose outer normal is `(t - s) × (A - s)`. -/
def Face (N : Nums) (s t A : Fin 7) : Prop :=
  ∀ W, W ≠ s → W ≠ t → W ≠ A → 0 < cdet (N.e s) (N.e t) (N.e A) (fun i => N.e s i - N.e W i)

theorem Face.rot {s t A : Fin 7} (h : Face N s t A) : Face N t A s := by
  intro W h1 h2 h3
  refine (h W h3 h1 h2).trans_eq ?_
  simp only [cdet]
  ring

theorem lex_comb {δ α β m₀ m₁ k₀ k₁ n₀ n₁ : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hβ : 0 < β) (e₀ : δ * n₀ = α * m₀ + β * k₀)
    (e₁ : δ * n₁ = α * m₁ + β * k₁) (h : Lex m₀ m₁) (h' : Lex k₀ k₁) : Lex n₀ n₁ := by
  rcases h with h | ⟨h, g⟩ <;> rcases h' with h' | ⟨h', g'⟩
  · exact Or.inl (pos_of_mul_pos_right (e₀ ▸ add_pos (mul_pos hα h) (mul_pos hβ h')) hδ.le)
  · exact Or.inl (pos_of_mul_pos_right (e₀ ▸ add_pos_of_pos_of_nonneg (mul_pos hα h) (mul_nonneg hβ.le h'.ge)) hδ.le)
  · exact Or.inl (pos_of_mul_pos_right (e₀ ▸ add_pos_of_nonneg_of_pos (mul_nonneg hα.le h.ge) (mul_pos hβ h')) hδ.le)
  · refine Or.inr ⟨?_, pos_of_mul_pos_right (e₁ ▸ add_pos (mul_pos hα g) (mul_pos hβ g')) hδ.le⟩
    rw [h, h', mul_zero, mul_zero, add_zero] at e₀
    exact (mul_eq_zero.1 e₀).resolve_left hδ.ne'

/-- **A side from two faces.** If the face `s t A` is in front and the face `t s B` is at the back, then all points are on the left of `s t`. -/
theorem side_of_faces {r d : Fin 3 → ℝ} {s t A B : Fin 7} (F : Face N s t A) (G : Face N t s B) (ne : B ≠ s ∧ B ≠ t ∧ B ≠ A)
    (hA : Lex (cdet (N.e s) (N.e t) (N.e A) r) (cdet (N.e s) (N.e t) (N.e A) d))
    (hB : Lex (cdet (N.e s) (N.e t) (N.e B) r) (cdet (N.e s) (N.e t) (N.e B) d)) : Side N r d s t := by
  intro j j1 j2
  by_cases jA : j = A
  · exact jA ▸ hA
  by_cases jB : j = B
  · exact jB ▸ hB
  refine lex_comb (F B ne.1 ne.2.1 ne.2.2) (G j j2 j1 jB) (F j j1 j2 jA) ?_ ?_ hA hB <;>
  · simp only [cdet]
    ring

/-! ## The ten faces -/

section Faces

variable (S : TwoLarge N)
include S

theorem face_JKX : Face N 1 2 3 := by
  have au := sub_pos.2 S.au
  intro j j1 j2 j3
  fin_cases j
  · face_of au
  · exact absurd rfl j1
  · exact absurd rfl j2
  · exact absurd rfl j3
  · face_of (mul_pos S.b au)
  · face_of (mul_pos S.p au)
  · face_of (mul_pos S.c₁ au)

theorem face_IYK : Face N 0 4 2 := by
  have bv := sub_pos.2 S.bv
  intro j j1 j2 j3
  fin_cases j
  · exact absurd rfl j1
  · face_of bv
  · exact absurd rfl j3
  · face_of (mul_pos S.a bv)
  · exact absurd rfl j2
  · face_of (mul_pos S.q bv)
  · face_of (mul_pos S.c₂ bv)

theorem face_IJZ : Face N 0 1 5 := by
  have pq := sub_pos.2 S.pq
  intro j j1 j2 j3
  fin_cases j
  · exact absurd rfl j1
  · exact absurd rfl j2
  · face_of pq
  · face_of (mul_pos S.u pq)
  · face_of (mul_pos S.v pq)
  · exact absurd rfl j3
  · face_of (mul_pos S.c₃ pq)

theorem face_TKJ : Face N 6 2 1 := by
  intro j j1 j2 j3
  fin_cases j
  · face_of S.rest
  · exact absurd rfl j3
  · exact absurd rfl j2
  · face_of (mul_pos S.c₁ (sub_pos.2 S.au))
  · face_of (add_pos (mul_pos S.b S.rest) (mul_pos S.c₁ (sub_pos.2 S.bv)))
  · face_of (add_pos (mul_pos S.p S.rest) (mul_pos S.c₁ (sub_pos.2 S.pq)))
  · exact absurd rfl j1

theorem face_TIK : Face N 6 0 2 := by
  intro j j1 j2 j3
  fin_cases j
  · exact absurd rfl j2
  · face_of S.rest
  · exact absurd rfl j3
  · face_of (add_pos (mul_pos S.a S.rest) (mul_pos S.c₂ (sub_pos.2 S.au)))
  · face_of (mul_pos S.c₂ (sub_pos.2 S.bv))
  · face_of (add_pos (mul_pos S.q S.rest) (mul_pos S.c₂ (sub_pos.2 S.pq)))
  · exact absurd rfl j1

theorem face_TJI : Face N 6 1 0 := by
  intro j j1 j2 j3
  fin_cases j
  · exact absurd rfl j3
  · exact absurd rfl j2
  · face_of S.rest
  · face_of (add_pos (mul_pos S.u S.rest) (mul_pos S.c₃ (sub_pos.2 S.au)))
  · face_of (add_pos (mul_pos S.v S.rest) (mul_pos S.c₃ (sub_pos.2 S.bv)))
  · face_of (mul_pos S.c₃ (sub_pos.2 S.pq))
  · exact absurd rfl j1

theorem face_IZY : Face N 0 5 4 := by
  have pq := sub_pos.2 S.pq
  have bv := sub_pos.2 S.bv
  intro j j1 j2 j3
  fin_cases j
  · exact absurd rfl j1
  · face_of (mul_pos S.v pq)
  · face_of (mul_pos S.q bv)
  · face_of (sub_pos.2 S.IYZ)
  · exact absurd rfl j3
  · exact absurd rfl j2
  · face_of (add_pos (add_pos (mul_pos S.rest (mul_pos S.q S.v)) (mul_pos S.c₂ (mul_pos S.v pq))) (mul_pos S.c₃ (mul_pos S.q bv)))

theorem face_JXZ : Face N 1 3 5 := by
  have pq := sub_pos.2 S.pq
  have au := sub_pos.2 S.au
  intro j j1 j2 j3
  fin_cases j
  · face_of (mul_pos S.u pq)
  · exact absurd rfl j1
  · face_of (mul_pos S.p au)
  · exact absurd rfl j2
  · face_of S.JXZ
  · exact absurd rfl j3
  · face_of (add_pos (add_pos (mul_pos S.rest (mul_pos S.p S.u)) (mul_pos S.c₁ (mul_pos S.u pq))) (mul_pos S.c₃ (mul_pos S.p au)))

theorem face_KYX : Face N 2 4 3 := by
  have bv := sub_pos.2 S.bv
  have au := sub_pos.2 S.au
  intro j j1 j2 j3
  fin_cases j
  · face_of (mul_pos S.a bv)
  · face_of (mul_pos S.b au)
  · exact absurd rfl j1
  · exact absurd rfl j3
  · exact absurd rfl j2
  · face_of S.KXY
  · face_of (add_pos (add_pos (mul_pos S.rest (mul_pos S.a S.b)) (mul_pos S.c₁ (mul_pos S.a bv))) (mul_pos S.c₂ (mul_pos S.b au)))

theorem face_XYZ : Face N 3 4 5 := by
  intro j j1 j2 j3
  fin_cases j
  · face_of (sub_pos.2 S.IYZ)
  · face_of S.JXZ
  · face_of S.KXY
  · exact absurd rfl j1
  · exact absurd rfl j2
  · exact absurd rfl j3
  · face_of (add_pos (add_pos (add_pos
      (mul_pos S.rest (add_pos (mul_pos (mul_pos S.p S.v) S.a) (mul_pos (mul_pos S.q S.b) S.u)))
      (mul_pos S.c₁ (sub_pos.2 S.IYZ))) (mul_pos S.c₂ S.JXZ)) (mul_pos S.c₃ S.KXY))

end Faces

/-! ## The outlines -/

/-- **The conditions for the two opposing rows at the tip.** In the quotients `s = (1 - p) / q`, `σ = (1 - q) / p`, `ρ = (1 - v) / b`, `L = (a - 1)
  / u`,
`M = (u - 1) / a`, `F = (1 - a s) / u` they say: `y ≥ σ`; `(1 - c₁ - c₃) y ≥ c₂`; `x ≤ σ + L z`; `z < ρ + M x`; the points `I - x J - z K` and
`I - y J` are beyond the planes `T I J`, `T I K` and `X Y Z`; `s (c₂ + λ) ≤ F (1 - c₃) - c₁`; and `cone`, which follows from `top` if `q ≤ a`
(`cone_of_le`). -/
structure TipPair (N : Nums) (x y z lam : ℝ) : Prop where
  lam0 : 0 ≤ lam
  x0 : 0 < x
  xy : x ≤ y
  y1 : y < 1
  z0 : 0 < z
  xz : x + z < 1
  ys : 1 - N.q ≤ N.p * y
  yw : N.c₂ ≤ (1 - N.c₁ - N.c₃) * y
  xs : N.p * N.u * x ≤ N.u * (1 - N.q) + N.p * (N.a - 1) * z
  zr : N.a * N.b * z < N.a * (1 - N.v) + N.b * (N.u - 1) * x
  tij : N.c₃ ≤ N.c₃ * x + (1 - N.c₁ - N.c₂) * z
  tik : N.c₂ ≤ (1 - N.c₁ - N.c₃) * x + N.c₂ * z
  xyz : y * (N.b * N.u - N.p * N.u + N.p * N.v) < N.a * N.v + N.q * N.u - N.q * N.v
  top : N.u * (1 - N.p) * (N.c₂ + lam) + N.q * N.u * N.c₁ ≤ (N.q - N.a * (1 - N.p)) * (1 - N.c₃)
  cone : N.c₁ * (N.a + N.q * (N.u - 1)) ≤ N.p * (N.a * (1 - N.c₃) + (N.u - 1) * (N.c₂ + lam))

/-- The condition `cone` of `TipPair` follows from `top` if `q ≤ a`. -/
theorem cone_of_le (S : TwoLarge N) (qa : N.q ≤ N.a) {lam : ℝ} (lam0 : 0 ≤ lam)
    (top : N.u * (1 - N.p) * (N.c₂ + lam) + N.q * N.u * N.c₁ ≤ (N.q - N.a * (1 - N.p)) * (1 - N.c₃)) :
    N.c₁ * (N.a + N.q * (N.u - 1)) ≤ N.p * (N.a * (1 - N.c₃) + (N.u - 1) * (N.c₂ + lam)) := by
  have u' := sub_nonneg.2 S.u1
  have p' := (sub_pos.2 S.p1).le
  have cl : 0 ≤ N.c₂ + lam := add_nonneg S.c₂.le lam0
  have c3 : 0 ≤ 1 - N.c₃ := by linarith [S.sum, S.c₁, S.c₂]
  have h1 : N.q * N.u * N.c₁ ≤ (N.q - N.a * (1 - N.p)) * (1 - N.c₃) := by
    linarith [mul_nonneg (mul_nonneg S.u.le p') cl]
  have h2 := mul_le_mul_of_nonneg_left h1 (add_nonneg S.a.le (mul_nonneg S.q.le u'))
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 qa) c3) (add_nonneg (mul_nonneg S.q.le u') (mul_nonneg S.a.le p'))
  have h4 : 0 ≤ N.q * N.u * (N.p * ((N.u - 1) * (N.c₂ + lam))) :=
    mul_nonneg (mul_pos S.q S.u).le (mul_nonneg S.p.le (mul_nonneg u' cl))
  have : N.q * N.u * (N.c₁ * (N.a + N.q * (N.u - 1))) ≤ N.q * N.u * (N.p * (N.a * (1 - N.c₃) + (N.u - 1) * (N.c₂ + lam))) := by
    linarith
  exact le_of_mul_le_mul_left this (mul_pos S.q S.u)

section Outlines

variable {x y z lam w : ℝ}

/-- The outline `I`, `Z`, `X`, `K`, `T` at the view `I - y J`. -/
theorem outline_V (S : TwoLarge N) (H : TipPair N x y z lam) :
    ∀ i : Fin 5, Side N ![1, -y, 0] ![0, -1, 1] (![0, 5, 3, 2, 6] i) (![0, 5, 3, 2, 6] (i + 1)) := by
  have y0 : 0 < y := H.x0.trans_le H.xy
  have y' := sub_pos.2 H.y1
  have au := sub_pos.2 S.au
  have pq := sub_pos.2 S.pq
  have a' := sub_nonneg.2 S.a1
  have u' := sub_nonneg.2 S.u1
  have IYZ : 0 < N.q * N.v - N.v * (1 - N.p) * y := by
    have h1 := mul_lt_mul_of_pos_left H.y1 (mul_pos S.v (sub_pos.2 S.p1))
    have h2 := mul_pos S.v pq
    linarith
  have KXY : 0 < N.a * (1 - N.v) + N.b * (N.u - 1) * y := by
    have h1 := mul_le_mul_of_nonneg_left H.xy (mul_nonneg S.b.le u')
    have h2 := mul_pos (mul_pos S.a S.b) H.z0
    linarith [H.zr]
  have JXZ : 0 ≤ N.u * (N.p * y - (1 - N.q)) := mul_nonneg S.u.le (sub_nonneg.2 H.ys)
  have JXZ' : 0 < N.p * N.u + N.p * (N.a - 1) := add_pos_of_pos_of_nonneg (mul_pos S.p S.u) (mul_nonneg S.p.le a')
  have TIK : 0 ≤ (1 - N.c₁ - N.c₃) * y - N.c₂ := sub_nonneg.2 H.yw
  have TKJ : 0 < 1 - N.c₂ - N.c₃ - N.c₁ * y := by
    have h1 := mul_lt_mul_of_pos_left H.y1 S.c₁
    linarith [S.sum]
  have IJZ : 0 ≤ (0 : ℝ) := le_rfl
  intro i
  fin_cases i
  · refine side_of_faces (A := 4) (B := 1) (face_IZY S) (face_IJZ S).rot.rot (by decide) ?_ ?_
    · left_of IYZ
    · lex_of IJZ pq
  · refine side_of_faces (A := 4) (B := 1) (face_XYZ S).rot.rot (face_JXZ S).rot (by decide) ?_ ?_
    · left_of (sub_pos.2 H.xyz)
    · lex_of JXZ JXZ'
  · refine side_of_faces (A := 4) (B := 1) (face_KYX S).rot.rot (face_JKX S).rot (by decide) ?_ ?_
    · left_of KXY
    · left_of au
  · refine side_of_faces (A := 0) (B := 1) (face_TIK S).rot.rot (face_TKJ S) (by decide) ?_ ?_
    · lex_of TIK S.rest
    · left_of TKJ
  · refine side_of_faces (A := 2) (B := 1) (face_TIK S) (face_TJI S).rot.rot (by decide) ?_ ?_
    · lex_of TIK S.rest
    · left_of (mul_pos S.c₃ y')

/-- The outline `J`, `X`, `K`, `T` at the view `I - x J - z K`. -/
theorem outline_H (S : TwoLarge N) (H : TipPair N x y z lam) :
    ∀ i : Fin 4, Side N ![1, -x, -z] ![0, N.c₂, -1] (![1, 3, 2, 6] i) (![1, 3, 2, 6] (i + 1)) := by
  have au := sub_pos.2 S.au
  have a' := sub_nonneg.2 S.a1
  have JXZ : 0 ≤ N.u * (1 - N.q) + N.p * (N.a - 1) * z - N.p * N.u * x := sub_nonneg.2 H.xs
  have JXZ' : 0 < N.p * N.u * N.c₂ + N.p * (N.a - 1) :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.p S.u) S.c₂) (mul_nonneg S.p.le a')
  have TIK : 0 ≤ (1 - N.c₁ - N.c₃) * x + N.c₂ * z - N.c₂ := sub_nonneg.2 H.tik
  have TIJ : 0 ≤ N.c₃ * x + (1 - N.c₁ - N.c₂) * z - N.c₃ := sub_nonneg.2 H.tij
  have TIJ' : 0 < 1 - N.c₁ - N.c₂ - N.c₃ * N.c₂ := by
    have h1 := mul_lt_mul_of_pos_left (show N.c₂ < 1 by linarith [S.sum, S.c₁, S.c₃]) S.c₃
    linarith [S.sum]
  have TKJ : 0 < 1 - N.c₂ - N.c₃ - N.c₁ * (x + z) := by
    have h1 := mul_lt_mul_of_pos_left H.xz S.c₁
    linarith [S.sum]
  intro i
  fin_cases i
  · refine side_of_faces (A := 5) (B := 2) (face_JXZ S) (face_JKX S).rot.rot (by decide) ?_ ?_
    · lex_of JXZ JXZ'
    · left_of au
  · refine side_of_faces (A := 4) (B := 1) (face_KYX S).rot.rot (face_JKX S).rot (by decide) ?_ ?_
    · left_of (sub_pos.2 H.zr)
    · left_of au
  · refine side_of_faces (A := 0) (B := 1) (face_TIK S).rot.rot (face_TKJ S) (by decide) ?_ ?_
    · lex_of TIK (mul_pos S.c₂ (add_pos S.c₁ S.c₃))
    · left_of TKJ
  · refine side_of_faces (A := 0) (B := 2) (face_TJI S) (face_TKJ S).rot.rot (by decide) ?_ ?_
    · lex_of TIJ TIJ'
    · left_of TKJ

/-- The outline `I`, `Z`, `X`, `K` at the view `K - w J`. -/
theorem outline_KJ (S : TwoLarge N) (w0 : 0 ≤ w) (tik : w * (1 - N.c₁ - N.c₃) ≤ N.c₂) (iyz : w * (N.v * (1 - N.p)) < N.q * (1 - N.b))
    (xyz : w * (N.b * N.u - N.p * N.u + N.p * N.v) < N.a * N.p + N.b * N.q - N.a * N.b) :
    ∃ d, ∀ i : Fin 4, Side N ![0, -w, 1] d (![0, 5, 3, 2] i) (![0, 5, 3, 2] (i + 1)) := by
  have au := sub_pos.2 S.au
  have pq := sub_pos.2 S.pq
  have bv := sub_pos.2 S.bv
  have a' := sub_nonneg.2 S.a1
  have u' := sub_nonneg.2 S.u1
  have KXY : 0 < N.a * N.b + N.b * (N.u - 1) * w :=
    add_pos_of_pos_of_nonneg (mul_pos S.a S.b) (mul_nonneg (mul_nonneg S.b.le u') w0)
  have zero : 0 ≤ (0 : ℝ) := le_rfl
  have JXZ : 0 ≤ N.p * N.u * w + N.p * (N.a - 1) := add_nonneg (mul_nonneg (mul_pos S.p S.u).le w0) (mul_nonneg S.p.le a')
  have IKY : 0 ≤ (N.b + N.v - 1) * w := mul_nonneg bv.le w0
  rcases w0.lt_or_eq with w1 | w1
  · refine ⟨![1, 0, 0], fun i => ?_⟩
    have JXZ' : 0 < N.p * N.u * w + N.p * (N.a - 1) :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.p S.u) w1) (mul_nonneg S.p.le a')
    fin_cases i
    · refine side_of_faces (A := 4) (B := 1) (face_IZY S) (face_IJZ S).rot.rot (by decide) ?_ ?_
      · left_of (sub_pos.2 iyz)
      · left_of pq
    · refine side_of_faces (A := 4) (B := 1) (face_XYZ S).rot.rot (face_JXZ S).rot (by decide) ?_ ?_
      · left_of (sub_pos.2 xyz)
      · left_of JXZ'
    · refine side_of_faces (A := 4) (B := 1) (face_KYX S).rot.rot (face_JKX S).rot (by decide) ?_ ?_
      · left_of KXY
      · lex_of zero au
    · refine side_of_faces (A := 4) (B := 6) (face_IYK S).rot.rot (face_TIK S).rot (by decide) ?_ ?_
      · left_of (mul_pos bv w1)
      · lex_of (sub_nonneg.2 tik) S.c₂
  · subst w1
    refine ⟨![N.p, -1, 0], fun i => ?_⟩
    fin_cases i
    · refine side_of_faces (A := 4) (B := 1) (face_IZY S) (face_IJZ S).rot.rot (by decide) ?_ ?_
      · left_of (sub_pos.2 iyz)
      · left_of pq
    · refine side_of_faces (A := 4) (B := 1) (face_XYZ S).rot.rot (face_JXZ S).rot (by decide) ?_ ?_
      · left_of (sub_pos.2 xyz)
      · lex_of JXZ (mul_pos (mul_pos S.p S.u) S.q)
    · refine side_of_faces (A := 4) (B := 1) (face_KYX S).rot.rot (face_JKX S).rot (by decide) ?_ ?_
      · left_of KXY
      · lex_of zero (mul_pos S.p au)
    · refine side_of_faces (A := 4) (B := 6) (face_IYK S).rot.rot (face_TIK S).rot (by decide) ?_ ?_
      · lex_of IKY bv
      · left_of S.c₂

/-! ## The turns -/

theorem turns_V (S : TwoLarge N) (H : TipPair N x y z lam) : ∀ i : Fin 5, 0 ≤ cdet (N.e (![0, 5, 3, 2, 6] i))
    (N.e (![0, 5, 3, 2, 6] (i + 1))) (N.e (![0, 5, 3, 2, 6] (i + 2))) ![-N.c₁, -N.c₂ - lam, 1 - N.c₃] := by
  have u' := sub_nonneg.2 S.u1
  have s0 := S.rest
  have c3 : 0 < 1 - N.c₃ := by linarith [S.c₁, S.c₂]
  have t4 : 0 ≤ N.q * (1 - N.c₁ - N.c₃) - (1 - N.p) * N.c₂ - N.c₃ * (1 - N.p) * lam := by
    have h1 := mul_le_mul_of_nonneg_left H.top S.c₃.le
    have h2 : 0 ≤ N.q * (1 - N.c₁ - N.c₃) - (1 - N.p) * N.c₂ := by
      have h3 := mul_pos S.q s0
      have h4 := mul_pos S.c₂ (sub_pos.2 S.pq)
      linarith
    have h5 := mul_nonneg (mul_nonneg S.u.le c3.le) h2
    have h6 := mul_nonneg (mul_nonneg (mul_nonneg S.c₃.le c3.le) S.q.le) u'
    have h7 := mul_nonneg (mul_nonneg (mul_nonneg S.c₃.le c3.le) S.a.le) (sub_pos.2 S.p1).le
    have : 0 ≤ N.u * (N.q * (1 - N.c₁ - N.c₃) - (1 - N.p) * N.c₂ - N.c₃ * (1 - N.p) * lam) := by linarith
    exact nonneg_of_mul_nonneg_right this S.u
  intro i
  fin_cases i
  · turn_of (sub_nonneg.2 H.top)
  · turn_of (sub_nonneg.2 H.cone)
  · turn_of (mul_nonneg (mul_nonneg S.c₁.le H.lam0) u')
  · turn_of (mul_nonneg H.lam0 (show 0 ≤ 1 - N.c₁ - N.c₃ by linarith [S.c₂]))
  · turn_of t4

theorem turns_H (S : TwoLarge N) : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 3, 2, 6] i))
    (N.e (![1, 3, 2, 6] (i + 1))) (N.e (![1, 3, 2, 6] (i + 2))) ![N.c₁, N.c₂, N.c₃ - 1] := by
  have h := mul_nonneg S.c₁.le (sub_pos.2 S.au).le
  intro i
  fin_cases i
  · turn_of h
  · turn_zero
  · turn_zero
  · turn_of h

theorem turns_IK (S : TwoLarge N) : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 5, 3, 2] i))
    (N.e (![0, 5, 3, 2] (i + 1))) (N.e (![0, 5, 3, 2] (i + 2))) ![1, 0, -1] := by
  have h := add_nonneg (mul_nonneg S.a.le (sub_pos.2 S.p1).le) (mul_nonneg S.q.le (sub_nonneg.2 S.u1))
  intro i
  fin_cases i
  · turn_of h
  · turn_of h
  · turn_zero
  · turn_zero

theorem turns_IJ (S : TwoLarge N) : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 5, 3, 2] i))
    (N.e (![0, 5, 3, 2] (i + 1))) (N.e (![0, 5, 3, 2] (i + 2))) ![1 - N.p, -N.q, 0] := by
  have h := add_nonneg (mul_nonneg S.a.le (sub_pos.2 S.p1).le) (mul_nonneg S.q.le (sub_nonneg.2 S.u1))
  intro i
  fin_cases i
  · turn_zero
  · turn_of h
  · turn_of h
  · turn_zero

end Outlines

/-! ## The rows as inequalities -/

section Rows

variable {A : ℝ³ ≃ₗ[ℝ] ℝ³}

/-- The row of a solid that is not locally Rupert, from an outline next to the view `r` and its turns at `z`. -/
theorem inner_nonneg_of_outline (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hL : ¬ IsLocallyRupert (univ.image fun i => A (pt N P i)))
    {r d z : Fin 3 → ℝ} (hr : ∃ i, r i ≠ 0) {k : ℕ} (c : Fin (k + 3) → Fin 7) (hc : Function.Injective c)
    (next : ∀ i, c (i + 2) ≠ c i ∧ c (i + 2) ≠ c (i + 1)) (side : ∀ i, Side N r d (c i) (c (i + 1)))
    (turn : ∀ i, 0 ≤ cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) z) : 0 ≤ ⟪A (vec P r), A (vec P z)⟫ :=
  (sumsOfRowsAreNonnegative 7 (pt N P) (vec P r) (vec P z) A hL).1
    ⟨1, ![vec P r], ![vec P z], fun j => by
      fin_cases j
      exact Or.inr ⟨k, c, hc, tilt_mem hD hr c next side z turn⟩, fun s t => by simp⟩

theorem inner_vec (A : ℝ³ ≃ₗ[ℝ] ℝ³) (P : Fin 3 → ℝ³) (x y z x' y' z' : ℝ) : ⟪A (vec P ![x, y, z]), A (vec P ![x', y', z'])⟫ =
    x * x' * ⟪A (P 0), A (P 0)⟫ + y * y' * ⟪A (P 1), A (P 1)⟫ + z * z' * ⟪A (P 2), A (P 2)⟫ + (x * y' + y * x') * ⟪A (P 0), A (P 1)⟫ +
      (x * z' + z * x') * ⟪A (P 0), A (P 2)⟫ + (y * z' + z * y') * ⟪A (P 1), A (P 2)⟫ := by
  have e : ∀ x y z : ℝ, A (vec P ![x, y, z]) = x • A (P 0) + y • A (P 1) + z • A (P 2) := by
    intro x y z
    simp [vec]
  simp only [e, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (A (P 0)) (A (P 1)), real_inner_comm (A (P 0)) (A (P 2)), real_inner_comm (A (P 1)) (A (P 2))]
  ring

variable (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hL : ¬ IsLocallyRupert (univ.image fun i => A (pt N P i)))
include hD hL

/-- **The first row.** -/
theorem row_V (S : TwoLarge N) {x y z lam : ℝ} (H : TipPair N x y z lam) :
    0 ≤ ⟪A (vec P ![1, -y, 0]), A (vec P ![-N.c₁, -N.c₂ - lam, 1 - N.c₃])⟫ :=
  inner_nonneg_of_outline hD hL ⟨0, by simp⟩ ![0, 5, 3, 2, 6] (by decide) (by decide) (outline_V S H) (turns_V S H)

/-- **The second row.** -/
theorem row_H (S : TwoLarge N) {x y z lam : ℝ} (H : TipPair N x y z lam) :
    0 ≤ ⟪A (vec P ![1, -x, -z]), A (vec P ![N.c₁, N.c₂, N.c₃ - 1])⟫ :=
  inner_nonneg_of_outline hD hL ⟨0, by simp⟩ ![1, 3, 2, 6] (by decide) (by decide) (outline_H S H) (turns_H S)

/-- **The sum of the two rows at the tip.** The terms with `I · I` cancel. -/
theorem tip_rows (S : TwoLarge N) {x y z lam : ℝ} (H : TipPair N x y z lam) :
    0 ≤ -lam * (⟪A (P 0), A (P 1)⟫ - y * ⟪A (P 1), A (P 1)⟫) +
      z * ((1 - N.c₃) * ⟪A (P 2), A (P 2)⟫ - N.c₁ * ⟪A (P 0), A (P 2)⟫ - N.c₂ * ⟪A (P 1), A (P 2)⟫) -
      (y - x) * ((1 - N.c₃) * ⟪A (P 1), A (P 2)⟫ - N.c₁ * ⟪A (P 0), A (P 1)⟫ - N.c₂ * ⟪A (P 1), A (P 1)⟫) := by
  have h1 := row_V hD hL S H
  have h2 := row_H hD hL S H
  rw [inner_vec] at h1 h2
  linarith

/-- **The row `(K - w J) · (I - K)`.** -/
theorem row_K (S : TwoLarge N) {w : ℝ} (w0 : 0 ≤ w) (tik : w * (1 - N.c₁ - N.c₃) ≤ N.c₂)
    (iyz : w * (N.v * (1 - N.p)) < N.q * (1 - N.b))
    (xyz : w * (N.b * N.u - N.p * N.u + N.p * N.v) < N.a * N.p + N.b * N.q - N.a * N.b) :
    0 ≤ ⟪A (P 0), A (P 2)⟫ - ⟪A (P 2), A (P 2)⟫ - w * (⟪A (P 0), A (P 1)⟫ - ⟪A (P 1), A (P 2)⟫) := by
  obtain ⟨d, hd⟩ := outline_KJ S w0 tik iyz xyz
  have h := inner_nonneg_of_outline hD hL (r := ![0, -w, 1]) ⟨2, by simp⟩ ![0, 5, 3, 2] (by decide) (by decide) hd (turns_IK S)
  rw [inner_vec] at h
  linarith

/-- **The rows `K · (I - K)` and `K · (s I - J)`**, where `s = (1 - p) / q`. They hold for every tip. -/
theorem row_K' (S : TwoLarge N) : ⟪A (P 2), A (P 2)⟫ ≤ ⟪A (P 0), A (P 2)⟫ ∧
    N.q * ⟪A (P 1), A (P 2)⟫ ≤ (1 - N.p) * ⟪A (P 0), A (P 2)⟫ := by
  have i1 : 0 * (N.v * (1 - N.p)) < N.q * (1 - N.b) := by
    rw [zero_mul]; exact mul_pos S.q (sub_pos.2 S.b1)
  have i2 : 0 * (N.b * N.u - N.p * N.u + N.p * N.v) < N.a * N.p + N.b * N.q - N.a * N.b := by
    have h1 := mul_pos S.b S.qa
    have h2 := mul_pos (mul_pos S.a S.p) (sub_pos.2 S.b1)
    linarith
  have i3 : 0 * (1 - N.c₁ - N.c₃) ≤ N.c₂ := by rw [zero_mul]; exact S.c₂.le
  constructor
  · linarith [row_K hD hL S le_rfl i3 i1 i2]
  · obtain ⟨d, hd⟩ := outline_KJ S le_rfl i3 i1 i2
    have h := inner_nonneg_of_outline hD hL (r := ![0, -0, 1]) ⟨2, by simp⟩ ![0, 5, 3, 2] (by decide) (by decide) hd (turns_IJ S)
    rw [inner_vec] at h
    linarith

end Rows

/-! ## The mirror image -/

/-- The mirror image (`J ↔ K`, `Y ↔ Z`) is the same solid. -/
theorem mirror_same (hD : det3 (P 0) (P 1) (P 2) ≠ 0) {A : ℝ³ ≃ₗ[ℝ] ℝ³} (hL : ¬ IsLocallyRupert (univ.image fun i => A (pt N P i))) :
    det3 (![P 0, P 2, P 1] 0) (![P 0, P 2, P 1] 1) (![P 0, P 2, P 1] 2) ≠ 0 ∧
      ¬ IsLocallyRupert (univ.image fun i => A (pt (mirror N) ![P 0, P 2, P 1] i)) := by
  have e : det3 (P 0) (P 2) (P 1) = -det3 (P 0) (P 1) (P 2) := by simp only [det3]; ring
  have e' : ∀ i : Fin 7, pt (mirror N) ![P 0, P 2, P 1] i = pt N P (![0, 2, 1, 3, 5, 4, 6] i) := by
    intro i
    fin_cases i <;> simp [pt, vec, Nums.e, TwoRowStar.mirror] <;> module
  have im : (univ.image fun i => A (pt (mirror N) ![P 0, P 2, P 1] i)) = univ.image fun i => A (pt N P i) := by
    have s : univ.image (![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) = univ := by decide
    conv_rhs => rw [← s, image_image]
    simp only [e', Function.comp_def]
  exact ⟨by simpa [e] using hD, by rw [im]; exact hL⟩

end MinimalityExtra.TwoRowStar
