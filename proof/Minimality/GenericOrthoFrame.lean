module

public import Minimality.GenericCovector
public import Minimality.OctaTools

/-!
# GenericOrthoFrame

Type-independent versions of the Type 24 TIE Fighter axis machinery (Type24TieFighterAxis,
Type24KenobiEdgeView, Type24EdgeInst).  Everything is stated for any `S0xFac m S x`
(any vertex count, any facet family) and any pairwise orthogonal frame `f : Fin 3 → ℝ³`
(for example three tied edges at a corner, but also any other orthogonal triple).

* `splitAny_of_viewVectors` / `splitAny_of_edgeView` / `edgeInst_splitAny`: lex view
  `(s1 u1, s2 u2, s3 u3)` with arbitrary view vectors (edges `x a' - x v` for the edge form).
* `frameDet_eq`, `frame_sq`, `det3_row`: metric-free identities for an orthogonal frame
  (`det3 u v (f c) * det3 f0 f1 f2 = ⟪f c, f c⟫ * (2x2 cross of the other two cube coordinates)`).
* `facet_axis`, `facet_axis_pos`, `facet_axis_neg`: the sign of a facet normal against a frame
  axis, from a shape inequality only (no metric), for a facet through three given vertices.
* `splitAny_of_orthoFrame`: axis-edge split with metric-free depth rows and facet patterns.

Unused hypotheses of the Type 24 originals, dropped here: injectivity of `x` (only `f c ≠ 0`
is used), `x 1` as corner (any frame), `s0x_S24` and the vertex count 7 (only incidence
`F.zero` / `F.neg` and the abstract cycle hypotheses are used), `s2`, `s3` signs (arbitrary).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.Gen

open Minimality Minimality.H21 Minimality.LexCell Minimality.Split

theorem inner_smul_viewVec (u w : ℝ³) (s : ℝ) : ⟪u, s • w⟫ = s * ⟪u, w⟫ := inner_smul_right _ _ _

theorem det3_smul_viewVec (u v w : ℝ³) (s : ℝ) :
    Minimality.det3 u v (s • w) = s * Minimality.det3 u v w := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

/-- Lex view `(s1 u1, s2 u2, s3 u3)` with arbitrary view vectors and signs: `splitAny_of_lex3`
with the scalars pulled out. -/
theorem splitAny_of_viewVectors {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (u1 u2 u3 : ℝ³) (s1 s2 s3 : ℝ)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin n) (hc : Function.Injective c)
    (pat : Fin m → Bool) (hcyc : S0xCycOK S c pat)
    (hfac : ∀ t : Fin m,
      LexPos3 (if pat t then s1 * ⟪F.N t, u1⟫ else -(s1 * ⟪F.N t, u1⟫))
              (if pat t then s2 * ⟪F.N t, u2⟫ else -(s2 * ⟪F.N t, u2⟫))
              (if pat t then s3 * ⟪F.N t, u3⟫ else -(s3 * ⟪F.N t, u3⟫)))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ)
    (hrows : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc →
      ∃ s : ℝ,
        LexPos3 (s * (s1 * ⟪x (c j) - x (c cc), u1⟫))
                (s * (s2 * ⟪x (c j) - x (c cc), u2⟫))
                (s * (s3 * ⟪x (c j) - x (c cc), u3⟫)) ∧
        LexPos3 (σ * s * (s1 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) u1))
                (σ * s * (s2 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) u2))
                (σ * s * (s3 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) u3))) :
    SplitAny F := by
  refine splitAny_of_lex3 F hk c hc pat hcyc (s1 • u1) (s2 • u2) (s3 • u3) ?_ a cc hca hca1 σ ?_
  · intro t
    simpa only [inner_smul_viewVec] using hfac t
  · intro i hi j hj hjc
    obtain ⟨s, h1, h2⟩ := hrows i hi j hj hjc
    exact ⟨s, by simpa only [inner_smul_viewVec] using h1,
      by simpa only [det3_smul_viewVec] using h2⟩

/-- Edge view at a vertex `v`: view vectors `x a' - x v`, `x b' - x v`, `x c' - x v`. -/
theorem splitAny_of_edgeView {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x)
    (v a' b' c' : Fin n) (s1 s2 s3 : ℝ)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin n) (hc : Function.Injective c)
    (pat : Fin m → Bool) (hcyc : S0xCycOK S c pat)
    (hfac : ∀ t : Fin m,
      LexPos3 (if pat t then s1 * ⟪F.N t, x a' - x v⟫ else -(s1 * ⟪F.N t, x a' - x v⟫))
              (if pat t then s2 * ⟪F.N t, x b' - x v⟫ else -(s2 * ⟪F.N t, x b' - x v⟫))
              (if pat t then s3 * ⟪F.N t, x c' - x v⟫ else -(s3 * ⟪F.N t, x c' - x v⟫)))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ)
    (hrows : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc →
      ∃ s : ℝ,
        LexPos3 (s * (s1 * ⟪x (c j) - x (c cc), x a' - x v⟫))
                (s * (s2 * ⟪x (c j) - x (c cc), x b' - x v⟫))
                (s * (s3 * ⟪x (c j) - x (c cc), x c' - x v⟫)) ∧
        LexPos3 (σ * s * (s1 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x a' - x v)))
                (σ * s * (s2 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x b' - x v)))
                (σ * s * (s3 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x c' - x v)))) :
    SplitAny F :=
  splitAny_of_viewVectors F (x a' - x v) (x b' - x v) (x c' - x v) s1 s2 s3 hk c hc pat hcyc hfac
    a cc hca hca1 σ hrows

/-- Edge-view instance with one sign table `dsg` per depth vertex and `ρ` per rise edge. -/
theorem edgeInst_splitAny {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x)
    (v a' b' c' : Fin n) (s1 s2 s3 : ℝ)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin n) (hc : Function.Injective c)
    (pat : Fin m → Bool) (hcyc : S0xCycOK S c pat)
    (hfac : ∀ t : Fin m,
      LexPos3 (if pat t then s1 * ⟪F.N t, x a' - x v⟫ else -(s1 * ⟪F.N t, x a' - x v⟫))
              (if pat t then s2 * ⟪F.N t, x b' - x v⟫ else -(s2 * ⟪F.N t, x b' - x v⟫))
              (if pat t then s3 * ⟪F.N t, x c' - x v⟫ else -(s3 * ⟪F.N t, x c' - x v⟫)))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ) (dsg ρ : ZMod k → ℤ)
    (hcons : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc → dsg j = ρ i)
    (hdep : ∀ j : ZMod k, j ≠ cc →
      LexPos3 ((dsg j : ℝ) * (s1 * ⟪x (c j) - x (c cc), x a' - x v⟫))
              ((dsg j : ℝ) * (s2 * ⟪x (c j) - x (c cc), x b' - x v⟫))
              ((dsg j : ℝ) * (s3 * ⟪x (c j) - x (c cc), x c' - x v⟫)))
    (hrise : ∀ i : ZMod k, i ≠ a →
      LexPos3 ((ρ i : ℝ) * (σ * (s1 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x a' - x v))))
              ((ρ i : ℝ) * (σ * (s2 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x b' - x v))))
              ((ρ i : ℝ) * (σ * (s3 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x c' - x v))))) :
    SplitAny F := by
  refine splitAny_of_edgeView F v a' b' c' s1 s2 s3 hk c hc pat hcyc hfac a cc hca hca1 σ ?_
  intro i hi j hj hjc
  refine ⟨(dsg j : ℝ), hdep j hjc, ?_⟩
  have hr := hrise i hi
  have e : ∀ X : ℝ, σ * (dsg j : ℝ) * X = (ρ i : ℝ) * (σ * X) := by
    intro X; rw [hcons i hi j hj hjc]; ring
  simp only [e]
  exact hr

/-! ### Orthogonal frame: metric-free coordinates -/

/-- Frame coordinate of `u` along the frame vector `f c`. -/
noncomputable def ofY (f : Fin 3 → ℝ³) (u : ℝ³) (c : Fin 3) : ℝ := ⟪u, f c⟫

/-- 2x2 cross product of the `(c+1, c+2)` frame coordinates (projection along `f c`). -/
noncomputable def ofCr (f : Fin 3 → ℝ³) (c : Fin 3) (u v : ℝ³) : ℝ :=
  ofY f u (c + 1) * ofY f v (c + 2) - ofY f u (c + 2) * ofY f v (c + 1)

/-- 3x3 determinant of the frame coordinates. -/
noncomputable def ofDet (f : Fin 3 → ℝ³) (u v w : ℝ³) : ℝ :=
  (ofY f u 1 * ofY f v 2 - ofY f u 2 * ofY f v 1) * ofY f w 0 +
  (ofY f u 2 * ofY f v 0 - ofY f u 0 * ofY f v 2) * ofY f w 1 +
  (ofY f u 0 * ofY f v 1 - ofY f u 1 * ofY f v 0) * ofY f w 2

theorem det3_mul_det3_ortho (u v w a b c : ℝ³) :
    det3 u v w * det3 a b c =
      (⟪u,a⟫ * ⟪v,b⟫ - ⟪u,b⟫ * ⟪v,a⟫) * ⟪w,c⟫ + (⟪u,b⟫ * ⟪v,c⟫ - ⟪u,c⟫ * ⟪v,b⟫) * ⟪w,a⟫ +
      (⟪u,c⟫ * ⟪v,a⟫ - ⟪u,a⟫ * ⟪v,c⟫) * ⟪w,b⟫ := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- Any frame (orthogonal or not): `det3 u v w * det3 f0 f1 f2` is the determinant of the
frame coordinates. -/
theorem det3_mul_ofDet (f : Fin 3 → ℝ³) (u v w : ℝ³) :
    det3 u v w * det3 (f 0) (f 1) (f 2) = ofDet f u v w := by
  rw [det3_mul_det3_ortho]; simp only [ofDet, ofY]; ring

section frame
variable {f : Fin 3 → ℝ³} (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫ = 0)

include hf in
theorem frame_sq : det3 (f 0) (f 1) (f 2) ^ 2 = ⟪f 0, f 0⟫ * ⟪f 1, f 1⟫ * ⟪f 2, f 2⟫ := by
  have h := det3_mul_det3_ortho (f 0) (f 1) (f 2) (f 0) (f 1) (f 2)
  have h01 := hf 0 1 (by decide); have h02 := hf 0 2 (by decide); have h12 := hf 1 2 (by decide)
  have h10 := hf 1 0 (by decide); have h20 := hf 2 0 (by decide); have h21 := hf 2 1 (by decide)
  rw [sq, h, h01, h02, h12, h10, h20, h21]; ring

include hf in
theorem det3_row (c : Fin 3) (u v : ℝ³) :
    det3 u v (f c) * det3 (f 0) (f 1) (f 2) = ⟪f c, f c⟫ * ofCr f c u v := by
  rw [det3_mul_ofDet]
  have h01 := hf 0 1 (by decide); have h02 := hf 0 2 (by decide); have h12 := hf 1 2 (by decide)
  have h10 := hf 1 0 (by decide); have h20 := hf 2 0 (by decide); have h21 := hf 2 1 (by decide)
  fin_cases c <;> simp [ofDet, ofCr, ofY, h01, h02, h12, h10, h20, h21] <;> ring

include hf in
/-- A pairwise orthogonal frame of nonzero vectors has nonzero determinant. -/
theorem frame_det_ne_zero (hne : ∀ i, 0 < ⟪f i, f i⟫) : det3 (f 0) (f 1) (f 2) ≠ 0 := by
  intro h
  have hsq := frame_sq hf
  rw [h] at hsq
  have := mul_pos (mul_pos (hne 0) (hne 1)) (hne 2)
  nlinarith

end frame

/-! ### Frames from tied edges at a corner -/

/-- Three pairwise right-angled edges at a corner `x v`, as an orthogonal frame
`f c = x (e c) - x v`. -/
theorem cornerFrame_orth {n : ℕ} (x : Fin n → ℝ³) (v : Fin n) (e : Fin 3 → Fin n)
    (h01 : ⟪x (e 0) - x v, x (e 1) - x v⟫ = 0) (h02 : ⟪x (e 0) - x v, x (e 2) - x v⟫ = 0)
    (h12 : ⟪x (e 1) - x v, x (e 2) - x v⟫ = 0) :
    ∀ i j : Fin 3, i ≠ j → ⟪x (e i) - x v, x (e j) - x v⟫ = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h01 | exact h02 | exact h12 |
    (rw [real_inner_comm]; first | exact h01 | exact h02 | exact h12)

/-- Nonzero edges: positive squared lengths (only distinctness of the three edge ends from `v`,
as points, is needed). -/
theorem cornerFrame_pos {n : ℕ} (x : Fin n → ℝ³) (v : Fin n) (e : Fin 3 → Fin n)
    (hne : ∀ i, x (e i) ≠ x v) (i : Fin 3) : 0 < ⟪x (e i) - x v, x (e i) - x v⟫ :=
  real_inner_self_pos.mpr (sub_ne_zero.mpr (hne i))

/-! ### Facet normals against a frame axis -/

section facets
variable {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

theorem facet_inner_zero (F : S0xFac m S x) (t : Fin m) {i j : Fin n}
    (hi : i ∈ S t) (hj : j ∈ S t) : ⟪F.N t, x i - x j⟫ = 0 := by
  rw [F.inner_sub, F.zero t i hi, F.zero t j hj]; simp

theorem facet_inner_neg (F : S0xFac m S x) (t : Fin m) {i j : Fin n}
    (hi : i ∉ S t) (hj : j ∈ S t) : ⟪F.N t, x i - x j⟫ < 0 := by
  rw [F.inner_sub, F.zero t j hj]; simpa using F.neg t i hi

theorem facet_inner_pos (F : S0xFac m S x) (t : Fin m) {i j : Fin n}
    (hi : i ∈ S t) (hj : j ∉ S t) : 0 < ⟪F.N t, x i - x j⟫ := by
  rw [F.inner_sub, F.zero t i hi]; simpa using F.neg t j hj

/-- Facet normal against the frame axis `f c`, metric-free: three vertices `p q r` of facet `t`,
an off vertex `s`. -/
theorem facet_axis (F : S0xFac m S x) {f : Fin 3 → ℝ³} (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫ = 0)
    (c : Fin 3) (t : Fin m) {p q r s : Fin n}
    (hp : p ∈ S t) (hq : q ∈ S t) (hr : r ∈ S t) :
    ⟪F.N t, f c⟫ * ofDet f (x q - x p) (x s - x p) (x r - x p) =
      -⟪F.N t, x s - x p⟫ * ⟪f c, f c⟫ * ofCr f c (x q - x p) (x r - x p) := by
  have h1 : ⟪F.N t, x q - x p⟫ = 0 := facet_inner_zero F t hq hp
  have h2 : ⟪F.N t, x r - x p⟫ = 0 := facet_inner_zero F t hr hp
  have key := det3_mul_inner_eq h1 h2 (w := x s - x p) (w' := f c)
  have hr' := det3_row hf c (x q - x p) (x r - x p)
  have hd := det3_mul_ofDet f (x q - x p) (x s - x p) (x r - x p)
  have hd2 : det3 (x q - x p) (f c) (x r - x p) = -det3 (x q - x p) (x r - x p) (f c) := by
    simp only [det3_expand]; ring
  rw [← hd]
  calc ⟪F.N t, f c⟫ * (det3 (x q - x p) (x s - x p) (x r - x p) * det3 (f 0) (f 1) (f 2))
      = (det3 (x q - x p) (x s - x p) (x r - x p) * ⟪F.N t, f c⟫) * det3 (f 0) (f 1) (f 2) := by ring
    _ = (det3 (x q - x p) (f c) (x r - x p) * ⟪F.N t, x s - x p⟫) * det3 (f 0) (f 1) (f 2) := by
        rw [key]
    _ = _ := by rw [hd2]; linear_combination (-⟪F.N t, x s - x p⟫) * hr'

theorem facet_axis_pos (F : S0xFac m S x) {f : Fin 3 → ℝ³} (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫ = 0)
    (c : Fin 3) (hL : 0 < ⟪f c, f c⟫) (t : Fin m) {p q r s : Fin n}
    (hp : p ∈ S t) (hq : q ∈ S t) (hr : r ∈ S t) (hs : s ∉ S t)
    (h : 0 < ofCr f c (x q - x p) (x r - x p) * ofDet f (x q - x p) (x s - x p) (x r - x p)) :
    0 < ⟪F.N t, f c⟫ := by
  have key := facet_axis F hf c t (s := s) hp hq hr
  have hz := facet_inner_neg F t hs hp
  have hK : 0 < -⟪F.N t, x s - x p⟫ * ⟪f c, f c⟫ := mul_pos (by linarith) hL
  have h3 : ⟪F.N t, f c⟫ * ofDet f (x q - x p) (x s - x p) (x r - x p) ^ 2 =
      (-⟪F.N t, x s - x p⟫ * ⟪f c, f c⟫) * (ofCr f c (x q - x p) (x r - x p) *
        ofDet f (x q - x p) (x s - x p) (x r - x p)) := by
    linear_combination (ofDet f (x q - x p) (x s - x p) (x r - x p)) * key
  by_contra hn; push Not at hn
  have := mul_nonpos_of_nonpos_of_nonneg hn
    (sq_nonneg (ofDet f (x q - x p) (x s - x p) (x r - x p)))
  have := mul_pos hK h
  linarith

theorem facet_axis_neg (F : S0xFac m S x) {f : Fin 3 → ℝ³} (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫ = 0)
    (c : Fin 3) (hL : 0 < ⟪f c, f c⟫) (t : Fin m) {p q r s : Fin n}
    (hp : p ∈ S t) (hq : q ∈ S t) (hr : r ∈ S t) (hs : s ∉ S t)
    (h : ofCr f c (x q - x p) (x r - x p) * ofDet f (x q - x p) (x s - x p) (x r - x p) < 0) :
    ⟪F.N t, f c⟫ < 0 := by
  have key := facet_axis F hf c t (s := s) hp hq hr
  have hz := facet_inner_neg F t hs hp
  have hK : 0 < -⟪F.N t, x s - x p⟫ * ⟪f c, f c⟫ := mul_pos (by linarith) hL
  have h3 : ⟪F.N t, f c⟫ * ofDet f (x q - x p) (x s - x p) (x r - x p) ^ 2 =
      (-⟪F.N t, x s - x p⟫ * ⟪f c, f c⟫) * (ofCr f c (x q - x p) (x r - x p) *
        ofDet f (x q - x p) (x s - x p) (x r - x p)) := by
    linear_combination (ofDet f (x q - x p) (x s - x p) (x r - x p)) * key
  by_contra hn; push Not at hn
  have := mul_nonneg hn (sq_nonneg (ofDet f (x q - x p) (x s - x p) (x r - x p)))
  have := mul_pos hK (neg_pos.mpr h)
  nlinarith

end facets

/-- **Axis split at an orthogonal frame, metric-free.**  `f` is any pairwise orthogonal frame of
nonzero vectors (for example three pairwise right-angled edges at a corner).  The lex view
`(s1 f_c, s2 f_{c+1}, s3 f_{c+2})` has depth rows `σ * (f_c coordinate) * (2x2 cross)` that are
polynomial in the frame coordinates, so a split certificate whose rows and facet patterns hold as
shape inequalities gives `SplitAny F` for every metric with the orthogonality. -/
theorem splitAny_of_orthoFrame {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (f : Fin 3 → ℝ³) (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫ = 0)
    (hpos : ∀ i, 0 < ⟪f i, f i⟫)
    (c c1 c2 : Fin 3) (hc1 : c + 1 = c1) (hc2 : c + 2 = c2)
    (s1 s2 s3 : ℝ) (hs1 : s1 ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (cyc : ZMod k → Fin n) (hc : Function.Injective cyc)
    (pat : Fin m → Bool) (hcyc : S0xCycOK S cyc pat)
    (hfac : ∀ t : Fin m,
      LexPos3 (if pat t then s1 * ⟪F.N t, f c⟫ else -(s1 * ⟪F.N t, f c⟫))
              (if pat t then s2 * ⟪F.N t, f c1⟫ else -(s2 * ⟪F.N t, f c1⟫))
              (if pat t then s3 * ⟪F.N t, f c2⟫ else -(s3 * ⟪F.N t, f c2⟫)))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ)
    (hrows : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc →
      0 < σ * ofY f (x (cyc j) - x (cyc cc)) c *
        ofCr f c (x (cyc (i + 1)) - x (cyc i)) (x (cyc (a + 1)) - x (cyc a))) :
    SplitAny F := by
  subst hc1 hc2
  have hΔ : det3 (f 0) (f 1) (f 2) ≠ 0 := frame_det_ne_zero hf hpos
  refine splitAny_of_viewVectors F (f c) (f (c + 1)) (f (c + 2)) s1 s2 s3 hk cyc hc
    pat hcyc hfac a cc hca hca1 (σ * det3 (f 0) (f 1) (f 2)) ?_
  intro i hi j hj hjc
  have h := hrows i hi j hj hjc
  have hD : ofY f (x (cyc j) - x (cyc cc)) c ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  refine ⟨s1 * ofY f (x (cyc j) - x (cyc cc)) c, Or.inl ?_, Or.inl ?_⟩
  · have : ⟪x (cyc j) - x (cyc cc), f c⟫ = ofY f (x (cyc j) - x (cyc cc)) c := rfl
    rw [this]
    have := mul_self_pos.mpr (mul_ne_zero hs1 hD); nlinarith
  · have hr := det3_row hf c (x (cyc (i + 1)) - x (cyc i)) (x (cyc (a + 1)) - x (cyc a))
    have key : σ * det3 (f 0) (f 1) (f 2) * (s1 * ofY f (x (cyc j) - x (cyc cc)) c) *
        (s1 * det3 (x (cyc (i + 1)) - x (cyc i)) (x (cyc (a + 1)) - x (cyc a)) (f c)) =
        s1 ^ 2 * ⟪f c, f c⟫ * (σ * ofY f (x (cyc j) - x (cyc cc)) c *
        ofCr f c (x (cyc (i + 1)) - x (cyc i)) (x (cyc (a + 1)) - x (cyc a))) := by
      linear_combination (σ * s1 ^ 2 * ofY f (x (cyc j) - x (cyc cc)) c) * hr
    rw [key]
    have : 0 < s1 ^ 2 := by positivity
    have := hpos c
    positivity

end Minimality.Gen

#print axioms Minimality.Gen.splitAny_of_orthoFrame
#print axioms Minimality.Gen.facet_axis_pos
#print axioms Minimality.Gen.facet_axis_neg
#print axioms Minimality.Gen.edgeInst_splitAny
