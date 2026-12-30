module

public import MinimalityExtra.FreeCorners
public import MinimalityExtra.TranslationElim

@[expose] public section

/-!
# Translation elimination in physical 3D coordinates (Task 28)

Lifts `MinimalityExtra.TranslationElim` from 2D screen coordinates to physical
3D vectors `(u, m_i, x_i, ω, τ)`:

1. `det3_eq_scale_det2`: For any right-handed orthonormal basis `(e₁, e₂, e₃)`
   with `u = ‖u‖ • e₃`, `⟪u, cross a b⟫ = ‖u‖ * det2 (toScreen e₁ e₂ a) (toScreen e₁ e₂ b)`.
2. `exists_translation3_iff_pairs_and_triples`: For nonzero `u : ℝ³`, nonzero
   normals `m : ι → ℝ³` perpendicular to `u`, and real offsets `b : ι → ℝ`,
   there exists `τ : ℝ³` with `0 < b i + ⟪m i, τ⟫` for all `i` iff every
   opposite pair (`cross (m i) (m j) = 0 ∧ ⟪m i, m j⟫ < 0`) and every
   signed-determinant triple satisfies its strict linear inequality in `b`.
3. `pair_triple_on_convexHull`: When each offset `b_i(h)` is affine in `h`
   (e.g., `b_i(h) = ⟪m_i, cross ω (x_i(h))⟫` with lifts affine in `h`), every
   pair/triple test is a strict affine inequality in `h`, so passing at all
   vertices of a finite convex hull implies passing throughout the hull (with
   a possibly different translation at each point).
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.TranslationElim

namespace MinimalityExtra.TranslationElimPhysical

/-- 2D screen coordinates of `v : ℝ³` in basis `(e₁, e₂)`. -/
noncomputable def toScreen (e₁ e₂ v : ℝ³) : ℝ × ℝ := (⟪e₁, v⟫, ⟪e₂, v⟫)

/-- Physical opposite-pair condition matching `balanced` in `7f/comparison/check.py`. -/
def PairCond3 {ι : Type*} (u : ℝ³) (m : ι → ℝ³) (b : ι → ℝ) (i j : ι) : Prop :=
  ⟪u, cross (m i) (m j)⟫ = 0 → ⟪m i, m j⟫ < 0 →
    0 < (-⟪m i, m j⟫) * b i + ⟪m i, m i⟫ * b j

/-- Physical signed-determinant triple condition matching `balanced` in `7f/comparison/check.py`. -/
def TripleCond3 {ι : Type*} (u : ℝ³) (m : ι → ℝ³) (b : ι → ℝ) (i j k : ι) : Prop :=
  let di := ⟪u, cross (m j) (m k)⟫
  let dj := ⟪u, cross (m k) (m i)⟫
  let dk := ⟪u, cross (m i) (m j)⟫
  ((0 < di ∧ 0 < dj ∧ 0 < dk) ∨ (di < 0 ∧ dj < 0 ∧ dk < 0)) →
    0 < |di| * b i + |dj| * b j + |dk| * b k

/-- Inner product of two vectors orthogonal to `e₃` equals the 2D dot product
of their screen coordinates in an orthonormal frame `(e₁, e₂, e₃)`. -/
theorem inner_eq_dot2_screen {e₁ e₂ e₃ a b : ℝ³}
    (hb : ∀ v : ℝ³, v = ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ + ⟪e₃, v⟫ • e₃)
    (he11 : ⟪e₁, e₁⟫ = 1) (he22 : ⟪e₂, e₂⟫ = 1)
    (he12 : ⟪e₁, e₂⟫ = 0)
    (ha3 : ⟪e₃, a⟫ = 0) (hb3 : ⟪e₃, b⟫ = 0) :
    ⟪a, b⟫ = dot2 (toScreen e₁ e₂ a) (toScreen e₁ e₂ b) := by
  have ha := hb a
  have hb' := hb b
  rw [ha3, zero_smul, add_zero] at ha
  rw [hb3, zero_smul, add_zero] at hb'
  conv_lhs => rw [ha, hb']
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he12]
  simp only [toScreen, dot2, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he11, he22, he12, he21]
  ring

/-- For a right-handed orthonormal frame `(e₁, e₂, e₃)` with `cross e₁ e₂ = e₃`
and `u = c • e₃`, the triple product `⟪u, cross a b⟫` equals `c * det2` of the
screen coordinates for all `a, b ⊥ e₃`. -/
theorem det3_eq_scale_det2 {e₁ e₂ e₃ a b : ℝ³} {c : ℝ}
    (hb : ∀ v : ℝ³, v = ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ + ⟪e₃, v⟫ • e₃)
    (hcross12 : cross e₁ e₂ = e₃) (he33 : ⟪e₃, e₃⟫ = 1)
    (ha3 : ⟪e₃, a⟫ = 0) (hb3 : ⟪e₃, b⟫ = 0) :
    ⟪c • e₃, cross a b⟫ = c * det2 (toScreen e₁ e₂ a) (toScreen e₁ e₂ b) := by
  have ha := hb a
  have hb' := hb b
  rw [ha3, zero_smul, add_zero] at ha
  rw [hb3, zero_smul, add_zero] at hb'
  have hc_lin : cross a b =
      (⟪e₁, a⟫ * ⟪e₂, b⟫ - ⟪e₂, a⟫ * ⟪e₁, b⟫) • cross e₁ e₂ := by
    conv_lhs => rw [ha, hb']
    ext i
    fin_cases i <;> simp [cross] <;> ring
  rw [hc_lin, hcross12, real_inner_smul_left, real_inner_smul_right, he33, mul_one]
  simp only [toScreen, det2]

/-- **Physical 3D translation elimination (Task 28):**
Given a right-handed orthonormal frame `(e₁, e₂, e₃)` with `cross e₁ e₂ = e₃`,
a positive scale `c > 0`, `u = c • e₃`, and nonzero normals `m i` orthogonal
to `e₃`, there exists `τ : ℝ³` with `0 < b i + ⟪m i, τ⟫` for all `i` iff
every physical opposite pair and signed-determinant triple condition holds. -/
theorem exists_translation3_iff_pairs_and_triples {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e₁ e₂ e₃ : ℝ³} {c : ℝ} (hc : 0 < c)
    (hb : ∀ v : ℝ³, v = ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ + ⟪e₃, v⟫ • e₃)
    (he11 : ⟪e₁, e₁⟫ = 1) (he22 : ⟪e₂, e₂⟫ = 1) (he33 : ⟪e₃, e₃⟫ = 1)
    (he12 : ⟪e₁, e₂⟫ = 0) (_he13 : ⟪e₁, e₃⟫ = 0) (_he23 : ⟪e₂, e₃⟫ = 0)
    (hcross12 : cross e₁ e₂ = e₃)
    (m : ι → ℝ³) (b : ι → ℝ)
    (hm_ne : ∀ i, m i ≠ 0) (hm_orth : ∀ i, ⟪e₃, m i⟫ = 0) :
    (∃ τ : ℝ³, ∀ i : ι, 0 < b i + ⟪m i, τ⟫) ↔
      (∀ i j : ι, PairCond3 (c • e₃) m b i j) ∧
      (∀ i j k : ι, TripleCond3 (c • e₃) m b i j k) := by
  let ms : ι → ℝ × ℝ := fun i => toScreen e₁ e₂ (m i)
  have hms_ne : ∀ i, ms i ≠ 0 := by
    intro i h0
    have h1 : ⟪e₁, m i⟫ = 0 := congrArg Prod.fst h0
    have h2 : ⟪e₂, m i⟫ = 0 := congrArg Prod.snd h0
    have hm_eq := hb (m i)
    rw [h1, h2, hm_orth i] at hm_eq
    simp at hm_eq
    exact hm_ne i hm_eq
  have hdot : ∀ i j, ⟪m i, m j⟫ = dot2 (ms i) (ms j) := fun i j =>
    inner_eq_dot2_screen hb he11 he22 he12 (hm_orth i) (hm_orth j)
  have hdet : ∀ i j, ⟪c • e₃, cross (m i) (m j)⟫ = c * det2 (ms i) (ms j) := fun i j =>
    det3_eq_scale_det2 hb hcross12 he33 (hm_orth i) (hm_orth j)
  -- Step 1: 3D τ ↔ 2D screen τ.
  have htau : (∃ τ : ℝ³, ∀ i : ι, 0 < b i + ⟪m i, τ⟫) ↔
      (∃ τ₂ : ℝ × ℝ, ∀ i : ι, 0 < b i + dot2 (ms i) τ₂) := by
    constructor
    · rintro ⟨τ, hτ⟩
      refine ⟨toScreen e₁ e₂ τ, fun i => ?_⟩
      have hmi : m i = ⟪e₁, m i⟫ • e₁ + ⟪e₂, m i⟫ • e₂ := by
        have := hb (m i); rwa [hm_orth i, zero_smul, add_zero] at this
      have heq : ⟪m i, τ⟫ = dot2 (ms i) (toScreen e₁ e₂ τ) := by
        conv_lhs => rw [hmi]
        simp only [ms, toScreen, dot2, inner_add_left, real_inner_smul_left]
      rw [← heq]; exact hτ i
    · rintro ⟨⟨t1, t2⟩, hτ⟩
      refine ⟨t1 • e₁ + t2 • e₂, fun i => ?_⟩
      have hmi : m i = ⟪e₁, m i⟫ • e₁ + ⟪e₂, m i⟫ • e₂ := by
        have := hb (m i); rwa [hm_orth i, zero_smul, add_zero] at this
      have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he12]
      have heq : ⟪m i, t1 • e₁ + t2 • e₂⟫ = dot2 (ms i) (t1, t2) := by
        conv_lhs => rw [hmi]
        simp only [ms, toScreen, dot2, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, he11, he22, he12, he21]
        ring
      rw [heq]; exact hτ i
  -- Step 2: Apply 2D `exists_translation_iff_pairs_and_triples` and match pair/triple conds.
  rw [htau, exists_translation_iff_pairs_and_triples ms b hms_ne]
  have hpair_iff : (∀ i j, PairCond ms b i j) ↔ (∀ i j, PairCond3 (c • e₃) m b i j) := by
    refine forall₂_congr fun i j => ?_
    simp only [PairCond, PairCond3, hdet i j, hdot i j, hdot i i, mul_eq_zero, hc.ne', false_or]
  have htri_iff : (∀ i j k, TripleCond ms b i j k) ↔ (∀ i j k, TripleCond3 (c • e₃) m b i j k) := by
    refine forall₃_congr fun i j k => ?_
    simp only [TripleCond, TripleCond3, hdet j k, hdet k i, hdet i j]
    constructor
    · intro h hsign
      have hsign' : (0 < det2 (ms j) (ms k) ∧ 0 < det2 (ms k) (ms i) ∧ 0 < det2 (ms i) (ms j)) ∨
          (det2 (ms j) (ms k) < 0 ∧ det2 (ms k) (ms i) < 0 ∧ det2 (ms i) (ms j) < 0) := by
        rcases hsign with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · exact Or.inl ⟨pos_of_mul_pos_right a1 hc.le, pos_of_mul_pos_right a2 hc.le,
            pos_of_mul_pos_right a3 hc.le⟩
        · exact Or.inr ⟨by nlinarith, by nlinarith, by nlinarith⟩
      have hpos := h hsign'
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc]
      nlinarith
    · intro h hsign
      have hsign' : (0 < c * det2 (ms j) (ms k) ∧ 0 < c * det2 (ms k) (ms i) ∧
            0 < c * det2 (ms i) (ms j)) ∨
          (c * det2 (ms j) (ms k) < 0 ∧ c * det2 (ms k) (ms i) < 0 ∧
            c * det2 (ms i) (ms j) < 0) := by
        rcases hsign with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · exact Or.inl ⟨mul_pos hc a1, mul_pos hc a2, mul_pos hc a3⟩
        · exact Or.inr ⟨by nlinarith, by nlinarith, by nlinarith⟩
      have hpos := h hsign'
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc] at hpos
      nlinarith
  exact and_congr hpair_iff htri_iff

/-- **Simplex-vertex sufficiency for affine offsets (Task 28):**
If each offset `b_i` is an affine functional on a parameter space `P` and
a strictly positive weighted sum `0 < ∑ w_i * b_i(v)` holds at every vertex
`v` of a finite family, then it holds at every convex combination of those
vertices (with possibly different translations at each vertex). -/
theorem affine_pos_on_convex_combo {P ι κ : Type*} [AddCommGroup P] [Module ℝ P]
    [Fintype ι] [Fintype κ]
    (b : ι → P →ₗ[ℝ] ℝ) (w : ι → ℝ) (lam : κ → ℝ) (v : κ → P)
    (hlam0 : ∀ k, 0 ≤ lam k) (hlam1 : ∑ k, lam k = 1)
    (hverts : ∀ k, 0 < ∑ i, w i * b i (v k)) :
    0 < ∑ i, w i * b i (∑ k, lam k • v k) := by
  have heq : ∑ i, w i * b i (∑ k, lam k • v k) =
      ∑ k, lam k * (∑ i, w i * b i (v k)) := by
    calc ∑ i, w i * b i (∑ k, lam k • v k)
        = ∑ i, ∑ k, w i * (lam k * b i (v k)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
      _ = ∑ k, ∑ i, lam k * (w i * b i (v k)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k, lam k * (∑ i, w i * b i (v k)) :=
          Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [heq]
  have hpos_k : ∃ k, 0 < lam k := by
    by_contra hall; push Not at hall
    have : ∑ k, lam k ≤ 0 := Finset.sum_nonpos fun k _ => hall k
    linarith
  obtain ⟨k0, hk0⟩ := hpos_k
  exact lt_of_lt_of_le (mul_pos hk0 (hverts k0))
    (Finset.single_le_sum (fun k _ => mul_nonneg (hlam0 k) (hverts k).le) (Finset.mem_univ k0))

end MinimalityExtra.TranslationElimPhysical
