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

/-- **Homogenized affine simplex-vertex sufficiency (Task 28):**
Includes an explicit constant term `c : ι → ℝ` (equivalent to homogenizing
`(h, 1)`): if `0 < ∑ i, w i * (b i (v k) + c i)` holds at every vertex `v k`,
then it holds at every convex combination `∑ k, lam k • v k`. -/
theorem affine_pos_on_convex_combo_const {P ι κ : Type*} [AddCommGroup P] [Module ℝ P]
    [Fintype ι] [Fintype κ]
    (b : ι → P →ₗ[ℝ] ℝ) (c : ι → ℝ) (w : ι → ℝ) (lam : κ → ℝ) (v : κ → P)
    (hlam0 : ∀ k, 0 ≤ lam k) (hlam1 : ∑ k, lam k = 1)
    (hverts : ∀ k, 0 < ∑ i, w i * (b i (v k) + c i)) :
    0 < ∑ i, w i * (b i (∑ k, lam k • v k) + c i) := by
  let bH : ι → (P × ℝ) →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun p => b i p.1 + p.2 * c i
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  have hcomb : ∑ k, lam k • (v k, (1 : ℝ)) = (∑ k, lam k • v k, (1 : ℝ)) :=
    Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum, hlam1])
  have hres := affine_pos_on_convex_combo bH w lam (fun k => (v k, (1 : ℝ))) hlam0 hlam1
    (fun k => by simpa [bH] using hverts k)
  rw [hcomb] at hres
  simpa [bH] using hres

/-- **Construct a right-handed orthonormal frame for any nonzero `u : ℝ³` (Task 28).** -/
theorem exists_right_handed_frame {u : ℝ³} (hu : u ≠ 0) :
    ∃ (e₁ e₂ e₃ : ℝ³) (c : ℝ),
      0 < c ∧ u = c • e₃ ∧
      (∀ v : ℝ³, v = ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ + ⟪e₃, v⟫ • e₃) ∧
      ⟪e₁, e₁⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 ∧ ⟪e₃, e₃⟫ = 1 ∧
      ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₃⟫ = 0 ∧ ⟪e₂, e₃⟫ = 0 ∧
      cross e₁ e₂ = e₃ := by
  have hi : ∀ a b : ℝ³, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  have hc : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set e₃ : ℝ³ := ‖u‖⁻¹ • u
  have he33 : ⟪e₃, e₃⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖e₃‖ = 1 by
      simp [e₃, norm_smul, inv_mul_cancel₀ hc.ne']]
    norm_num
  have huc : u = ‖u‖ • e₃ := by
    simp [e₃, smul_smul, mul_inv_cancel₀ hc.ne']
  have hcr0 : ∀ a b : ℝ³, cross a b 0 = a 1 * b 2 - a 2 * b 1 := fun _ _ => rfl
  have hcr1 : ∀ a b : ℝ³, cross a b 1 = a 2 * b 0 - a 0 * b 2 := fun _ _ => rfl
  have hcr2 : ∀ a b : ℝ³, cross a b 2 = a 0 * b 1 - a 1 * b 0 := fun _ _ => rfl
  have hlag : ∀ a b : ℝ³, ⟪cross a b, cross a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := fun a b => by
    rw [hi, hi, hi, hi, hcr0, hcr1, hcr2]; ring
  let r : ℝ³ := if |e₃ 0| < 1 / 2 then WithLp.toLp 2 ![1, 0, 0] else WithLp.toLp 2 ![0, 1, 0]
  have hr_ne : cross r e₃ ≠ 0 := by
    intro h0
    have hsq : ⟪cross r e₃, cross r e₃⟫ = 0 := by rw [h0, inner_zero_left]
    rw [hlag, he33, mul_one] at hsq
    have he3_sum : e₃ 0 ^ 2 + e₃ 1 ^ 2 + e₃ 2 ^ 2 = 1 := by
      have := he33; rw [hi] at this; linarith
    by_cases hsmall : |e₃ 0| < 1 / 2
    · have hr0 : r = WithLp.toLp 2 ![1, 0, 0] := by simp [r]; linarith
      rw [hr0, hi, hi] at hsq
      simp at hsq
      have : e₃ 0 ^ 2 = 1 := by linarith
      have : |e₃ 0| = 1 := by nlinarith [sq_abs (e₃ 0), abs_nonneg (e₃ 0)]
      linarith
    · have hr0 : r = WithLp.toLp 2 ![0, 1, 0] := by simp [r]; linarith
      rw [hr0, hi, hi] at hsq
      simp at hsq
      have h0ge : (1 / 2 : ℝ) ≤ |e₃ 0| := not_lt.mp hsmall
      have h0sq : (1 / 4 : ℝ) ≤ e₃ 0 ^ 2 := by nlinarith [sq_abs (e₃ 0)]
      nlinarith [sq_nonneg (e₃ 2)]
  have ha_pos : 0 < ‖cross r e₃‖ := norm_pos_iff.mpr hr_ne
  set e₁ : ℝ³ := ‖cross r e₃‖⁻¹ • cross r e₃
  have he11 : ⟪e₁, e₁⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖e₁‖ = 1 by
      simp [e₁, norm_smul, inv_mul_cancel₀ ha_pos.ne']]
    norm_num
  have he13 : ⟪e₁, e₃⟫ = 0 := by
    have hperp : ⟪cross r e₃, e₃⟫ = 0 := by rw [hi, hcr0, hcr1, hcr2]; ring
    exact (real_inner_smul_left _ _ _).trans (by rw [hperp, mul_zero])
  set e₂ : ℝ³ := cross e₃ e₁
  have he22 : ⟪e₂, e₂⟫ = 1 := by
    have he31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm, he13]
    rw [show e₂ = cross e₃ e₁ from rfl, hlag, he33, he11, he31]; norm_num
  have he12 : ⟪e₁, e₂⟫ = 0 := by
    rw [show e₂ = cross e₃ e₁ from rfl, hi, hcr0, hcr1, hcr2]; ring
  have he23 : ⟪e₂, e₃⟫ = 0 := by
    rw [show e₂ = cross e₃ e₁ from rfl, hi, hcr0, hcr1, hcr2]; ring
  have hcross12 : cross e₁ e₂ = e₃ := by
    have hcr : cross e₁ (cross e₃ e₁) = ⟪e₁, e₁⟫ • e₃ - ⟪e₁, e₃⟫ • e₁ := by
      ext i
      fin_cases i
      · change cross e₁ (cross e₃ e₁) 0 = ⟪e₁, e₁⟫ * e₃ 0 - ⟪e₁, e₃⟫ * e₁ 0
        rw [hcr0, hcr1, hcr2, hi, hi]; ring
      · change cross e₁ (cross e₃ e₁) 1 = ⟪e₁, e₁⟫ * e₃ 1 - ⟪e₁, e₃⟫ * e₁ 1
        rw [hcr1, hcr2, hcr0, hi, hi]; ring
      · change cross e₁ (cross e₃ e₁) 2 = ⟪e₁, e₁⟫ * e₃ 2 - ⟪e₁, e₃⟫ * e₁ 2
        rw [hcr2, hcr0, hcr1, hi, hi]; ring
    rw [show e₂ = cross e₃ e₁ from rfl, hcr, he11, he13, one_smul, zero_smul, sub_zero]
  have hbasis : ∀ v : ℝ³, v = ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ + ⟪e₃, v⟫ • e₃ := by
    intro v
    have hD : Minimality.det3 e₁ e₂ e₃ = 1 := by
      have : Minimality.det3 e₁ e₂ e₃ = ⟪cross e₁ e₂, e₃⟫ := by
        rw [Minimality.det3, hi, hi]
        simp only [Minimality.cross, cross, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two]
      rw [this, hcross12, he33]
    obtain ⟨x, y, z, hv⟩ :=
      Minimality.EdgeShadow.exists_coords (A := e₁) (B := e₂) (C := e₃) (by linarith) v
    have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he12]
    have he31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm, he13]
    have he32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm, he23]
    have hproj : ∀ (a : ℝ³),
        ⟪a, v⟫ = x * ⟪a, e₁⟫ + y * ⟪a, e₂⟫ + z * ⟪a, e₃⟫ := by
      intro a
      calc ⟪a, v⟫ = ⟪a, x • e₁ + y • e₂ + z • e₃⟫ := congrArg (⟪a, ·⟫) hv
        _ = ⟪a, x • e₁⟫ + ⟪a, y • e₂⟫ + ⟪a, z • e₃⟫ := by rw [inner_add_right, inner_add_right]
        _ = x * ⟪a, e₁⟫ + y * ⟪a, e₂⟫ + z * ⟪a, e₃⟫ := by simp only [real_inner_smul_right]
    have hx : ⟪e₁, v⟫ = x := by rw [hproj e₁, he11, he12, he13]; ring
    have hy : ⟪e₂, v⟫ = y := by rw [hproj e₂, he21, he22, he23]; ring
    have hz : ⟪e₃, v⟫ = z := by rw [hproj e₃, he31, he32, he33]; ring
    rw [hx, hy, hz]; exact hv
  exact ⟨e₁, e₂, e₃, ‖u‖, hc, huc, hbasis, he11, he22, he33, he12, he13, he23, hcross12⟩

/-- **Affine lift velocity offset (Task 28):**
When each corner lift `x i h = x0 i + linX i h` depends affinely on a
parameter `h : P`, the physical rotational velocity offset
`b i h = ⟪m i, cross ω (x i h)⟫` is an affine functional `bLin i h + bConst i`. -/
noncomputable def offsetLin {P ι : Type*} [AddCommGroup P] [Module ℝ P]
    (m : ι → ℝ³) (ω : ℝ³) (linX : ι → P →ₗ[ℝ] ℝ³) (i : ι) : P →ₗ[ℝ] ℝ where
  toFun h := ⟪m i, cross ω (linX i h)⟫
  map_add' h₁ h₂ := by
    rw [map_add]
    have hcr : cross ω (linX i h₁ + linX i h₂) =
        cross ω (linX i h₁) + cross ω (linX i h₂) := by
      ext c; fin_cases c <;> simp [cross] <;> ring
    rw [hcr, inner_add_right]
  map_smul' r h := by
    rw [map_smul]
    have hcr : cross ω (r • linX i h) = r • cross ω (linX i h) := by
      ext c; fin_cases c <;> simp [cross] <;> ring
    rw [hcr, real_inner_smul_right]; simp

/-- **Physical simplex theorem with translation free at each point (Task 28):**
For fixed nonzero view `u`, spin `ω`, nonzero normals `m i ⊥ u`, and affine
corner lifts `x i h = x0 i + linX i h`, if every vertex `v k` of a finite
family admits a translation `τ k` making all contacts `0 < ⟪m i, cross ω (x i (v k)) + τ k⟫`
strictly positive, then **every** convex combination `h = ∑ k, lam k • v k`
admits a translation `τ` (possibly depending on `h`) making all contacts
strictly positive. -/
theorem exists_translation3_on_convex_combo {P ι κ : Type*}
    [AddCommGroup P] [Module ℝ P]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {u : ℝ³} (hu : u ≠ 0) (ω : ℝ³)
    (m x0 : ι → ℝ³) (linX : ι → P →ₗ[ℝ] ℝ³)
    (hm_ne : ∀ i, m i ≠ 0) (hm_orth : ∀ i, ⟪u, m i⟫ = 0)
    (lam : κ → ℝ) (v : κ → P)
    (hlam0 : ∀ k, 0 ≤ lam k) (hlam1 : ∑ k, lam k = 1)
    (hverts : ∀ k, ∃ τ : ℝ³, ∀ i : ι,
      0 < ⟪m i, cross ω (x0 i + linX i (v k)) + τ⟫) :
    ∃ τ : ℝ³, ∀ i : ι,
      0 < ⟪m i, cross ω (x0 i + linX i (∑ k, lam k • v k)) + τ⟫ := by
  obtain ⟨e₁, e₂, e₃, c, hc, huc, hbasis, he11, he22, he33, he12, he13, he23, hcross12⟩ :=
    exists_right_handed_frame hu
  have hm_orth3 : ∀ i, ⟪e₃, m i⟫ = 0 := fun i => by
    have h := hm_orth i
    rw [huc, real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left hc.ne'
  let bL := offsetLin m ω linX
  let bC : ι → ℝ := fun i => ⟪m i, cross ω (x0 i)⟫
  have hb_eq : ∀ (h : P) (i : ι), ⟪m i, cross ω (x0 i + linX i h)⟫ = bL i h + bC i := by
    intro h i
    have hcr : cross ω (x0 i + linX i h) = cross ω (x0 i) + cross ω (linX i h) := by
      ext d; fin_cases d <;> simp [cross] <;> ring
    rw [hcr, inner_add_right]; simp only [bL, bC, offsetLin, LinearMap.coe_mk, AddHom.coe_mk]; ring
  have hcond_v : ∀ k,
      (∀ i j : ι, PairCond3 (c • e₃) m (fun i => bL i (v k) + bC i) i j) ∧
      (∀ i j l : ι, TripleCond3 (c • e₃) m (fun i => bL i (v k) + bC i) i j l) := by
    intro k
    rw [← exists_translation3_iff_pairs_and_triples hc hbasis he11 he22 he33 he12 he13 he23
      hcross12 m _ hm_ne hm_orth3]
    obtain ⟨τ, hτ⟩ := hverts k
    refine ⟨τ, fun i => ?_⟩
    rw [← hb_eq (v k) i, ← inner_add_right]
    exact hτ i
  have hrew : (∃ τ : ℝ³, ∀ i : ι,
      0 < ⟪m i, cross ω (x0 i + linX i (∑ k, lam k • v k)) + τ⟫) ↔
      (∃ τ : ℝ³, ∀ i : ι, 0 < (bL i (∑ k, lam k • v k) + bC i) + ⟪m i, τ⟫) := by
    refine exists_congr fun τ => forall_congr' fun i => ?_
    rw [inner_add_right, hb_eq]
  rw [hrew, exists_translation3_iff_pairs_and_triples hc hbasis he11 he22 he33 he12 he13 he23
    hcross12 m _ hm_ne hm_orth3]
  refine ⟨fun i j h1 h2 => ?_, fun i j l hs => ?_⟩
  · let w : Fin 2 → ℝ := ![-⟪m i, m j⟫, ⟪m i, m i⟫]
    let idx : Fin 2 → ι := ![i, j]
    have := affine_pos_on_convex_combo_const (fun a => bL (idx a)) (fun a => bC (idx a))
      w lam v hlam0 hlam1 (fun k => by
        have hp := (hcond_v k).1 i j h1 h2
        simpa [Fin.sum_univ_two, w, idx] using hp)
    simpa [Fin.sum_univ_two, w, idx] using this
  · let di := ⟪c • e₃, cross (m j) (m l)⟫
    let dj := ⟪c • e₃, cross (m l) (m i)⟫
    let dl := ⟪c • e₃, cross (m i) (m j)⟫
    let w : Fin 3 → ℝ := ![|di|, |dj|, |dl|]
    let idx : Fin 3 → ι := ![i, j, l]
    have := affine_pos_on_convex_combo_const (fun a => bL (idx a)) (fun a => bC (idx a))
      w lam v hlam0 hlam1 (fun k => by
        have ht := (hcond_v k).2 i j l hs
        simpa [Fin.sum_univ_three, w, idx, di, dj, dl] using ht)
    simpa [Fin.sum_univ_three, w, idx, di, dj, dl] using this

end MinimalityExtra.TranslationElimPhysical
