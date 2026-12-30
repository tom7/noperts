module

public import Mathlib
public import MinimalityLibrary.Farkas

@[expose] public section

/-!
# Eliminating translation with pairs and triples (Task 24)

For a finite family of nonzero 2D inward normals `m : ι → ℝ × ℝ` and real
offsets `b : ι → ℝ` (e.g., `b i = m i · (ω × x i)` for a fixed view, lifts,
and spin `ω`):

1. `exists_translation_iff_card_le_three`: By Helly's theorem in `ℝ × ℝ`,
   there exists `τ` with `0 < b i + dot2 (m i) τ` for all `i` iff this holds
   for every subset of size at most 3.
2. `exists_translation_subset_iff_no_balance`: By Gordan's lemma, a subset
   `I` admits such a `τ` iff every nonzero nonnegative combination on `I`
   with `∑ i ∈ I, lam i • m i = 0` has `0 < ∑ i ∈ I, lam i * b i`.
3. `exists_translation_iff_pairs_and_triples`: Checking only **opposite
   pairs** (`det2 (m i) (m j) = 0 ∧ dot2 (m i) (m j) < 0`) and
   **signed-determinant triples** (all three `det2`s strictly positive or all
   strictly negative) is necessary and sufficient — matching `balanced` in
   `7f/comparison/check.py`, including zero determinants, repeated directions,
   and families smaller than three.
-/

open MinimalityLibrary.Farkas

namespace MinimalityExtra.TranslationElim

/-- 2D dot product on `ℝ × ℝ`. -/
def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- 2D determinant `u₁v₂ - u₂v₁` on `ℝ × ℝ`. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- An opposite pair condition matching `balanced` in `7f/comparison/check.py`. -/
def PairCond {ι : Type*} (m : ι → ℝ × ℝ) (b : ι → ℝ) (i j : ι) : Prop :=
  det2 (m i) (m j) = 0 → dot2 (m i) (m j) < 0 →
    0 < (-dot2 (m i) (m j)) * b i + dot2 (m i) (m i) * b j

/-- A signed-determinant triple condition matching `balanced` in `7f/comparison/check.py`. -/
def TripleCond {ι : Type*} (m : ι → ℝ × ℝ) (b : ι → ℝ) (i j k : ι) : Prop :=
  let di := det2 (m j) (m k)
  let dj := det2 (m k) (m i)
  let dk := det2 (m i) (m j)
  ((0 < di ∧ 0 < dj ∧ 0 < dk) ∨ (di < 0 ∧ dj < 0 ∧ dk < 0)) →
    0 < |di| * b i + |dj| * b j + |dk| * b k

/-- Linear identity behind `balanced` for pairs. -/
theorem pair_balance_zero {u v : ℝ × ℝ} (hdet : det2 u v = 0) :
    (-dot2 u v) • u + dot2 u u • v = 0 := by
  ext <;> simp only [dot2, det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at hdet ⊢
  · linear_combination -u.2 * hdet
  · linear_combination u.1 * hdet

/-- Cramer's rule identity behind `balanced` for triples. -/
theorem triple_balance_zero (u v w : ℝ × ℝ) :
    det2 v w • u + det2 w u • v + det2 u v • w = 0 := by
  ext <;> simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> ring

private theorem dot2_self_pos {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < dot2 u u := by
  by_contra h
  push Not at h
  simp only [dot2] at h
  have h1 : u.1 = 0 := by nlinarith
  have h2 : u.2 = 0 := by nlinarith
  exact hu (Prod.ext h1 h2)

/-- Open half-plane `{τ | 0 < b + dot2 m τ}` is convex. -/
private theorem convex_open_halfplane (m : ℝ × ℝ) (b : ℝ) :
    Convex ℝ {τ : ℝ × ℝ | 0 < b + dot2 m τ} := by
  intro x hx y hy p q hp hq hpq
  simp only [Set.mem_ofPred_eq, dot2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have : b + (m.1 * (p * x.1 + q * y.1) + m.2 * (p * x.2 + q * y.2)) =
      p * (b + (m.1 * x.1 + m.2 * x.2)) + q * (b + (m.1 * y.1 + m.2 * y.2)) := by
    linear_combination -b * hpq
  rw [this]
  rcases eq_or_lt_of_le hp with rfl | hp'
  · have hq' : q = 1 := by linarith
    rw [hq', zero_mul, zero_add, one_mul]; exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos hp' hx) (mul_nonneg hq hy.le)

/-- **Helly reduction (Task 24, part 1):** Existence of `τ` making all
`b i + dot2 (m i) τ` strictly positive is equivalent to existence on every
subset of cardinality at most 3. -/
theorem exists_translation_iff_card_le_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ × ℝ) (b : ι → ℝ) :
    (∃ τ : ℝ × ℝ, ∀ i : ι, 0 < b i + dot2 (m i) τ) ↔
      ∀ I : Finset ι, I.card ≤ 3 → ∃ τ : ℝ × ℝ, ∀ i ∈ I, 0 < b i + dot2 (m i) τ := by
  constructor
  · rintro ⟨τ, hτ⟩ I _; exact ⟨τ, fun i _ => hτ i⟩
  · intro hsmall
    by_cases hcard_all : Fintype.card ι ≤ 3
    · obtain ⟨τ, hτ⟩ := hsmall Finset.univ (by simpa using hcard_all)
      exact ⟨τ, fun i => hτ i (Finset.mem_univ i)⟩
    · have hrank : Module.finrank ℝ (ℝ × ℝ) + 1 = 3 := by
        simp [Module.finrank_prod]
      have hconv : ∀ i ∈ (Finset.univ : Finset ι), Convex ℝ {τ : ℝ × ℝ | 0 < b i + dot2 (m i) τ} :=
        fun i _ => convex_open_halfplane (m i) (b i)
      obtain ⟨τ, hτ⟩ := Convex.helly_theorem' (𝕜 := ℝ) hconv (by
        intro J _ hJ
        rw [hrank] at hJ
        obtain ⟨τ, hτ⟩ := hsmall J hJ
        exact ⟨τ, Set.mem_iInter₂.mpr fun i hi => hτ i hi⟩)
      exact ⟨τ, fun i => Set.mem_iInter₂.mp hτ i (Finset.mem_univ i)⟩

/-- Linear map `(τ, t) ↦ dot2 m τ + b * t` on `(ℝ × ℝ) × ℝ`. -/
private def homogMap (m : ℝ × ℝ) (b : ℝ) : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun p := dot2 m p.1 + b * p.2
  map_add' p q := by
    simp only [dot2, Prod.fst_add, Prod.snd_add]; ring
  map_smul' c p := by
    simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

/-- **Gordan reduction (Task 24, part 2):** A subset `I` admits a translation
`τ` with `0 < b i + dot2 (m i) τ` for all `i ∈ I` iff every nonzero nonnegative
combination supported on `I` with `∑ i ∈ I, lam i • m i = 0` has
`0 < ∑ i ∈ I, lam i * b i`. -/
theorem exists_translation_subset_iff_no_balance {ι : Type*} [DecidableEq ι]
    (m : ι → ℝ × ℝ) (b : ι → ℝ) (I : Finset ι) :
    (∃ τ : ℝ × ℝ, ∀ i ∈ I, 0 < b i + dot2 (m i) τ) ↔
      ∀ lam : I → ℝ, (∀ i, 0 ≤ lam i) → (∃ i, 0 < lam i) →
        ∑ i : I, lam i • m i.1 = 0 → 0 < ∑ i : I, lam i * b i.1 := by
  constructor
  · rintro ⟨τ, hτ⟩ lam h0 ⟨i0, hi0⟩ hsum
    have hdot : ∑ i : I, lam i * dot2 (m i.1) τ = 0 := by
      have h1 : (∑ i : I, lam i • m i.1).1 = 0 := congrArg Prod.fst hsum
      have h2 : (∑ i : I, lam i • m i.1).2 = 0 := congrArg Prod.snd hsum
      have hs1 : ∑ i : I, lam i * (m i.1).1 = 0 := by simpa [Prod.fst_sum, smul_eq_mul] using h1
      have hs2 : ∑ i : I, lam i * (m i.1).2 = 0 := by simpa [Prod.snd_sum, smul_eq_mul] using h2
      calc ∑ i : I, lam i * dot2 (m i.1) τ
          = (∑ i : I, lam i * (m i.1).1) * τ.1 + (∑ i : I, lam i * (m i.1).2) * τ.2 := by
            simp only [dot2, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hs1, hs2]; ring
    have hpos : 0 < ∑ i : I, lam i * (b i.1 + dot2 (m i.1) τ) :=
      lt_of_lt_of_le (mul_pos hi0 (hτ i0.1 i0.2))
        (Finset.single_le_sum (fun i _ => mul_nonneg (h0 i) (hτ i.1 i.2).le) (Finset.mem_univ i0))
    have hsplit : ∑ i : I, lam i * (b i.1 + dot2 (m i.1) τ) =
        ∑ i : I, lam i * b i.1 + ∑ i : I, lam i * dot2 (m i.1) τ := by
      simp only [mul_add, Finset.sum_add_distrib]
    linarith
  · intro hnb
    -- Apply Gordan to `homogMap (m i) (b i)` for `i ∈ I` plus `t > 0`.
    let a : Option I → ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ
      | none => LinearMap.snd ℝ (ℝ × ℝ) ℝ
      | some i => homogMap (m i.1) (b i.1)
    have hno : ∀ c : Option I → ℝ, (∀ k, 0 ≤ c k) → ∑ k, c k • a k = 0 → ∀ k, c k = 0 := by
      intro c hc hsum
      have hsum_split : c none • a none + ∑ i : I, c (some i) • a (some i) = 0 := by
        simpa [Fintype.sum_option] using hsum
      have hm_zero : ∑ i : I, c (some i) • m i.1 = 0 := by
        ext
        · have := LinearMap.congr_fun hsum_split ((1, 0), 0)
          simpa [a, homogMap, dot2, LinearMap.sum_apply, smul_eq_mul, Prod.fst_sum] using this
        · have := LinearMap.congr_fun hsum_split ((0, 1), 0)
          simpa [a, homogMap, dot2, LinearMap.sum_apply, smul_eq_mul, Prod.snd_sum] using this
      have hb_zero : c none + ∑ i : I, c (some i) * b i.1 = 0 := by
        have := LinearMap.congr_fun hsum_split ((0, 0), 1)
        simpa [a, homogMap, dot2, LinearMap.sum_apply, smul_eq_mul] using this
      have hs_zero : ∀ i : I, c (some i) = 0 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨i0, hi0⟩ := hnot
        have hi0_pos : 0 < c (some i0) := lt_of_le_of_ne (hc (some i0)) (Ne.symm hi0)
        have hpos := hnb (fun i => c (some i)) (fun i => hc (some i)) ⟨i0, hi0_pos⟩ hm_zero
        linarith [hc none]
      have hn_zero : c none = 0 := by
        simp [hs_zero] at hb_zero; exact hb_zero
      intro k; cases k with
      | none => exact hn_zero
      | some i => exact hs_zero i
    obtain ⟨⟨τ, t⟩, hpos⟩ := gordan a hno
    have ht : 0 < t := by simpa [a] using hpos none
    refine ⟨(τ.1 / t, τ.2 / t), fun i hi => ?_⟩
    have hi_pos : 0 < dot2 (m i) τ + b i * t := by
      simpa [a, homogMap] using hpos (some ⟨i, hi⟩)
    have heq : b i + dot2 (m i) (τ.1 / t, τ.2 / t) = (dot2 (m i) τ + b i * t) / t := by
      simp only [dot2]; field_simp [ht.ne']; ring
    rw [heq]
    exact div_pos hi_pos ht

/-- Any two-row positive balance implies the `PairCond`. -/
private theorem balance_two_pos {ι : Type*} {m : ι → ℝ × ℝ} {b : ι → ℝ} {i j : ι}
    (hpair : PairCond m b i j) (hmi : m i ≠ 0)
    {li lj : ℝ} (hli : 0 < li) (hlj : 0 < lj)
    (hbal : li • m i + lj • m j = 0) :
    0 < li * b i + lj * b j := by
  have h1 : li * (m i).1 + lj * (m j).1 = 0 := by
    simpa [smul_eq_mul] using congrArg Prod.fst hbal
  have h2 : li * (m i).2 + lj * (m j).2 = 0 := by
    simpa [smul_eq_mul] using congrArg Prod.snd hbal
  have hdet : det2 (m i) (m j) = 0 := by
    have : lj * det2 (m i) (m j) = 0 := by
      simp only [det2]
      linear_combination (m i).1 * h2 - (m i).2 * h1
    exact (mul_eq_zero.mp this).resolve_left hlj.ne'
  have hpii : 0 < dot2 (m i) (m i) := dot2_self_pos hmi
  have hdot_eq : lj * dot2 (m i) (m j) = -li * dot2 (m i) (m i) := by
    simp only [dot2]
    linear_combination (m i).1 * h1 + (m i).2 * h2
  have hdot_neg : dot2 (m i) (m j) < 0 := by nlinarith
  have hpc := hpair hdet hdot_neg
  have hscale : 0 < li / (-dot2 (m i) (m j)) := div_pos hli (by linarith)
  have hlj_eq : lj = (li / (-dot2 (m i) (m j))) * dot2 (m i) (m i) := by
    field_simp [hdot_neg.ne]; linarith
  have hli_eq : li = (li / (-dot2 (m i) (m j))) * (-dot2 (m i) (m j)) := by
    field_simp [hdot_neg.ne]
  rw [hli_eq, hlj_eq]
  nlinarith

/-- Any three-row positive balance implies positivity of `∑ l * b` from
`PairCond` and `TripleCond` (covering collinear/zero-determinant cases too). -/
private theorem balance_three_pos {ι : Type*} {m : ι → ℝ × ℝ} {b : ι → ℝ} {i j k : ι}
    (hpair : ∀ x y, PairCond m b x y)
    (htri : TripleCond m b i j k)
    (hmi : m i ≠ 0) (hmj : m j ≠ 0) (hmk : m k ≠ 0)
    {li lj lk : ℝ} (hli : 0 < li) (hlj : 0 < lj) (hlk : 0 < lk)
    (hbal : li • m i + lj • m j + lk • m k = 0) :
    0 < li * b i + lj * b j + lk * b k := by
  have h1 : li * (m i).1 + lj * (m j).1 + lk * (m k).1 = 0 := by
    simpa [smul_eq_mul] using congrArg Prod.fst hbal
  have h2 : li * (m i).2 + lj * (m j).2 + lk * (m k).2 = 0 := by
    simpa [smul_eq_mul] using congrArg Prod.snd hbal
  set di := det2 (m j) (m k)
  set dj := det2 (m k) (m i)
  set dk := det2 (m i) (m j)
  -- Clean determinant proportionality: `li * dj = lj * di`, `lj * dk = lk * dj`, `lk * di = li * dk`.
  have p_ij : li * dj = lj * di := by
    have : li * det2 (m i) (m k) + lj * det2 (m j) (m k) = 0 := by
      simp only [det2]; linear_combination (m k).2 * h1 - (m k).1 * h2
    simp only [di, dj, det2] at this ⊢; linarith
  have p_jk : lj * dk = lk * dj := by
    have : lj * det2 (m j) (m i) + lk * det2 (m k) (m i) = 0 := by
      simp only [det2]; linear_combination (m i).2 * h1 - (m i).1 * h2
    simp only [dj, dk, det2] at this ⊢; linarith
  by_cases hdi0 : di = 0
  · -- All three determinants are zero (collinear vectors).
    have hdj0 : dj = 0 := by
      have : li * dj = 0 := by rw [hdi0, mul_zero] at p_ij; exact p_ij
      exact (mul_eq_zero.mp this).resolve_left hli.ne'
    have hdk0 : dk = 0 := by
      have : lj * dk = 0 := by rw [hdj0, mul_zero] at p_jk; exact p_jk
      exact (mul_eq_zero.mp this).resolve_left hlj.ne'
    have hdk_pos : 0 < dot2 (m k) (m k) := dot2_self_pos hmk
    have col : ∀ x : ι, det2 (m x) (m k) = 0 →
        m x = (dot2 (m x) (m k) / dot2 (m k) (m k)) • m k := fun x hdx => by
      have hne : dot2 (m k) (m k) ≠ 0 := hdk_pos.ne'
      ext
      · simp only [Prod.smul_fst, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hne]
        simp only [dot2, det2] at hdx ⊢
        linear_combination (m k).2 * hdx
      · simp only [Prod.smul_snd, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hne]
        simp only [dot2, det2] at hdx ⊢
        linear_combination -(m k).1 * hdx
    set α := dot2 (m i) (m k) / dot2 (m k) (m k)
    set β := dot2 (m j) (m k) / dot2 (m k) (m k)
    have hmi_col : m i = α • m k := col i (by simp only [dj, det2] at hdj0 ⊢; linarith)
    have hmj_col : m j = β • m k := col j hdi0
    have hαne : α ≠ 0 := by intro h; rw [h, zero_smul] at hmi_col; exact hmi hmi_col
    have hβne : β ≠ 0 := by intro h; rw [h, zero_smul] at hmj_col; exact hmj hmj_col
    have hcoeff : li * α + lj * β + lk = 0 := by
      have hsum_k : (li * α + lj * β + lk) • m k = 0 := by
        rw [hmi_col, hmj_col] at hbal
        simpa [add_smul, smul_smul] using hbal
      exact (smul_eq_zero.mp hsum_k).resolve_right hmk
    -- Case split on signs of α, β: at least one is negative.
    rcases lt_or_gt_of_ne hαne with hαneg | hαpos
    · rcases lt_or_gt_of_ne hβne with hβneg | hβpos
      · -- α < 0, β < 0: decompose into opposite pairs (i, k) and (j, k).
        have hik : 0 < li * b i + (-li * α) * b k :=
          balance_two_pos (hpair i k) hmi hli (by nlinarith) (by rw [hmi_col]; module)
        have hjk : 0 < lj * b j + (-lj * β) * b k :=
          balance_two_pos (hpair j k) hmj hlj (by nlinarith) (by rw [hmj_col]; module)
        have hlk_split : (-li * α) + (-lj * β) = lk := by linarith
        rw [← hlk_split]
        linarith
      · -- α < 0, β > 0: decompose into opposite pairs (i, j) and (i, k).
        have hij : 0 < (-lj * β / α) * b i + lj * b j :=
          balance_two_pos (hpair i j) hmi (div_pos_of_neg_of_neg (by nlinarith) hαneg) hlj (by
            rw [hmi_col, hmj_col]
            have : (-lj * β / α) * α + lj * β = 0 := by field_simp [hαne]; ring
            simpa [add_smul, smul_smul] using congrArg (· • m k) this)
        have hik : 0 < (-lk / α) * b i + lk * b k :=
          balance_two_pos (hpair i k) hmi (div_pos_of_neg_of_neg (by linarith) hαneg) hlk (by
            rw [hmi_col]
            have : (-lk / α) * α + lk = 0 := by field_simp [hαne]; ring
            simpa [add_smul, smul_smul] using congrArg (· • m k) this)
        have hli_split : (-lj * β / α) + (-lk / α) = li := by
          field_simp [hαne]; linarith
        rw [← hli_split]
        linarith
    · -- α > 0, so β < 0 (since li*α + lj*β + lk = 0 and li, lj, lk > 0).
      have hβneg : β < 0 := by nlinarith
      have hij : 0 < li * b i + (-li * α / β) * b j :=
        balance_two_pos (hpair i j) hmi hli (div_pos_of_neg_of_neg (by nlinarith) hβneg) (by
          rw [hmi_col, hmj_col]
          have : li * α + (-li * α / β) * β = 0 := by field_simp [hβne]; ring
          simpa [add_smul, smul_smul] using congrArg (· • m k) this)
      have hjk : 0 < (-lk / β) * b j + lk * b k :=
        balance_two_pos (hpair j k) hmj (div_pos_of_neg_of_neg (by linarith) hβneg) hlk (by
          rw [hmj_col]
          have : (-lk / β) * β + lk = 0 := by field_simp [hβne]; ring
          simpa [add_smul, smul_smul] using congrArg (· • m k) this)
      have hlj_split : (-li * α / β) + (-lk / β) = lj := by
        field_simp [hβne]; linarith
      rw [← hlj_split]
      linarith
  · -- Nonzero determinant: all three determinants share the same strict sign.
    rcases lt_or_gt_of_ne hdi0 with hdi_neg | hdi_pos
    · have hdj_neg : dj < 0 := by nlinarith
      have hdk_neg : dk < 0 := by nlinarith
      have htc := htri (Or.inr ⟨hdi_neg, hdj_neg, hdk_neg⟩)
      rw [abs_of_neg hdi_neg, abs_of_neg hdj_neg, abs_of_neg hdk_neg] at htc
      have hs_pos : 0 < li / (-di) := div_pos hli (by linarith)
      have hlj_eq : lj = (li / (-di)) * (-dj) := by field_simp [hdi_neg.ne]; linarith
      have hlk_eq : lk = (li / (-di)) * (-dk) := by
        field_simp [hdi_neg.ne]
        have : li * dk = lk * di := by nlinarith
        linarith
      have hli_eq : li = (li / (-di)) * (-di) := by field_simp [hdi_neg.ne]
      rw [hli_eq, hlj_eq, hlk_eq]
      nlinarith
    · have hdj_pos : 0 < dj := by nlinarith
      have hdk_pos : 0 < dk := by nlinarith
      have htc := htri (Or.inl ⟨hdi_pos, hdj_pos, hdk_pos⟩)
      rw [abs_of_pos hdi_pos, abs_of_pos hdj_pos, abs_of_pos hdk_pos] at htc
      have hs_pos : 0 < li / di := div_pos hli hdi_pos
      have hlj_eq : lj = (li / di) * dj := by field_simp [hdi_pos.ne']; linarith
      have hlk_eq : lk = (li / di) * dk := by
        field_simp [hdi_pos.ne']
        have : li * dk = lk * di := by nlinarith
        linarith
      have hli_eq : li = (li / di) * di := by field_simp [hdi_pos.ne']
      rw [hli_eq, hlj_eq, hlk_eq]
      nlinarith

/-- **Main theorem (Task 24):** For nonzero 2D normals `m`, there exists a
translation `τ` with `0 < b i + dot2 (m i) τ` for every `i` if and only if
every opposite pair and every signed-determinant triple satisfies its strict
linear inequality in `b`. -/
theorem exists_translation_iff_pairs_and_triples {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ × ℝ) (b : ι → ℝ) (hm : ∀ i, m i ≠ 0) :
    (∃ τ : ℝ × ℝ, ∀ i : ι, 0 < b i + dot2 (m i) τ) ↔
      (∀ i j : ι, PairCond m b i j) ∧ (∀ i j k : ι, TripleCond m b i j k) := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun i j hdet hdot => ?_, fun i j k hd => ?_⟩
    · have hbal := pair_balance_zero hdet
      have hdot_zero : (-dot2 (m i) (m j)) * dot2 (m i) τ + dot2 (m i) (m i) * dot2 (m j) τ = 0 := by
        have h1 := congrArg Prod.fst hbal
        have h2 := congrArg Prod.snd hbal
        simp only [dot2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at h1 h2 ⊢
        linear_combination τ.1 * h1 + τ.2 * h2
      have hp1 : 0 < (-dot2 (m i) (m j)) * (b i + dot2 (m i) τ) :=
        mul_pos (by linarith) (hτ i)
      have hp2 : 0 < dot2 (m i) (m i) * (b j + dot2 (m j) τ) :=
        mul_pos (dot2_self_pos (hm i)) (hτ j)
      linarith
    · set di := det2 (m j) (m k)
      set dj := det2 (m k) (m i)
      set dk := det2 (m i) (m j)
      have hbal := triple_balance_zero (m i) (m j) (m k)
      have hdot_zero : di * dot2 (m i) τ + dj * dot2 (m j) τ + dk * dot2 (m k) τ = 0 := by
        have h1 := congrArg Prod.fst hbal
        have h2 := congrArg Prod.snd hbal
        simp only [dot2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at h1 h2 ⊢
        linear_combination τ.1 * h1 + τ.2 * h2
      rcases hd with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
      · rw [abs_of_pos hi, abs_of_pos hj, abs_of_pos hk]
        nlinarith [hτ i, hτ j, hτ k]
      · rw [abs_of_neg hi, abs_of_neg hj, abs_of_neg hk]
        nlinarith [hτ i, hτ j, hτ k]
  · rintro ⟨hpair, htri⟩
    rw [exists_translation_iff_card_le_three]
    intro I hcard
    rw [exists_translation_subset_iff_no_balance]
    intro lam h0 ⟨i0, hi0⟩ hsum
    -- Filter to strictly positive weights `S ⊆ I`.
    set S : Finset I := Finset.univ.filter (fun i => 0 < lam i)
    have hS_ne : S.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
    have hS_card : S.card ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using hcard)
    have hsum_S : ∑ i ∈ S, lam i • m i.1 = 0 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hli0 : lam i = 0 :=
        le_antisymm (not_lt.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (h0 i)
      simp [hli0]
    have hsum_b : ∑ i : I, lam i * b i.1 = ∑ i ∈ S, lam i * b i.1 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hli0 : lam i = 0 :=
        le_antisymm (not_lt.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (h0 i)
      simp [hli0]
    rw [hsum_b]
    have hpos_mem : ∀ x ∈ S, 0 < lam x := fun x hx => (Finset.mem_filter.mp hx).2
    have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
      have := hS_ne.card_pos; omega
    rcases hcases with h1 | h2 | h3
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      rw [hx, Finset.sum_singleton] at hsum_S
      have hpx : 0 < lam x := hpos_mem x (by rw [hx]; simp)
      exact absurd ((smul_eq_zero.mp hsum_S).resolve_left hpx.ne') (hm x.1)
    · obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp h2
      rw [hSxy, Finset.sum_pair hxy] at hsum_S ⊢
      exact balance_two_pos (hpair x.1 y.1) (hm x.1)
        (hpos_mem x (by rw [hSxy]; simp)) (hpos_mem y (by rw [hSxy]; simp)) hsum_S
    · obtain ⟨x, y, z, hxy, hxz, hyz, hSxyz⟩ := Finset.card_eq_three.mp h3
      have hsum3 : lam x • m x.1 + lam y • m y.1 + lam z • m z.1 = 0 := by
        rw [hSxyz, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hsum_S
        simpa [add_assoc] using hsum_S
      rw [hSxyz, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, ← add_assoc]
      exact balance_three_pos hpair (htri x.1 y.1 z.1) (hm x.1) (hm y.1) (hm z.1)
        (hpos_mem x (by rw [hSxyz]; simp)) (hpos_mem y (by rw [hSxyz]; simp))
        (hpos_mem z (by rw [hSxyz]; simp)) hsum3

end MinimalityExtra.TranslationElim
