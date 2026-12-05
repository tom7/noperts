module

public import Mathlib
public import Minimality.CornerScaling
public import Minimality.CornerKite

/-!
# Lemma NP: nearest point of a convex set in a positive definite metric

* `nearest_exists_variational`: for `Q` closed convex nonempty and `G` positive definite there is
  a minimiser `c*` of `c ⬝ᵥ G c` on `Q`, and `(G c*) ⬝ᵥ c ≥ (G c*) ⬝ᵥ c*` on `Q`
  (strictly positive if `0 ∉ Q`).  Generalises Lemma MO (`exists_scaling_of_posDef`; same
  variational argument for `Q = {c > 0, c₁c₂c₃ ≥ 1}`) and the constant-covector case CN.
* `nearest_polyhedral`: the same for `Q = {c | ∀ k, 1 ≤ n k ⬝ᵥ c}`.
* `nearest_pos_of_stieltjes`: if all `n k > 0` entrywise and `G` has nonpositive off-diagonal,
  then `l* = G c* > 0` (Farkas step, proved by Hahn-Banach separation of the convex hull of
  the active `n k` from the ray `ℝ≥0 l*`; `support_pos`) and `c* = G⁻¹ l* > 0` (Lemma FC).
-/

set_option autoImplicit false

@[expose] public section

open Matrix Filter Topology Finset

namespace Minimality.NP

variable {G : Matrix (Fin 3) (Fin 3) ℝ}

/-- Symmetry of the quadratic form pairing. -/
theorem sym_dot (hG : G.PosDef) (x y : Fin 3 → ℝ) : x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x) := by
  have hT : G.transpose = G := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have h1 : x ⬝ᵥ (G *ᵥ y) = (x ᵥ* G) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
  have h2 : x ᵥ* G = G *ᵥ x := by
    conv_lhs => rw [← hT]
    exact Matrix.vecMul_transpose G x
  rw [h1, h2, dotProduct_comm]

theorem quad_expand (hG : G.PosDef) (x d : Fin 3 → ℝ) (t : ℝ) :
    (x + t • d) ⬝ᵥ (G *ᵥ (x + t • d)) =
      x ⬝ᵥ (G *ᵥ x) + 2 * t * (x ⬝ᵥ (G *ᵥ d)) + t ^ 2 * (d ⬝ᵥ (G *ᵥ d)) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [sym_dot hG d x]; ring

theorem quad_nonneg (hG : G.PosDef) (d : Fin 3 → ℝ) : 0 ≤ d ⬝ᵥ (G *ᵥ d) := by
  by_cases hd : d = 0
  · simp [hd]
  · simpa using (hG.dotProduct_mulVec_pos hd).le

/-- First-order condition of a minimiser over a convex set. -/
theorem foc_of_min (hG : G.PosDef) {Q : Set (Fin 3 → ℝ)} (hQ : Convex ℝ Q) {c : Fin 3 → ℝ}
    (hc : c ∈ Q) (hmin : ∀ c' ∈ Q, c ⬝ᵥ (G *ᵥ c) ≤ c' ⬝ᵥ (G *ᵥ c')) :
    ∀ c' ∈ Q, c ⬝ᵥ (G *ᵥ c) ≤ c ⬝ᵥ (G *ᵥ c') := by
  intro c' hc'
  by_contra h
  push Not at h
  set d := c' - c with hd
  have ha : c ⬝ᵥ (G *ᵥ d) < 0 := by
    have : c ⬝ᵥ (G *ᵥ d) = c ⬝ᵥ (G *ᵥ c') - c ⬝ᵥ (G *ᵥ c) := by
      rw [hd, mulVec_sub, dotProduct_sub]
    linarith
  set a := c ⬝ᵥ (G *ᵥ d) with ha'
  set b := d ⬝ᵥ (G *ᵥ d) with hb'
  have hb : 0 ≤ b := quad_nonneg hG d
  set t := min 1 (-a / (b + 1)) with ht
  have htpos : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ -a / (b + 1) := min_le_right _ _
  have ht3 : t * (b + 1) ≤ -a := by
    have := mul_le_mul_of_nonneg_right ht2 (by linarith : (0:ℝ) ≤ b + 1)
    rwa [div_mul_cancel₀ _ (by linarith : b + 1 ≠ 0)] at this
  have hmem : c + t • d ∈ Q := by
    have := hQ hc hc' (by linarith : (0:ℝ) ≤ 1 - t) htpos.le (by ring)
    convert this using 1
    rw [hd]; module
  have h1 := hmin _ hmem
  rw [quad_expand hG] at h1
  nlinarith [mul_pos htpos htpos]

/-- Existence of a minimiser of `q` on a nonempty closed set. -/
theorem exists_min (hG : G.PosDef) {Q : Set (Fin 3 → ℝ)} (hQ : IsClosed Q) (hne : Q.Nonempty) :
    ∃ c ∈ Q, ∀ c' ∈ Q, c ⬝ᵥ (G *ᵥ c) ≤ c' ⬝ᵥ (G *ᵥ c') := by
  obtain ⟨μ, hμ, hlow⟩ := Minimality.CornerSnap.PosDef.exists_quad_lower hG
  obtain ⟨c0, hc0⟩ := hne
  have hq : Continuous fun w : Fin 3 → ℝ => w ⬝ᵥ (G *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  set K : Set (Fin 3 → ℝ) := Q ∩ {c | c ⬝ᵥ (G *ᵥ c) ≤ c0 ⬝ᵥ (G *ᵥ c0)} with hK
  have hKc : IsClosed K := hQ.inter (isClosed_le hq continuous_const)
  set M := (c0 ⬝ᵥ (G *ᵥ c0)) / μ with hM
  have hM0 : 0 ≤ M := by
    have := hlow c0
    have h2 : 0 ≤ ∑ b, c0 b ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
    exact div_nonneg (by nlinarith) hμ.le
  have hKb : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := M + 1)).subset ?_
    intro w hw
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
    intro b
    have h1 := hlow w
    have h2 : w b ^ 2 ≤ ∑ b, w b ^ 2 :=
      Finset.single_le_sum (f := fun b => w b ^ 2) (fun b _ => sq_nonneg _) (mem_univ b)
    have h3 : w b ^ 2 ≤ M := by
      rw [hM, le_div_iff₀ hμ]
      have hw2 : w ⬝ᵥ (G *ᵥ w) ≤ c0 ⬝ᵥ (G *ᵥ c0) := hw.2
      nlinarith [mul_le_mul_of_nonneg_left h2 hμ.le]
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  have hKk : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  obtain ⟨c, hcK, hcmin⟩ := hKk.exists_isMinOn ⟨c0, (show c0 ∈ K from ⟨hc0, (le_refl _ : c0 ⬝ᵥ (G *ᵥ c0) ≤ c0 ⬝ᵥ (G *ᵥ c0))⟩)⟩ hq.continuousOn
  refine ⟨c, hcK.1, fun c' hc' => ?_⟩
  by_cases h : c' ⬝ᵥ (G *ᵥ c') ≤ c0 ⬝ᵥ (G *ᵥ c0)
  · exact hcmin (show c' ∈ K from ⟨hc', h⟩)
  · push Not at h
    exact le_trans hcK.2 h.le

/-- **Lemma NP (variational form).**  Generalises Lemma MO (`exists_scaling_of_posDef`, the
same variational argument on `{c > 0, c₁c₂c₃ ≥ 1}`) and the constant-covector case (CN). -/
theorem nearest_exists_variational (hG : G.PosDef) {Q : Set (Fin 3 → ℝ)} (hQc : IsClosed Q)
    (hQv : Convex ℝ Q) (hQn : Q.Nonempty) :
    ∃ c ∈ Q, (∀ c' ∈ Q, c ⬝ᵥ (G *ᵥ c) ≤ c' ⬝ᵥ (G *ᵥ c')) ∧
      (∀ c' ∈ Q, (G *ᵥ c) ⬝ᵥ c ≤ (G *ᵥ c) ⬝ᵥ c') ∧
      ((0 : Fin 3 → ℝ) ∉ Q → 0 < (G *ᵥ c) ⬝ᵥ c) := by
  obtain ⟨c, hc, hmin⟩ := exists_min hG hQc hQn
  have hf := foc_of_min hG hQv hc hmin
  refine ⟨c, hc, hmin, fun c' hc' => ?_, fun h0 => ?_⟩
  · have e1 : (G *ᵥ c) ⬝ᵥ c = c ⬝ᵥ (G *ᵥ c) := dotProduct_comm _ _
    have e2 : (G *ᵥ c) ⬝ᵥ c' = c ⬝ᵥ (G *ᵥ c') := by rw [dotProduct_comm, sym_dot hG]
    rw [e1, e2]; exact hf c' hc'
  · have hne : c ≠ 0 := fun h => h0 (h ▸ hc)
    rw [dotProduct_comm]
    simpa using hG.dotProduct_mulVec_pos hne

/-- The polyhedral set `{c | ∀ k, 1 ≤ n k ⬝ᵥ c}`. -/
def polySet {ι : Type*} (n : ι → Fin 3 → ℝ) : Set (Fin 3 → ℝ) := {c | ∀ k, 1 ≤ n k ⬝ᵥ c}

theorem polySet_closed {ι : Type*} (n : ι → Fin 3 → ℝ) : IsClosed (polySet n) := by
  have : polySet n = ⋂ k, {c | 1 ≤ n k ⬝ᵥ c} := by ext; simp [polySet]
  rw [this]
  refine isClosed_iInter fun k => isClosed_le continuous_const ?_
  have : Continuous fun c : Fin 3 → ℝ => n k ⬝ᵥ c := by
    simp only [dotProduct]; fun_prop
  exact this

theorem polySet_convex {ι : Type*} (n : ι → Fin 3 → ℝ) : Convex ℝ (polySet n) := by
  intro x hx y hy a b ha hb hab k
  have h1 := hx k
  have h2 := hy k
  have : n k ⬝ᵥ (a • x + b • y) = a * (n k ⬝ᵥ x) + b * (n k ⬝ᵥ y) := by
    simp [dotProduct_add, dotProduct_smul]
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- **Lemma NP (polyhedral form).** -/
theorem nearest_polyhedral {ι : Type*} [Fintype ι] (hG : G.PosDef) (n : ι → Fin 3 → ℝ)
    (hne : ∃ c, ∀ k, 1 ≤ n k ⬝ᵥ c) :
    ∃ c, (∀ k, 1 ≤ n k ⬝ᵥ c) ∧
      (∀ c', (∀ k, 1 ≤ n k ⬝ᵥ c') → c ⬝ᵥ (G *ᵥ c) ≤ c' ⬝ᵥ (G *ᵥ c')) ∧
      (∀ c', (∀ k, 1 ≤ n k ⬝ᵥ c') → (G *ᵥ c) ⬝ᵥ c ≤ (G *ᵥ c) ⬝ᵥ c') ∧
      (Nonempty ι → 0 < (G *ᵥ c) ⬝ᵥ c) := by
  obtain ⟨c, hc, h1, h2, h3⟩ := nearest_exists_variational hG (polySet_closed n)
    (polySet_convex n) hne
  refine ⟨c, hc, h1, h2, fun ⟨k⟩ => h3 fun h0 => ?_⟩
  have := h0 k
  rw [dotProduct_zero] at this; linarith

/-- Core of the Farkas step: if `l` supports `polySet n` at `c` (`l ⬝ c ≤ l ⬝ c'` on the set,
`l ⬝ c > 0`) and every `n k` is entrywise positive, then `l` is entrywise positive.
(Hahn-Banach separation of `conv{active n k}` from the ray `ℝ≥0 l`.) -/
theorem support_pos {ι : Type*} [Fintype ι] (n : ι → Fin 3 → ℝ) (hn : ∀ k i, 0 < n k i)
    {c l : Fin 3 → ℝ} (hc : c ∈ polySet n) (hlc : 0 < l ⬝ᵥ c)
    (hvar : ∀ c' ∈ polySet n, l ⬝ᵥ c ≤ l ⬝ᵥ c') : ∀ i, 0 < l i := by
  classical
  have hl0 : l ≠ 0 := by rintro rfl; simp at hlc
  have hll : 0 < l ⬝ᵥ l := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    (fun h => hl0 (dotProduct_self_eq_zero.1 h.symm))
  set A : Finset ι := Finset.univ.filter (fun k => n k ⬝ᵥ c = 1) with hA
  set D : Set (Fin 3 → ℝ) := convexHull ℝ (n '' (A : Set ι)) with hD
  have hDc : IsCompact D := (A.finite_toSet.image n).isCompact_convexHull ℝ
  have hDv : Convex ℝ D := convex_convexHull ℝ _
  set P : Set (Fin 3 → ℝ) := {x | ∀ i, 0 < x i} with hP
  have hPv : Convex ℝ P := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simpa using hy i
    · have := mul_pos ha' (hx i)
      have := mul_nonneg hb (hy i).le
      linarith
  have hDP : D ⊆ P := convexHull_min (by rintro _ ⟨k, -, rfl⟩ i; exact hn k i) hPv
  set R : Set (Fin 3 → ℝ) := (fun s : ℝ => s • l) '' Set.Ici 0 with hR
  have hRc : IsClosed R :=
    (isClosedEmbedding_smul_left hl0).isClosedMap _ isClosed_Ici
  have hRv : Convex ℝ R := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb hab
    exact ⟨a * s + b * t, by simp only [Set.mem_Ici] at *; positivity,
      by simp [add_smul, smul_smul]⟩
  have hex : ∃ s : ℝ, 0 ≤ s ∧ s • l ∈ D := by
    by_contra hcon
    push Not at hcon
    have hdisj : Disjoint D R := by
      rw [Set.disjoint_left]
      rintro x hxD ⟨s, hs, rfl⟩
      exact hcon s hs hxD
    obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed hDv hDc hRv hRc hdisj
    set d : Fin 3 → ℝ := fun i => - f (Pi.single i 1) with hd
    have hf : ∀ x, f x = - (d ⬝ᵥ x) := by
      intro x
      have hx : x = ∑ i, x i • (Pi.single i (1:ℝ) : Fin 3 → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, dotProduct, hd, Finset.sum_neg_distrib, mul_comm]
    have hv0 : v < 0 := by simpa using hfv 0 ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩
    have hfl : 0 ≤ f l := by
      by_contra hneg
      push Not at hneg
      have := hfv (((v - 1) / f l) • l) ⟨(v - 1) / f l, Set.mem_Ici.2
        (div_nonneg_of_nonpos (by linarith) hneg.le), rfl⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
      linarith
    have hdl : d ⬝ᵥ l ≤ 0 := by have := hf l; linarith
    have hdA : ∀ k ∈ A, 0 < d ⬝ᵥ n k := by
      intro k hk
      have := hfu (n k) (subset_convexHull ℝ _ ⟨k, hk, rfl⟩)
      rw [hf] at this
      linarith
    -- choose epsilon
    have hev1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ k ∈ A, 0 < n k ⬝ᵥ d - e * (n k ⬝ᵥ l) := by
      rw [Filter.eventually_all_finset]
      intro k hk
      have hcont : Continuous fun e : ℝ => n k ⬝ᵥ d - e * (n k ⬝ᵥ l) := by fun_prop
      have h0 : 0 < n k ⬝ᵥ d - 0 * (n k ⬝ᵥ l) := by
        simpa [dotProduct_comm] using hdA k hk
      exact (hcont.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    obtain ⟨e, he1, he0⟩ := (hev1.and self_mem_nhdsWithin).exists
    have he : 0 < e := he0
    set d' : Fin 3 → ℝ := d - e • l with hd'
    have hd'A : ∀ k ∈ A, 0 < n k ⬝ᵥ d' := by
      intro k hk
      have := he1 k hk
      simpa [hd', dotProduct_sub, dotProduct_smul] using this
    have hld : l ⬝ᵥ d' < 0 := by
      have : l ⬝ᵥ d' = d ⬝ᵥ l - e * (l ⬝ᵥ l) := by
        simp [hd', dotProduct_sub, dotProduct_smul, dotProduct_comm]
      rw [this]; nlinarith
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, 1 ≤ n k ⬝ᵥ (c + t • d') := by
      rw [Filter.eventually_all]
      intro k
      have hexp : ∀ t : ℝ, n k ⬝ᵥ (c + t • d') = n k ⬝ᵥ c + t * (n k ⬝ᵥ d') := by
        intro t; simp [dotProduct_add, dotProduct_smul]
      by_cases hk : k ∈ A
      · have h1 : n k ⬝ᵥ c = 1 := by simpa [hA] using hk
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hexp, h1]
        have := hd'A k hk
        have ht' : 0 < t := ht
        nlinarith
      · have h1 : 1 < n k ⬝ᵥ c := by
          have : n k ⬝ᵥ c ≠ 1 := by simpa [hA] using hk
          exact lt_of_le_of_ne (hc k) (Ne.symm this)
        have hcont : Continuous fun t : ℝ => n k ⬝ᵥ c + t * (n k ⬝ᵥ d') := by fun_prop
        have h0 : 1 < n k ⬝ᵥ c + 0 * (n k ⬝ᵥ d') := by simpa using h1
        filter_upwards [(hcont.continuousAt.eventually (lt_mem_nhds h0)).filter_mono
          nhdsWithin_le_nhds] with t ht
        rw [hexp]; exact ht.le
    obtain ⟨t, ht1, ht0⟩ := (hev2.and self_mem_nhdsWithin).exists
    have ht : 0 < t := ht0
    have := hvar _ ht1
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
    nlinarith
  obtain ⟨s, hs, hsD⟩ := hex
  have hsP := hDP hsD
  intro i
  have h1 := hsP i
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have hs' : 0 < s := by
    rcases hs.eq_or_lt with rfl | h
    · simp at h1
    · exact h
  exact (mul_pos_iff_of_pos_left hs').1 h1

/-- **Lemma NP, confinement.**  If every `n k` is entrywise positive and `G` is an obtuse
(Stieltjes) Gram matrix, the nearest point is entrywise positive, and so is `l* = G c*`. -/
theorem nearest_pos_of_stieltjes {ι : Type*} [Fintype ι] [Nonempty ι] (hG : G.PosDef)
    (hGo : ∀ a b, a ≠ b → G a b ≤ 0) (n : ι → Fin 3 → ℝ) (hn : ∀ k i, 0 < n k i)
    (hne : ∃ c, ∀ k, 1 ≤ n k ⬝ᵥ c) :
    ∃ c, (∀ k, 1 ≤ n k ⬝ᵥ c) ∧
      (∀ c', (∀ k, 1 ≤ n k ⬝ᵥ c') → c ⬝ᵥ (G *ᵥ c) ≤ c' ⬝ᵥ (G *ᵥ c')) ∧
      (∀ c', (∀ k, 1 ≤ n k ⬝ᵥ c') → (G *ᵥ c) ⬝ᵥ c ≤ (G *ᵥ c) ⬝ᵥ c') ∧
      (∀ i, 0 < (G *ᵥ c) i) ∧ (∀ i, 0 < c i) := by
  obtain ⟨c, hc, h1, h2, h3⟩ := nearest_polyhedral hG n hne
  have hlc := h3 inferInstance
  have hl : ∀ i, 0 < (G *ᵥ c) i :=
    support_pos n hn hc hlc h2
  refine ⟨c, hc, h1, h2, hl, fun i => ?_⟩
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hG.isUnit
  have hc' : c = G⁻¹ *ᵥ (G *ᵥ c) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hc']
  exact Minimality.CornerEQ.inv_mulVec_pos_fin3 hG hGo hl i

end Minimality.NP
