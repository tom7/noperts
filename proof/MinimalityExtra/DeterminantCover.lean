module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

/-!
# The determinant criterion for covering all directions

For each `j : ι` let `L j` be a set of vectors in `K^ι`. The *cone* `j` consists of the `d` with
`0 < l ⬝ᵥ d` for all `l ∈ L j`. The cones and their negatives cover all `d ≠ 0` if and only if
the determinants of all matrices with `j`-th row in `L j` (for every `j`) have one strict sign
(`DeterminantCover.covers_iff`). Fewer than `card ι` cones of nonempty sets never do so
(`DeterminantCover.not_covers`).

`K` is any linearly ordered field, and the sets `L j` are arbitrary: they need not be finite or
nonempty.
-/

open scoped Matrix

namespace DeterminantCover

variable {ι κ K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every `d ≠ 0` lies in some cone or in its negative. -/
def Covers [Fintype κ] (L : ι → Set (κ → K)) : Prop :=
  ∀ d : κ → K, d ≠ 0 → ∃ j, (∀ l ∈ L j, 0 < l ⬝ᵥ d) ∨ ∀ l ∈ L j, l ⬝ᵥ d < 0

variable [Fintype ι] [DecidableEq ι]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The determinant is affine in each row. -/
theorem det_updateRow_combo (M : Matrix ι ι K) (i : ι) (a b : ι → K) (s t : K) :
    (M.updateRow i (s • a + t • b)).det =
      s * (M.updateRow i a).det + t * (M.updateRow i b).det := by
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]

/-- If the determinants with rows from the sets `L j` lie in a convex set `S`, then so do the
determinants with rows from the convex hulls of pairs of points of `L j`. -/
theorem det_mem_of_rows_on_segments (L : ι → Set (ι → K)) (S : Set K) (hS : Convex K S)
    (h : ∀ M : Matrix ι ι K, (∀ j, M j ∈ L j) → M.det ∈ S) (M : Matrix ι ι K)
    (hM : ∀ j, ∃ a ∈ L j, ∃ b ∈ L j, M j ∈ segment K a b) : M.det ∈ S := by
  suffices H : ∀ (s : Finset ι) (N : Matrix ι ι K),
      (∀ j, ∃ a ∈ L j, ∃ b ∈ L j, N j ∈ segment K a b) → (∀ j ∉ s, N j ∈ L j) → N.det ∈ S from
    H Finset.univ M hM fun j hj => absurd (Finset.mem_univ j) hj
  intro s
  induction s using Finset.induction with
  | empty => exact fun N _ hN => h N fun j => hN j (Finset.notMem_empty j)
  | insert i s _ ih =>
    intro N hN hout
    obtain ⟨a, ha, b, hb, u, v, hu, hv, huv, hab⟩ := hN i
    have key : ∀ c ∈ L i, (N.updateRow i c).det ∈ S := by
      intro c hc
      refine ih _ (fun j => ?_) (fun j hj => ?_)
      · rcases eq_or_ne j i with rfl | hji
        · exact ⟨c, hc, c, hc, by rw [Matrix.updateRow_self]; exact left_mem_segment K c c⟩
        · rw [Matrix.updateRow_ne hji]; exact hN j
      · rcases eq_or_ne j i with rfl | hji
        · rwa [Matrix.updateRow_self]
        · rw [Matrix.updateRow_ne hji]
          exact hout j (by simp [hji, hj])
    have e : N.det = u * (N.updateRow i a).det + v * (N.updateRow i b).det := by
      rw [← det_updateRow_combo, hab, Matrix.updateRow_eq_self]
    rw [e]
    exact hS (key a ha) (key b hb) hu hv huv

/-- A singular matrix whose rows lie on segments between points of the sets `L j` shows that the
cones and their negatives do not cover. -/
theorem det_ne_zero_of_covers {L : ι → Set (ι → K)} (hc : Covers L) (M : Matrix ι ι K)
    (hM : ∀ j, ∃ a ∈ L j, ∃ b ∈ L j, M j ∈ segment K a b) : M.det ≠ 0 := by
  intro h0
  obtain ⟨d, hd, hMd⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  obtain ⟨j, hj⟩ := hc d hd
  obtain ⟨a, ha, b, hb, u, v, hu, hv, huv, hab⟩ := hM j
  have e : u * (a ⬝ᵥ d) + v * (b ⬝ᵥ d) = 0 := by
    have : M j ⬝ᵥ d = 0 := congrFun hMd j
    rwa [← hab, add_dotProduct, smul_dotProduct, smul_dotProduct] at this
  rcases hj with hj | hj
  · have : 0 < u * (a ⬝ᵥ d) + v * (b ⬝ᵥ d) :=
      (convex_Ioi (0 : K)) (hj a ha) (hj b hb) hu hv huv
    exact this.ne' e
  · have : u * (a ⬝ᵥ d) + v * (b ⬝ᵥ d) < 0 :=
      (convex_Iio (0 : K)) (hj a ha) (hj b hb) hu hv huv
    exact this.ne e

/-- If the cones and their negatives cover, then any two determinants have the same strict
sign: change one row at a time. -/
theorem det_mul_det_pos_of_covers {L : ι → Set (ι → K)} (hc : Covers L) (M N : Matrix ι ι K)
    (hM : ∀ j, M j ∈ L j) (hN : ∀ j, N j ∈ L j) : 0 < M.det * N.det := by
  have ne0 : ∀ P : Matrix ι ι K, (∀ j, P j ∈ L j) → P.det ≠ 0 := fun P hP =>
    det_ne_zero_of_covers hc P fun j => ⟨_, hP j, _, hP j, left_mem_segment K _ _⟩
  suffices H : ∀ (s : Finset ι) (P : Matrix ι ι K), (∀ j, P j ∈ L j) → (∀ j ∉ s, P j = N j) →
      0 < P.det * N.det from H Finset.univ M hM fun j hj => absurd (Finset.mem_univ j) hj
  intro s
  induction s using Finset.induction with
  | empty =>
    intro P _ h
    obtain rfl : P = N := funext fun j => h j (Finset.notMem_empty j)
    exact mul_self_pos.mpr (ne0 P hN)
  | insert i s _ ih =>
    intro P hP hout
    have hQ : ∀ j, P.updateRow i (N i) j ∈ L j := fun j => by
      rcases eq_or_ne j i with rfl | hji
      · rw [Matrix.updateRow_self]; exact hN j
      · rw [Matrix.updateRow_ne hji]; exact hP j
    have h1 : 0 < (P.updateRow i (N i)).det * N.det := by
      refine ih _ hQ fun j hj => ?_
      rcases eq_or_ne j i with rfl | hji
      · rw [Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hji]
        exact hout j (by simp [hji, hj])
    have h2 : 0 < P.det * (P.updateRow i (N i)).det := by
      by_contra hle
      have hneg : P.det * (P.updateRow i (N i)).det < 0 :=
        lt_of_le_of_ne (not_lt.mp hle) (mul_ne_zero (ne0 P hP) (ne0 _ hQ))
      set x := P.det with hx
      set y := (P.updateRow i (N i)).det with hy
      have hxy : (x - y) ≠ 0 := by
        intro h
        rw [sub_eq_zero.mp h] at hneg
        exact (mul_self_nonneg y).not_gt hneg
      have hden : 0 < (x - y) * (x - y) := mul_self_pos.mpr hxy
      have ht0 : 0 ≤ x / (x - y) := by
        rw [← mul_div_mul_right x (x - y) hxy]
        exact div_nonneg (by nlinarith [mul_self_nonneg x]) hden.le
      have ht1 : 0 ≤ -y / (x - y) := by
        rw [← mul_div_mul_right (-y) (x - y) hxy]
        exact div_nonneg (by nlinarith [mul_self_nonneg y]) hden.le
      have hsum : -y / (x - y) + x / (x - y) = 1 := by
        rw [← add_div, neg_add_eq_sub, div_self hxy]
      refine det_ne_zero_of_covers hc
        (P.updateRow i ((-y / (x - y)) • P i + (x / (x - y)) • N i)) (fun j => ?_) ?_
      · rcases eq_or_ne j i with rfl | hji
        · exact ⟨_, hP j, _, hN j, by
            rw [Matrix.updateRow_self]; exact ⟨_, _, ht1, ht0, hsum, rfl⟩⟩
        · rw [Matrix.updateRow_ne hji]
          exact ⟨_, hP j, _, hP j, left_mem_segment K _ _⟩
      · rw [det_updateRow_combo, Matrix.updateRow_eq_self, ← hx, ← hy]
        ring
    have h3 := mul_pos h2 h1
    have h4 : 0 < (P.updateRow i (N i)).det * (P.updateRow i (N i)).det :=
      mul_self_pos.mpr (ne0 _ hQ)
    refine pos_of_mul_pos_left (b := (P.updateRow i (N i)).det * (P.updateRow i (N i)).det)
      ?_ h4.le
    linear_combination h3

/-- **The determinant criterion.** The cones of the sets `L j` and their negatives cover all
`d ≠ 0` if and only if all determinants with `j`-th row in `L j` are positive, or all are
negative. -/
theorem covers_iff (L : ι → Set (ι → K)) :
    Covers L ↔ (∀ M : Matrix ι ι K, (∀ j, M j ∈ L j) → 0 < M.det) ∨
      ∀ M : Matrix ι ι K, (∀ j, M j ∈ L j) → M.det < 0 := by
  constructor
  · intro hc
    by_cases h : ∀ M : Matrix ι ι K, (∀ j, M j ∈ L j) → 0 < M.det
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨N, hN, hN0⟩ := h
      intro M hM
      by_contra hM0
      exact (det_mul_det_pos_of_covers hc M N hM hN).not_ge
        (mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hM0) hN0)
  · intro h d hd
    by_contra hfail
    push Not at hfail
    have row : ∀ j, ∃ r : ι → K, r ⬝ᵥ d = 0 ∧ ∃ a ∈ L j, ∃ b ∈ L j, r ∈ segment K a b := by
      intro j
      obtain ⟨⟨a, ha, had⟩, b, hb, hbd⟩ := hfail j
      have h0 : (0 : K) ∈ segment K (a ⬝ᵥ d) (b ⬝ᵥ d) := by
        rw [segment_eq_Icc (had.trans hbd)]
        exact ⟨had, hbd⟩
      obtain ⟨u, v, hu, hv, huv, e⟩ := h0
      refine ⟨u • a + v • b, ?_, a, ha, b, hb, u, v, hu, hv, huv, rfl⟩
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
      exact e
    choose r hr0 hr using row
    have hdet : (Matrix.of r).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨d, hd, funext hr0⟩
    rcases h with h | h
    · exact lt_irrefl (0 : K) <| hdet ▸
        det_mem_of_rows_on_segments L (Set.Ioi 0) (convex_Ioi 0) h (Matrix.of r) hr
    · exact lt_irrefl (0 : K) <| hdet ▸
        det_mem_of_rows_on_segments L (Set.Iio 0) (convex_Iio 0) h (Matrix.of r) hr

omit [DecidableEq ι] [IsStrictOrderedRing K] in
/-- Fewer cones than the dimension, of nonempty sets, never cover together with their
negatives. -/
theorem not_covers [Fintype κ] (L : ι → Set (κ → K)) (hL : ∀ j, (L j).Nonempty)
    (hcard : Fintype.card ι < Fintype.card κ) : ¬ Covers L := by
  intro hc
  choose l hl using hL
  let f : (κ → K) →ₗ[K] (ι → K) := (Matrix.of l).mulVecLin
  have hf : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hcard)
  obtain ⟨d, hdf, hd⟩ := (Submodule.ne_bot_iff _).mp hf
  obtain ⟨j, hj⟩ := hc d hd
  have e : l j ⬝ᵥ d = 0 := congrFun (LinearMap.mem_ker.mp hdf) j
  rcases hj with hj | hj
  · exact (hj _ (hl j)).ne' e
  · exact (hj _ (hl j)).ne e

/-- The unit vectors: their cones and the negatives cover, so the hypotheses of the criterion can
all be met. -/
example : Covers (K := ℚ) fun j : Fin 3 => {Pi.single j 1} := by
  refine (covers_iff _).mpr (Or.inl fun M hM => ?_)
  have : M = 1 := by
    funext j
    rw [Set.mem_singleton_iff.mp (hM j)]
    funext k
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  simp [this]

end DeterminantCover
