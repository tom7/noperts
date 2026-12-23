module

public import Duopyramid.TriangularDuopyramid

/-!
# Stochastic matrices and the triangular duopyramid

A strict passage forces a row-stochastic matrix to act, after centering,
as a uniform expansion on a three-plane of balanced score vectors.
On a direction with matching triples, expansion requires a nonzero shift.
-/

@[expose] public section

namespace TriangularDuopyramid

open scoped RealInnerProductSpace Matrix Topology
open NopertND

abbrev Scores := Fin 6 → ℝ
abbrev Weights := Matrix (Fin 6) (Fin 6) ℝ
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ

def Stochastic (P : Weights) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

def Balanced (y : Scores) : Prop :=
  y 0 + y 1 + y 2 = 0 ∧ y 3 + y 4 + y 5 = 0

def energy (y : Scores) : ℝ := ∑ i, (y i) ^ 2

def shift (y : Scores) (b : ℝ) : Scores := fun i => y i - b

/-- The common mean b is forced by either triple. Quantifying it avoids
writing out the centering matrix H. -/
def Expands (P : Weights) (E : Submodule ℝ Scores) (c : ℝ) : Prop :=
  ∀ y ∈ E, Balanced y ∧ ∃ b : ℝ,
    Balanced (shift (P *ᵥ y) b) ∧ energy (shift (P *ᵥ y) b) = c * energy y

noncomputable def scoresOf (R : Rot) : E3 →ₗ[ℝ] Scores where
  toFun x i := ⟪x, view R (vertex i)⟫
  map_add' x y := by ext i; exact inner_add_left _ _ _
  map_smul' a x := by ext i; exact real_inner_smul_left _ _ _

private theorem score_weights {R : Rot} {z : E3} (hz : z ∈ shadow R) :
    ∃ w : Scores, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ x : E3, ∑ i, w i * scoresOf R x i = ⟪x, z⟫ := by
  obtain ⟨q, hq, rfl⟩ := hz
  have h : (vertices : Set E4) = Set.range vertex := by simp [vertices]
  rw [h, convexHull_range_eq_exists_affineCombination] at hq
  obtain ⟨s, w, hw, hw1, rfl⟩ := hq
  refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, ?_⟩
  · dsimp only; split
    · exact hw i ‹_›
    · exact le_rfl
  · simpa [Finset.sum_ite_mem] using hw1
  · intro x
    rw [s.affineCombination_eq_linear_combination vertex w hw1, map_sum, inner_sum]
    simp [ite_mul, Finset.sum_ite_mem, scoresOf, real_inner_smul_right]

theorem score_plane_dim {R : Rot} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    Module.finrank ℝ (scoresOf R).range = 3 := by
  have inj : Function.Injective (scoresOf R) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra h
    have he : energy (scoresOf R x) = 6 * ⟪x, x⟫ := shadow_frame R hR x
    rw [hx, show energy 0 = 0 by simp [energy]] at he
    linarith [real_inner_self_pos.mpr h]
  rw [LinearMap.finrank_range_of_inj inj, finrank_euclideanSpace_fin]

theorem matrix_of_configuration {R : Rot} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) :
    ∃ P : Weights, Stochastic P ∧ Expands P (scoresOf R).range (s ^ 2) ∧
      ∀ x : E3, Balanced (shift (P *ᵥ scoresOf R x) ⟪x, t⟫) := by
  obtain ⟨hp, ha, hb, hm⟩ := hc
  choose w hw hsum hs using fun i => score_weights (hp i)
  let P := Matrix.of w
  have equation (x : E3) : shift (P *ᵥ scoresOf R x) ⟪x, t⟫ = fun i => ⟪x, p i⟫ := by
    ext i
    change (∑ j, w i j * scoresOf R x j) - _ = _
    rw [hs, inner_add_right, add_sub_cancel_left]
  have bal (x : E3) : Balanced (shift (P *ᵥ scoresOf R x) ⟪x, t⟫) := by
    rw [equation]
    simp only [Balanced, ← inner_add_right, ha, hb, inner_zero_right, and_self]
  refine ⟨P, ⟨hw, hsum⟩, ?_, bal⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨?_, ⟪x, t⟫, bal x, ?_⟩
  · simp only [Balanced, scoresOf, LinearMap.coe_mk, AddHom.coe_mk, ← inner_add_right,
      ← map_add, centers.1, centers.2, map_zero, inner_zero_right, and_self]
  · rw [equation, show energy (scoresOf R x) = 6 * ⟪x, x⟫ from shadow_frame R hR x]
    unfold energy
    rw [hm]
    ring

/-- The open inequality, stated using only matrices and real subspaces. -/
def MatrixBound : Prop :=
  ∀ (P : Weights) (E : Submodule ℝ Scores) (c : ℝ),
    Stochastic P → Module.finrank ℝ E = 3 → Expands P E c → c ≤ 1

theorem isNypert_of_matrixBound (h : MatrixBound) : IsNypert := by
  apply isNypert_of_momentBound
  intro R hR s t p hc
  obtain ⟨P, hp, he, _⟩ := matrix_of_configuration hR hc
  nlinarith [h P _ _ hp (score_plane_dim hR) he, sq_nonneg (s - 1)]

def Paired (y : Scores) : Prop := y 0 = y 3 ∧ y 1 = y 4 ∧ y 2 = y 5

theorem paired_direction {E : Submodule ℝ Scores} (hd : Module.finrank ℝ E = 3)
    (hb : ∀ y ∈ E, Balanced y) : ∃ y ∈ E, y ≠ 0 ∧ Paired y := by
  let f : E →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun y => (y.val 0 - y.val 3, y.val 1 - y.val 4)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp [mul_sub] }
  have hn : ¬ Function.Injective f := by
    intro hi
    have := LinearMap.finrank_le_finrank_of_injective hi
    simp [hd, Module.finrank_prod] at this
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨y, hy, hne⟩ := hn
  obtain ⟨a, b⟩ := hb y y.property
  have h0 : y.val 0 = y.val 3 := sub_eq_zero.mp (congrArg Prod.fst hy)
  have h1 : y.val 1 = y.val 4 := sub_eq_zero.mp (congrArg Prod.snd hy)
  exact ⟨y, y.property, fun h => hne (Subtype.ext h), h0, h1, by linarith⟩

private theorem row_in {P : Weights} (hp : Stochastic P) {l u : ℝ}
    {y : Scores} (h : ∀ j, l ≤ y j ∧ y j ≤ u) (i : Fin 6) :
    l ≤ (P *ᵥ y) i ∧ (P *ᵥ y) i ≤ u := by
  have lo := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (h j).1 (hp.1 i j))
  have hi := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (h j).2 (hp.1 i j))
  rw [← Finset.sum_mul, hp.2, one_mul] at lo hi
  exact ⟨lo, hi⟩

/-- The sum of the products of the lower and upper slacks. -/
private theorem slack (a b c l u : ℝ) (hs : a + b + c = 0) :
    2 * ((a-l)*(b-l)*(c-l) + (u-a)*(u-b)*(u-c)) =
      (u-l) * (2*(u^2 + u*l + l^2) - (a^2 + b^2 + c^2)) := by
  rw [show c = -a-b by linarith]
  ring

private theorem cap (a b c l u : ℝ) (hs : a + b + c = 0) (hlt : l < u)
    (ha : l ≤ a ∧ a ≤ u) (hb : l ≤ b ∧ b ≤ u) (hc : l ≤ c ∧ c ≤ u) :
    a^2 + b^2 + c^2 ≤ 2*(u^2 + u*l + l^2) := by
  have low := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.1))
    (sub_nonneg.mpr hc.1)
  have high := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))
    (sub_nonneg.mpr hc.2)
  by_contra! h
  linarith only [low, high, slack a b c l u hs,
    mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr h)]

def low (y : Scores) := min (y 0) (min (y 1) (y 2))
def high (y : Scores) := max (y 0) (max (y 1) (y 2))

private theorem endpoints {y : Scores} (hp : Paired y) (hb : Balanced y) (hne : y ≠ 0) :
    low y < high y ∧ (∀ i, low y ≤ y i ∧ y i ≤ high y) ∧
      energy y = 4*((high y)^2 + high y * low y + (low y)^2) := by
  obtain ⟨a,b,c⟩ := hp
  have bounds (i : Fin 6) : low y ≤ y i ∧ y i ≤ high y := by
    fin_cases i <;> simp [low, high, ← a, ← b, ← c, min_le_iff, le_max_iff]
  have lt : low y < high y := by
    by_contra! bad
    apply hne
    ext i
    change y i = 0
    linarith [(bounds i).1, (bounds i).2, (bounds 0).1, (bounds 1).1,
      (bounds 2).1, (bounds 0).2, (bounds 1).2, (bounds 2).2, hb.1]
  refine ⟨lt, bounds, ?_⟩
  have eq := slack _ _ _ (low y) (high y) hb.1
  have lo : (y 0-low y)*(y 1-low y)*(y 2-low y) = 0 := by
    unfold low
    rcases min_choice (y 0) (min (y 1) (y 2)) with e | e
    · simp [e]
    · rw [e]; rcases min_choice (y 1) (y 2) with h | h <;> simp [h]
  have hi : (high y-y 0)*(high y-y 1)*(high y-y 2) = 0 := by
    unfold high
    rcases max_choice (y 0) (max (y 1) (y 2)) with e | e
    · simp [e]
    · rw [e]; rcases max_choice (y 1) (y 2) with h | h <;> simp [h]
  rw [lo, hi, add_zero, mul_zero] at eq
  have zero := (mul_eq_zero.mp eq.symm).resolve_left (sub_pos.mpr lt).ne'
  rw [energy, Fin.sum_univ_six, ← a, ← b, ← c]
  linarith only [zero]

/-- The gain on a matched direction is bounded by a quadratic in the shift. -/
theorem gain_bound {P : Weights} (hp : Stochastic P) {y : Scores} (hb : Balanced y)
    (hy : Paired y) (hne : y ≠ 0) (b : ℝ) (hz : Balanced (shift (P *ᵥ y) b)) :
    energy (shift (P *ᵥ y) b) ≤ energy y + 12 * b * (b - (low y + high y)) := by
  obtain ⟨lt, bounds, en⟩ := endpoints hy hb hne
  have h i : low y - b ≤ shift (P *ᵥ y) b i ∧ shift (P *ᵥ y) b i ≤ high y - b :=
    ⟨sub_le_sub_right (row_in hp bounds i).1 _, sub_le_sub_right (row_in hp bounds i).2 _⟩
  have a := cap _ _ _ _ _ hz.1 (sub_lt_sub_right lt b) (h 0) (h 1) (h 2)
  have d := cap _ _ _ _ _ hz.2 (sub_lt_sub_right lt b) (h 3) (h 4) (h 5)
  rw [en, energy, Fin.sum_univ_six]
  linarith only [a, d]

theorem shift_restriction {P : Weights} {E : Submodule ℝ Scores} {c : ℝ}
    (hp : Stochastic P) (he : Expands P E c) (hc : 1 < c)
    {y : Scores} (hmem : y ∈ E) (hy : Paired y) (hne : y ≠ 0)
    {b : ℝ} (hz : Balanced (shift (P *ᵥ y) b)) :
    0 < b * (b - (low y + high y)) := by
  obtain ⟨hb, b', hz', henergy⟩ := he y hmem
  have eq : b' = b := by
    have h := hz.1
    have h' := hz'.1
    unfold shift at h h'
    linarith
  subst b'
  have pos : 0 < energy y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ => sq_nonneg (y j))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  linarith only [gain_bound hp hb hy hne b hz, henergy, mul_lt_mul_of_pos_right hc pos]

/-- Every matched direction excludes an interval of translation components.
In particular, any translation in the span of the paired differences is excluded. -/
theorem offset_restriction {I R : Rot}
    (hI : I ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {t : E3} (h : ∀ i, t + view I (vertex i) ∈ interior (shadow R))
    (x : E3) (hne : scoresOf R x ≠ 0) (pair : Paired (scoresOf R x)) :
    0 < ⟪x, t⟫ * (⟪x, t⟫ - (low (scoresOf R x) + high (scoresOf R x))) := by
  have near : ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ i, t + s • view I (vertex i) ∈ shadow R := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc : Continuous (fun s : ℝ => t + s • view I (vertex i)) := by fun_prop
    exact (hc.continuousAt.mono_left nhdsWithin_le_nhds)
      (mem_interior_iff_mem_nhds.mp (by simpa using h i))
  obtain ⟨s, hs, hin⟩ :=
    (near.and (Filter.eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have hc : Configuration R s t (fun i => s • view I (vertex i)) := by
    refine ⟨hs, ?_, ?_, ?_⟩
    · rw [← smul_add, ← smul_add, ← map_add, ← map_add, centers.1, map_zero, smul_zero]
    · rw [← smul_add, ← smul_add, ← map_add, ← map_add, centers.2, map_zero, smul_zero]
    · intro z
      simp only [real_inner_smul_right, mul_pow, ← Finset.mul_sum, shadow_frame I hI]
      ring
  obtain ⟨P, hp, he, hz⟩ := matrix_of_configuration hR hc
  exact shift_restriction hp he (by nlinarith [show 1 < s from hin])
    (LinearMap.mem_range_self _ x) pair hne (hz x)

/-- No pair of rotations gives strict containment with zero translation. -/
theorem no_centered_passage {I R : Rot}
    (hI : I ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h : ∀ i, view I (vertex i) ∈ interior (shadow R)) : False := by
  have hb (y : Scores) (hy : y ∈ (scoresOf R).range) : Balanced y := by
    obtain ⟨x, rfl⟩ := hy
    simp only [Balanced, scoresOf, LinearMap.coe_mk, AddHom.coe_mk, ← inner_add_right,
      ← map_add, centers.1, centers.2, map_zero, inner_zero_right, and_self]
  obtain ⟨y, hy, hne, pair⟩ := paired_direction (score_plane_dim hR) hb
  obtain ⟨x, rfl⟩ := hy
  have h' := offset_restriction hI hR (t := 0) (by simpa using h) x hne pair
  simp at h'

/-- Exact Jensen gap for each row of the convex combination. -/
theorem row_gap {P : Weights} (hp : Stochastic P) (y : Scores) (i : Fin 6) :
    (∑ j, P i j * (y j) ^ 2) - ((P *ᵥ y) i)^2 =
      ∑ j, P i j * (y j - (P *ᵥ y) i)^2 := by
  let a := (P *ᵥ y) i
  have ha : ∑ j, P i j * y j = a := rfl
  have expand j : P i j * (y j - a)^2 =
      P i j * (y j)^2 - P i j * y j * (2*a) + P i j * a^2 := by ring
  change _ = ∑ j, P i j * (y j - a)^2
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ha, hp.2]
  change _ - a^2 = _
  ring

theorem column_identity {P : Weights} (hp : Stochastic P) (y : Scores)
    (b : ℝ) (hb : Balanced (shift (P *ᵥ y) b)) :
    ∑ j, ((∑ i, P i j) - 1) * y j ^ 2 =
      energy (shift (P *ᵥ y) b) - energy y + 6*b^2 +
        ∑ i, ∑ j, P i j * (y j - (P *ᵥ y) i)^2 := by
  have h : energy (P *ᵥ y) = energy (shift (P *ᵥ y) b) + 6*b^2 := by
    obtain ⟨h₁, h₂⟩ := hb
    unfold shift at h₁ h₂
    simp only [energy, Fin.sum_univ_six, shift]
    linarith only [congrArg (fun a => b*a) h₁, congrArg (fun a => b*a) h₂]
  simp only [← row_gap hp, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold energy at h ⊢
  linarith only [h]

/-- The diagonal column excess form must be positive definite on the
whole three-plane. This rules out all doubly stochastic representations. -/
theorem column_excess {P : Weights} {E : Submodule ℝ Scores} {c : ℝ}
    (hp : Stochastic P) (he : Expands P E c) (hc : 1 < c)
    {y : Scores} (hmem : y ∈ E) (hne : y ≠ 0) :
    0 < ∑ j, ((∑ i, P i j) - 1) * y j ^ 2 := by
  obtain ⟨_, b, hb, h⟩ := he y hmem
  have pos : 0 < energy y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ => sq_nonneg (y j))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  rw [column_identity hp y b hb, h]
  apply add_pos_of_pos_of_nonneg
  · nlinarith [sq_nonneg b]
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hp.1 i j) (sq_nonneg _)

end TriangularDuopyramid
