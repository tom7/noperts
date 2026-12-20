module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Exact feasibility tests for finitely many strict affine inequalities.

`∃ e > 0, ∀ i, 0 < b i + e * a i` holds iff every row with `a i ≤ 0` has `0 < b i` and every
lower root `-b i / a i` (`0 < a i`) lies strictly below every upper root `b j / (-a j)`
(`a j < 0`): `positiveAffineInterval_iff`. Fourier-Motzkin elimination of one variable then
gives the two-variable version `strictAffinePlane_iff`: `∃ e f, ∀ i, 0 < c i + e * a i + f * b i`
iff an explicit finite family of intercept comparisons (`affineElimination`) holds. The tests
are finite sign and quotient comparisons in the coefficients, so a fixed system is settled
by `decide`/`norm_num`-style evaluation, and a parametric system by its pairwise
comparisons. Typical use: existence of a view `u` (two chart coordinates after scaling a
ray coordinate to 1) with all facet facings and depth rows strictly positive. -/

set_option autoImplicit false

open Finset

namespace Minimality.GenericAffineFeas

/-- Feasibility of finitely many strict affine inequalities at a
positive parameter, expressed by comparisons of their endpoints. -/
def PositiveAffineInterval {ι : Type*} (a b : ι → ℝ) : Prop :=
  (∀ i, a i ≤ 0 → 0 < b i) ∧
  (∀ i j, 0 < a i → a j < 0 → -b i/a i < b j/(-a j))

theorem positiveAffineInterval_iff {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ) :
    PositiveAffineInterval a b ↔ ∃ e > 0, ∀ i, 0 < b i+e*a i := by
  constructor
  · intro ⟨hb,hpair⟩
    classical
    let lo (i : ι) := if 0 < a i then max 0 (-b i/a i) else 0
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ lo univ_nonempty
    let L := lo i
    have hnn : ∀ j, 0 ≤ lo j := by
      intro j
      dsimp only [lo]
      split
      · exact le_max_left _ _
      · exact le_rfl
    have hlo (j : ι) (hj : 0 < a j) : -b j/a j ≤ L := by
      have hj' := hi j (mem_univ j)
      dsimp only [lo] at hj'
      rw [ite_eq_left hj] at hj'
      exact (le_max_right _ _).trans hj'
    have hhi (j : ι) (hj : a j < 0) : L < b j/(-a j) := by
      have hpos : 0 < b j/(-a j) := div_pos (hb j hj.le) (neg_pos.mpr hj)
      dsimp only [L,lo]
      split
      · rename_i hia
        exact max_lt hpos (hpair i j hia hj)
      · exact hpos
    let up (j : ι) := if a j < 0 then min (L+1) (b j/(-a j)) else L+1
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image univ up univ_nonempty
    have hLU : L < up j := by
      dsimp only [up]
      split
      · rename_i hjneg
        exact lt_min (lt_add_of_pos_right L zero_lt_one) (hhi j hjneg)
      · exact lt_add_of_pos_right L zero_lt_one
    let e := (L+up j)/2
    have hLe : L < e := by dsimp [e]; linarith only [hLU]
    have heU : e < up j := by dsimp [e]; linarith only [hLU]
    refine ⟨e,(hnn i).trans_lt hLe,fun k => ?_⟩
    rcases lt_trichotomy (a k) 0 with hneg | hz | hpos
    · have hkj := hj k (mem_univ k)
      dsimp only [up] at hkj
      rw [ite_eq_left hneg] at hkj
      have hed := (heU.trans_le hkj).trans_le (min_le_right _ _)
      have hh := (lt_div_iff₀ (neg_pos.mpr hneg)).mp hed
      linarith only [hh]
    · simpa [hz] using hb k hz.le
    · have hh := (div_lt_iff₀ hpos).mp ((hlo k hpos).trans_lt hLe)
      linarith only [hh]
  · rintro ⟨e,he,h⟩
    refine ⟨fun i hi => ?_,fun i j hi hj => ?_⟩
    · linarith only [h i,mul_nonpos_of_nonneg_of_nonpos he.le hi]
    · have hli : -b i/a i < e := (div_lt_iff₀ hi).mpr (by linarith only [h i])
      have hri : e < b j/(-a j) := (lt_div_iff₀ (neg_pos.mpr hj)).mpr (by linarith only [h j])
      exact hli.trans hri

theorem affineLine_iff {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ) :
    (∃ e : ℝ, ∀ i, 0 < b i+e*a i) ↔
      PositiveAffineInterval a b ∨ PositiveAffineInterval (fun i => -a i) b := by
  constructor
  · rintro ⟨e,he⟩
    rcases lt_trichotomy e 0 with hn | hz | hp
    · exact Or.inr ((positiveAffineInterval_iff _ _).mpr ⟨-e,neg_pos.mpr hn,fun i => by
        simpa only [neg_mul_neg] using he i⟩)
    · left
      have hb (i : ι) : 0 < b i := by simpa [hz] using he i
      exact ⟨fun i _ => hb i,fun i j hi hj =>
        (div_neg_of_neg_of_pos (neg_neg_of_pos (hb i)) hi).trans
          (div_pos (hb j) (neg_pos.mpr hj))⟩
    · exact Or.inl ((positiveAffineInterval_iff _ _).mpr ⟨e,hp,he⟩)
  · rintro (h | h)
    · obtain ⟨e,_,he⟩ := (positiveAffineInterval_iff _ _).mp h
      exact ⟨e,he⟩
    · obtain ⟨e,_,he⟩ := (positiveAffineInterval_iff _ _).mp h
      exact ⟨-e,fun i => by simpa only [neg_mul, mul_neg] using he i⟩

/-- The intercepts after eliminating one positive variable. Inactive
sign cases contribute the tautological row one. -/
noncomputable def affineElimination {ι : Type*} (a b : ι → ℝ) : ι ⊕ (ι × ι) → ℝ :=
  Sum.elim (fun i => if a i ≤ 0 then b i else 1)
    (fun ij => if 0 < a ij.1 ∧ a ij.2 < 0 then b ij.2/(-a ij.2)+b ij.1/a ij.1 else 1)

theorem affineElimination_pos {ι : Type*} (a b : ι → ℝ) :
    (∀ i, 0 < affineElimination a b i) ↔ PositiveAffineInterval a b := by
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [affineElimination,hi] using h (.inl i)
    · intro i j hi hj
      have hh := h (.inr (i,j))
      simp only [affineElimination,Sum.elim_inr,ite_eq_left (And.intro hi hj)] at hh
      rw [neg_div]
      linarith only [hh]
  · rintro ⟨hb,hpair⟩ (i | ⟨i,j⟩)
    · by_cases hi : a i ≤ 0
      · simpa [affineElimination,hi] using hb i hi
      · simp [affineElimination,hi]
    · by_cases hi : 0 < a i ∧ a j < 0
      · have hh := hpair i j hi.1 hi.2
        rw [neg_div] at hh
        simp only [affineElimination,Sum.elim_inr,ite_eq_left hi]
        linarith only [hh]
      · simp [affineElimination,hi]

theorem affineElimination_affine {ι : Type*} (a b c : ι → ℝ) (e : ℝ)
    (i : ι ⊕ (ι × ι)) :
    affineElimination a (fun j => b j+e*c j) i =
      affineElimination a b i+e*(affineElimination a (fun j => b j+c j) i-affineElimination a b i) := by
  rcases i with i | ⟨i,j⟩
  · by_cases h : a i ≤ 0 <;> simp [affineElimination,h]
  · by_cases h : 0 < a i ∧ a j < 0
    · simp only [affineElimination, Sum.elim_inr, ite_eq_left h, div_eq_mul_inv]
      ring
    · simp [affineElimination,h]

/-- Test strict feasibility in two unrestricted variables by
eliminating one sign chart at a time. -/
def StrictAffinePlane {ι : Type*} (a b c : ι → ℝ) : Prop :=
  ∃ sign : Bool,
    let s := if sign then b else fun i => -b i
    let base := affineElimination s c
    let slope := fun i => affineElimination s (fun j => c j+a j) i-base i
    PositiveAffineInterval slope base ∨ PositiveAffineInterval (fun i => -slope i) base

theorem strictAffinePlane_iff {ι : Type*} [Fintype ι] [Nonempty ι] (a b c : ι → ℝ) :
    StrictAffinePlane a b c ↔ ∃ e f : ℝ, ∀ i, 0 < c i+e*a i+f*b i := by
  have aux (s : ι → ℝ) :
      (PositiveAffineInterval (fun i => affineElimination s (fun j => c j+a j) i-affineElimination s c i)
          (affineElimination s c) ∨
        PositiveAffineInterval (fun i => -(affineElimination s (fun j => c j+a j) i-affineElimination s c i))
          (affineElimination s c)) ↔
        ∃ e : ℝ, PositiveAffineInterval s (fun j => c j+e*a j) := by
    rw [← affineLine_iff]
    simp_rw [← affineElimination_affine,affineElimination_pos]
  constructor
  · rintro ⟨sign,h⟩
    cases sign
    · obtain ⟨e,he⟩ := (aux (fun i => -b i)).mp h
      obtain ⟨f,_,hf⟩ := (positiveAffineInterval_iff _ _).mp he
      exact ⟨e,-f,fun i => by simpa only [neg_mul,mul_neg] using hf i⟩
    · obtain ⟨e,he⟩ := (aux b).mp h
      obtain ⟨f,_,hf⟩ := (positiveAffineInterval_iff _ _).mp he
      exact ⟨e,f,hf⟩
  · rintro ⟨e,f,h⟩
    rcases (affineLine_iff b (fun j => c j+e*a j)).mp ⟨f,h⟩ with hp | hn
    · exact ⟨true,(aux b).mpr ⟨e,hp⟩⟩
    · exact ⟨false,(aux (fun i => -b i)).mpr ⟨e,hn⟩⟩



/-- Strict rows persist under a small positive step, and boundary
rows with positive slope become strict on that same step. -/
theorem PositiveAffineInterval.of_boundary {ι : Type*} {a b : ι → ℝ}
    (h : ∀ i, 0 < b i ∨ (b i = 0 ∧ 0 < a i)) :
    PositiveAffineInterval a b := by
  constructor
  · intro i hi
    exact (h i).resolve_right (fun h' => (not_lt_of_ge hi) h'.2)
  · intro i j hi hj
    have hbi : 0 ≤ b i := (h i).elim le_of_lt (fun h' => h'.1.ge)
    have hbj : 0 < b j := (h j).resolve_right (fun h' => (not_lt_of_ge hj.le) h'.2)
    exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbi) hi.le).trans_lt
      (div_pos hbj (neg_pos.mpr hj))

/-- The rows that vanish identically along the boundary `u=0` can
be replaced by the constant one if they open strictly as `u` increases. -/
def PositiveAffineBoundary {ι : Type*} (a b c : ι → ℝ) : Prop :=
  let opens := fun i => b i = 0 ∧ c i = 0 ∧ 0 < a i
  PositiveAffineInterval (fun i => if opens i then 0 else b i)
    (fun i => if opens i then 1 else c i)

/-- A positive parameter on the boundary, together with an inward
derivative for its identically vanishing rows, gives a strict point
with both parameters positive. -/
theorem PositiveAffineBoundary.exists_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b c : ι → ℝ} (h : PositiveAffineBoundary a b c) :
    ∃ u > 0, ∃ v > 0, ∀ i, 0 < c i+u*a i+v*b i := by
  let opens := fun i => b i = 0 ∧ c i = 0 ∧ 0 < a i
  obtain ⟨v,hv,hvrows⟩ := (positiveAffineInterval_iff _ _).mp h
  have hrows (i : ι) : 0 < c i+v*b i ∨ (c i+v*b i = 0 ∧ 0 < a i) := by
    by_cases hi : opens i
    · exact Or.inr ⟨by simp [hi.1,hi.2.1],hi.2.2⟩
    · exact Or.inl (by simpa [opens,hi] using hvrows i)
  have hu : PositiveAffineInterval a (fun i => c i+v*b i) :=
    PositiveAffineInterval.of_boundary hrows
  obtain ⟨u,hu0,hurows⟩ := (positiveAffineInterval_iff _ _).mp hu
  exact ⟨u,hu0,v,hv,fun i => by linarith only [hurows i]⟩

/-- An affine function (given by its secant identity on `[a, b]`) that is nonnegative at the
left end and positive at the right end is positive at every `y` in `(a, b]`. Only the identity
`(b-a) f y = (b-y) f a + (y-a) f b` is used, so any `f` that is affine on the interval will do. -/
theorem affine_pos_of_weak_lower {a b y : ℝ} (hy : y ∈ Set.Ioc a b)
    (f : ℝ → ℝ) (he : (b-a)*f y = (b-y)*f a+(y-a)*f b)
    (ha : 0 ≤ f a) (hb : 0 < f b) : 0 < f y := by
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (hy.1.le.trans hy.2))
  rw [he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hy.2) ha)
    (mul_pos (sub_pos.mpr hy.1) hb)

end Minimality.GenericAffineFeas

end
