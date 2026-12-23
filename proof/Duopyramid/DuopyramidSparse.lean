module

public import Duopyramid.DuopyramidMatrix

/-! Sparse witnesses for the common-centroid test. -/

@[expose] public section

namespace TriangularDuopyramid

open scoped RealInnerProductSpace Matrix
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ

namespace Sparse

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
  [AddCommGroup E] [Module ℝ E]

noncomputable def support (w : ι → ℝ) := Finset.univ.filter fun i => 0 < w i

/-- If the positive columns are dependent we can discard at least one
while preserving the constraints and not decreasing a linear objective. -/
theorem reduce (A : (ι → ℝ) →ₗ[ℝ] E) (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (mass : ∀ d, A d = 0 → ∑ i, d i = 0)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (d : ι → ℝ) (hd : A d = 0) (nz : d ≠ 0)
    (outside : ∀ i, i ∉ support w → d i = 0) (good : 0 ≤ f d) :
    ∃ v, (∀ i, 0 ≤ v i) ∧ A v = A w ∧ f w ≤ f v ∧ support v ⊂ support w := by
  have neg : ∃ i, d i < 0 := by
    by_contra! h
    apply nz
    ext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp
      (mass d hd) i (Finset.mem_univ i)
  obtain ⟨k,hk⟩ := neg
  obtain ⟨j,hj,low⟩ := Finset.exists_min_image
    (Finset.univ.filter fun i => d i < 0) (fun i => w i / (-d i))
    ⟨k,by simp [hk]⟩
  have dj := (Finset.mem_filter.mp hj).2
  let a := w j / (-d j)
  have ha : 0 ≤ a := div_nonneg (hw j) (by linarith)
  let v := w + a • d
  have eq (i) : v i = w i + a*d i := rfl
  refine ⟨v,?_,by simp [v,hd],by simpa [v] using mul_nonneg ha good,?_,?_⟩
  · intro i
    rw [eq]
    rcases lt_or_ge (d i) 0 with h|h
    · have e : a ≤ w i / (-d i) := low i (by simp [h])
      linarith [(le_div_iff₀ (by linarith : 0 < -d i)).mp e]
    · exact add_nonneg (hw i) (mul_nonneg ha h)
  · intro i hi
    by_contra h
    have pos := (Finset.mem_filter.mp hi).2
    rw [eq,outside i h] at pos
    exact h (by simp [support]; linarith)
  · intro sub
    have wj : j ∈ support w := by
      by_contra h
      exact dj.ne (outside j h)
    have vj := (Finset.mem_filter.mp (sub wj)).2
    rw [eq] at vj
    have e : a * (-d j) = w j := div_mul_cancel₀ _ (by linarith)
    linarith

noncomputable def restricted (A : (ι → ℝ) →ₗ[ℝ] E) (s : Finset ι) :
    (↥s → ℝ) →ₗ[ℝ] E :=
  A.comp ({ toFun := fun x i => if h : i ∈ s then x ⟨i,h⟩ else 0
            map_add' := by intro x y; ext i; by_cases h : i ∈ s <;> simp [h]
            map_smul' := by intro c x; ext i; by_cases h : i ∈ s <;> simp [h] } : (↥s → ℝ) →ₗ[ℝ] (ι → ℝ))

theorem thin [FiniteDimensional ℝ E] (A : (ι → ℝ) →ₗ[ℝ] E) (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (mass : ∀ d, A d = 0 → ∑ i, d i = 0)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ v, (∀ i, 0 ≤ v i) ∧ A v = A w ∧ f w ≤ f v ∧
      (support v).card ≤ Module.finrank ℝ E ∧ Function.Injective (restricted A (support v)) := by
  let lift : (↥(support w) → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => if h : i ∈ support w then x ⟨i,h⟩ else 0
      map_add' := by intro x y; ext i; by_cases h : i ∈ support w <;> simp [h]
      map_smul' := by intro c x; ext i; by_cases h : i ∈ support w <;> simp [h] }
  by_cases inj : Function.Injective (A.comp lift)
  · exact ⟨w,hw,rfl,le_rfl,by simpa using LinearMap.finrank_le_finrank_of_injective inj,inj⟩
  have bad := inj
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at bad
  push Not at bad
  obtain ⟨x,hx,nx⟩ := bad
  have nz : lift x ≠ 0 := by
    intro h
    apply nx
    ext i
    simpa [lift,i.property] using congrFun h i.val
  have out (i) (hi : i ∉ support w) : lift x i = 0 := by simp [lift,hi]
  have step : ∃ v, (∀ i, 0 ≤ v i) ∧ A v = A w ∧ f w ≤ f v ∧ support v ⊂ support w := by
    rcases le_total 0 (f (lift x)) with l|l
    · exact reduce A f mass w hw (lift x) hx nz out l
    · change A (lift x) = 0 at hx
      exact reduce A f mass w hw (-(lift x)) (by simp [hx]) (neg_ne_zero.mpr nz)
        (fun i hi => by simp [out i hi]) (by simpa using l)
  obtain ⟨v,hv,eq,le,sub⟩ := step
  obtain ⟨u,hu,eu,lu,cu⟩ := thin A f mass v hv
  exact ⟨u,hu,eu.trans eq,le.trans lu,cu⟩
termination_by (support w).card
decreasing_by exact Finset.card_lt_card sub

end Sparse
end TriangularDuopyramid
