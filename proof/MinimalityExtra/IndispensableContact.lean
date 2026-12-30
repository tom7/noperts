module

public import MinimalityExtra.FreeCorners
public import MinimalityLibrary.Farkas

@[expose] public section

/-!
# Indispensable contacts in a balance (Task 22)

For a finite family of linear functionals `R : ι → E →ₗ[ℝ] ℝ` that admits a
balance (a nonzero nonnegative vector `lam` with `∑ i, lam i • R i = 0`), a
contact `j` is *indispensable* (`0 < lam j` in every balance) if and only if
some motion `x` satisfies `0 < R i x` for every `i ≠ j`. Any such motion
automatically satisfies `R j x < 0`.

Also provides the specialization to infinitesimal rigid-motion contact rows
`Rᵢ(ω, τ) = ⟪mᵢ, cross ω xᵢ + τ⟫` with inward normals `mᵢ`, matching the sign
convention of `7f/comparison/contacts.txt`.
-/

open scoped RealInnerProductSpace
open MinimalityLibrary.Farkas Minimality

namespace MinimalityExtra.IndispensableContact

/-- A nonnegative combination of `R` that vanishes identically and is not all zero. -/
def IsBalance {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι]
    (R : ι → E →ₗ[ℝ] ℝ) (lam : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ (∃ i, 0 < lam i) ∧ ∑ i, lam i • R i = 0

/-- **General indispensable-contact characterization (Task 22).**
Assuming a balance exists, every balance puts strictly positive weight on `j`
if and only if some vector `x` makes every other functional `R i` (`i ≠ j`)
strictly positive. -/
theorem indispensable_iff_exists_pos_other {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → E →ₗ[ℝ] ℝ) (j : ι)
    (_hbal : ∃ lam : ι → ℝ, IsBalance R lam) :
    (∀ lam : ι → ℝ, IsBalance R lam → 0 < lam j) ↔
      ∃ x : E, ∀ i : ι, i ≠ j → 0 < R i x := by
  constructor
  · intro hall
    let κ := {i : ι // i ≠ j}
    have hno : ∀ c : κ → ℝ, (∀ k, 0 ≤ c k) → ∑ k, c k • R k.1 = 0 → ∀ k, c k = 0 := by
      intro c hc hsum
      by_contra hnot
      push Not at hnot
      obtain ⟨k0, hk0⟩ := hnot
      have hk0_pos : 0 < c k0 := lt_of_le_of_ne (hc k0) (Ne.symm hk0)
      let lam : ι → ℝ := fun i => if h : i = j then 0 else c ⟨i, h⟩
      have hlam_bal : IsBalance R lam := by
        refine ⟨fun i => ?_, ⟨k0.1, ?_⟩, ?_⟩
        · dsimp only [lam]; split_ifs with h
          · exact le_rfl
          · exact hc ⟨i, h⟩
        · simp [lam, k0.2, hk0_pos]
        · have heq : ∑ i : ι, lam i • R i = ∑ k : κ, c k • R k.1 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i = j)]
            have h0 : ∑ i ∈ Finset.univ.filter (fun i => i = j), lam i • R i = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hij : i = j := (Finset.mem_filter.mp hi).2
              simp [lam, hij]
            rw [h0, zero_add]
            refine Finset.sum_nbij (fun i => if h : i = j then k0 else ⟨i, h⟩) ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_univ _
            · intro i1 hi1 i2 hi2 h
              have h1 : i1 ≠ j := (Finset.mem_filter.mp hi1).2
              have h2 : i2 ≠ j := (Finset.mem_filter.mp hi2).2
              simp only [dite_eq_right h1, dite_eq_right h2] at h
              exact congrArg Subtype.val h
            · intro k _
              exact ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, by simp [k.2]⟩
            · intro i hi
              have hne : i ≠ j := (Finset.mem_filter.mp hi).2
              simp [lam, hne]
          rw [heq, hsum]
      have hpos := hall lam hlam_bal
      simp [lam] at hpos
    obtain ⟨x, hx⟩ := gordan (fun k : κ => R k.1) hno
    exact ⟨x, fun i hi => hx ⟨i, hi⟩⟩
  · rintro ⟨x, hx⟩ lam ⟨hnonneg, ⟨i0, hi0⟩, hsum⟩
    by_contra hj_not
    have hj0 : lam j = 0 := le_antisymm (not_lt.mp hj_not) (hnonneg j)
    have hval : ∑ i : ι, lam i * R i x = 0 := by
      have := LinearMap.congr_fun hsum x
      simpa [LinearMap.sum_apply, smul_eq_mul] using this
    have hi0_ne : i0 ≠ j := by
      intro h; rw [h] at hi0; linarith
    have hpos_term : 0 < lam i0 * R i0 x := mul_pos hi0 (hx i0 hi0_ne)
    have hnonneg_all : ∀ i ∈ Finset.univ, 0 ≤ lam i * R i x := fun i _ => by
      by_cases h : i = j
      · rw [h, hj0, zero_mul]
      · exact mul_nonneg (hnonneg i) (hx i h).le
    have hsum_pos : 0 < ∑ i : ι, lam i * R i x :=
      lt_of_lt_of_le hpos_term (Finset.single_le_sum hnonneg_all (Finset.mem_univ i0))
    linarith

/-- Any motion making every other contact strictly positive must violate an
indispensable contact strictly (`R j x < 0`). -/
theorem neg_at_indispensable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → E →ₗ[ℝ] ℝ) (j : ι)
    (lam : ι → ℝ) (hbal : IsBalance R lam) (hlam_j : 0 < lam j)
    (hRne : R j ≠ 0)
    {x : E} (hx : ∀ i : ι, i ≠ j → 0 < R i x) :
    R j x < 0 := by
  have hval : ∑ i : ι, lam i * R i x = 0 := by
    have := LinearMap.congr_fun hbal.2.2 x
    simpa [LinearMap.sum_apply, smul_eq_mul] using this
  have hsplit : ∑ i : ι, lam i * R i x =
      lam j * R j x + ∑ i ∈ Finset.univ.erase j, lam i * R i x :=
    (Finset.add_sum_erase Finset.univ (fun i => lam i * R i x) (Finset.mem_univ j)).symm
  have hother : ∃ i0 ∈ Finset.univ.erase j, 0 < lam i0 := by
    by_contra hall
    push Not at hall
    have hz : ∑ i ∈ Finset.univ.erase j, lam i • R i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have h0 : lam i = 0 := le_antisymm (hall i hi) (hbal.1 i)
      simp [h0]
    have hs : lam j • R j + ∑ i ∈ Finset.univ.erase j, lam i • R i = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i => lam i • R i) (Finset.mem_univ j)]
      exact hbal.2.2
    rw [hz, add_zero] at hs
    exact hRne ((smul_eq_zero.mp hs).resolve_left hlam_j.ne')
  obtain ⟨i0, hi0_mem, hi0_pos⟩ := hother
  have hrest_pos : 0 < ∑ i ∈ Finset.univ.erase j, lam i * R i x :=
    lt_of_lt_of_le (mul_pos hi0_pos (hx i0 (Finset.mem_erase.mp hi0_mem).1))
      (Finset.single_le_sum (fun i hi => mul_nonneg (hbal.1 i) (hx i (Finset.mem_erase.mp hi).1).le)
        hi0_mem)
  nlinarith

/-- Cross product is linear in its first argument. -/
private theorem cross_add_left (a b x : ℝ³) : cross (a + b) x = cross a x + cross b x := by
  ext i; fin_cases i <;> simp [cross] <;> ring

private theorem cross_smul_left (c : ℝ) (a x : ℝ³) : cross (c • a) x = c • cross a x := by
  ext i; fin_cases i <;> simp [cross] <;> ring

/-- Linear functional `R(ω, τ) = ⟪m, cross ω x + τ⟫` for an inward normal `m` at point `x`. -/
noncomputable def contactMap (m x : ℝ³) : (ℝ³ × ℝ³) →ₗ[ℝ] ℝ where
  toFun p := ⟪m, cross p.1 x + p.2⟫
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, cross_add_left]
    have : cross p.1 x + cross q.1 x + (p.2 + q.2) =
        (cross p.1 x + p.2) + (cross q.1 x + q.2) := by abel
    rw [this, inner_add_right]
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, cross_smul_left, RingHom.id_apply, smul_eq_mul]
    rw [← smul_add, real_inner_smul_right]

/-- Specialization of `indispensable_iff_exists_pos_other` to rigid-motion contact rows
`Rᵢ(ω, τ) = ⟪mᵢ, cross ω xᵢ + τ⟫` with inward normals `mᵢ` (matching `7f/comparison/contacts.txt`). -/
theorem contact_indispensable_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m x : ι → ℝ³) (j : ι)
    (hbal : ∃ lam : ι → ℝ, IsBalance (fun i => contactMap (m i) (x i)) lam) :
    (∀ lam : ι → ℝ, IsBalance (fun i => contactMap (m i) (x i)) lam → 0 < lam j) ↔
      ∃ ω τ : ℝ³, ∀ i : ι, i ≠ j → 0 < ⟪m i, cross ω (x i) + τ⟫ := by
  rw [indispensable_iff_exists_pos_other (fun i => contactMap (m i) (x i)) j hbal]
  exact ⟨fun ⟨⟨ω, τ⟩, h⟩ => ⟨ω, τ, h⟩, fun ⟨ω, τ, h⟩ => ⟨(ω, τ), h⟩⟩

/-- Every motion that strictly opens all other contacts moves an indispensable contact
strictly outward (`⟪mⱼ, cross ω xⱼ + τ⟫ < 0`). -/
theorem contact_neg_at_indispensable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m x : ι → ℝ³) (j : ι)
    (lam : ι → ℝ) (hbal : IsBalance (fun i => contactMap (m i) (x i)) lam)
    (hlam_j : 0 < lam j)
    (hm_ne : m j ≠ 0)
    {ω τ : ℝ³} (hopen : ∀ i : ι, i ≠ j → 0 < ⟪m i, cross ω (x i) + τ⟫) :
    ⟪m j, cross ω (x j) + τ⟫ < 0 := by
  have hRne : contactMap (m j) (x j) ≠ 0 := by
    intro h
    have hv := LinearMap.congr_fun h (0, m j)
    have h0 : cross (0 : ℝ³) (x j) = 0 := by ext i; fin_cases i <;> simp [cross]
    simp only [contactMap, LinearMap.coe_mk, AddHom.coe_mk, h0, zero_add,
      LinearMap.zero_apply] at hv
    exact hm_ne (inner_self_eq_zero.mp hv)
  exact neg_at_indispensable (fun i => contactMap (m i) (x i)) j lam hbal hlam_j hRne
    (x := (ω, τ)) hopen

end MinimalityExtra.IndispensableContact
