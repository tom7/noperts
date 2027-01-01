module

public import MinimalityExtra.FreeCorners
public import MinimalityExtra.TranslationElimPhysical
public import MinimalityLibrary.Farkas

@[expose] public section

/-!
# Certifying a blocked view with at most four torques (Task 29)

For a fixed view with one fixed choice of lifts, each opposite pair or
surrounding triple has positive weights `λ` with `∑ λᵢ mᵢ = 0` and associated
torque vector `T = ∑ λᵢ • cross xᵢ mᵢ`.

1. `exists_spin_iff_zero_not_mem_convexHull`: For any finite family of torque
   vectors `T : ι → ℝ³`, there exists a spin `ω : ℝ³` with `0 < ⟪ω, T k⟫` for
   all `k` if and only if `0 ∉ convexHull ℝ (Set.range T)` (using Gordan's
   lemma; handles the empty list too!).
2. `blocked_iff_exists_card_le_four_zero_mem_convexHull`: By Carathéodory's
   theorem in `ℝ³`, no spin satisfies `0 < ⟪ω, T k⟫` for all `k` if and only
   if `0` lies in the convex hull of at most **four** listed torque vectors.
3. `expand_torque_balance`: Expanding a convex combination of zero-force
   groups (`∑ λ_{g,i} • mᵢ = 0`, `∑_g α_g • T_g = 0`, `α_g ≥ 0`, `∑ α_g = 1`)
   yields global contact weights with nonnegativity, nonzero total, zero net
   force, and zero net torque.
4. `raw_contacts_blocked_iff_four_torques`: **Full iff** combining
   `TranslationElimPhysical.exists_translation3_iff_pairs_and_triples` and
   Carathéodory's theorem on `AdmissibleGroup u m` (only admissible opposite
   pairs and surrounding triples — no dummy zero torques).
-/

open scoped RealInnerProductSpace
open Minimality MinimalityLibrary.Farkas MinimalityExtra.TranslationElimPhysical

namespace MinimalityExtra.FourTorques

/-- Linear functional `ω ↦ ⟪ω, T⟫` on `ℝ³`. -/
noncomputable def torqueMap (T : ℝ³) : ℝ³ →ₗ[ℝ] ℝ where
  toFun ω := ⟪ω, T⟫
  map_add' x y := inner_add_left x y T
  map_smul' c x := by simp [real_inner_smul_left]

/-- Scalar triple product identity linking velocity to torque:
`⟪m, cross ω x⟫ = ⟪ω, cross x m⟫`. -/
theorem inner_cross_eq_torque (ω x m : ℝ³) :
    ⟪m, cross ω x⟫ = ⟪ω, cross x m⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three, cross]
  simp; ring

/-- **Zero torque blocks immediately:** if `0` is among the listed torque
vectors, no spin `ω` makes every `⟪ω, T k⟫` strictly positive. -/
theorem blocked_of_zero_torque {ι : Type*} (T : ι → ℝ³) {k : ι} (hk : T k = 0) :
    ¬ ∃ ω : ℝ³, ∀ i : ι, 0 < ⟪ω, T i⟫ := by
  rintro ⟨ω, hω⟩
  have := hω k
  rw [hk, inner_zero_right] at this
  exact lt_irrefl 0 this

/-- **Gordan characterization (Task 29, part 2a):** For any finite family
`T : ι → ℝ³` (including empty `ι`), there exists `ω : ℝ³` with `0 < ⟪ω, T k⟫`
for all `k` iff `0 ∉ convexHull ℝ (Set.range T)`. -/
theorem exists_spin_iff_zero_not_mem_convexHull {ι : Type*} [Fintype ι]
    (T : ι → ℝ³) :
    (∃ ω : ℝ³, ∀ k : ι, 0 < ⟪ω, T k⟫) ↔ (0 : ℝ³) ∉ convexHull ℝ (Set.range T) := by
  constructor
  · rintro ⟨ω, hω⟩ h0
    rw [mem_convexHull_iff_exists_fintype] at h0
    obtain ⟨κ, _, w, y, hw0, hw1, hy, hsum⟩ := h0
    have hval : ∑ a : κ, w a * ⟪ω, y a⟫ = 0 := by
      have := congrArg (fun v => ⟪ω, v⟫) hsum
      simp only [inner_sum, real_inner_smul_right, inner_zero_right] at this
      exact this
    have hpos_a : ∀ a : κ, 0 < ⟪ω, y a⟫ := fun a => by
      obtain ⟨k, hk⟩ := hy a
      rw [← hk]; exact hω k
    have hex : ∃ a : κ, 0 < w a := by
      by_contra hall; push Not at hall
      have : ∑ a : κ, w a ≤ 0 := Finset.sum_nonpos fun a _ => hall a
      linarith
    obtain ⟨a0, ha0⟩ := hex
    have hsum_pos : 0 < ∑ a : κ, w a * ⟪ω, y a⟫ :=
      lt_of_lt_of_le (mul_pos ha0 (hpos_a a0))
        (Finset.single_le_sum (fun a _ => mul_nonneg (hw0 a) (hpos_a a).le) (Finset.mem_univ a0))
    linarith
  · intro hnot
    refine gordan (fun k => torqueMap (T k)) ?_
    intro c hc hsum
    by_contra hnonzero
    push Not at hnonzero
    obtain ⟨k0, hk0⟩ := hnonzero
    have hk0_pos : 0 < c k0 := lt_of_le_of_ne (hc k0) (Ne.symm hk0)
    have hS_pos : 0 < ∑ k : ι, c k :=
      lt_of_lt_of_le hk0_pos (Finset.single_le_sum (fun k _ => hc k) (Finset.mem_univ k0))
    have hvec_zero : ∑ k : ι, c k • T k = 0 := by
      have hdot : ⟪∑ k : ι, c k • T k, ∑ k : ι, c k • T k⟫ = 0 := by
        have hfun := LinearMap.congr_fun hsum (∑ j : ι, c j • T j)
        rw [LinearMap.sum_apply, LinearMap.zero_apply] at hfun
        have hsum_eq : ∑ k : ι, c k * ⟪∑ j : ι, c j • T j, T k⟫ =
            ⟪∑ j : ι, c j • T j, ∑ k : ι, c k • T k⟫ := by
          rw [inner_sum]
          exact Finset.sum_congr rfl fun k _ => (real_inner_smul_right _ _ _).symm
        rw [← hsum_eq]
        exact (Finset.sum_congr rfl fun k _ => by
          rw [LinearMap.smul_apply, smul_eq_mul]; rfl).trans hfun
      exact inner_self_eq_zero.mp hdot
    let w : ι → ℝ := fun k => c k / ∑ j : ι, c j
    have hw0 : ∀ k, 0 ≤ w k := fun k => div_nonneg (hc k) hS_pos.le
    have hw1 : ∑ k : ι, w k = 1 := by
      simp only [w, ← Finset.sum_div, div_self hS_pos.ne']
    have hcomb : ∑ k : ι, w k • T k = 0 := by
      have : ∑ k : ι, w k • T k = (∑ j : ι, c j)⁻¹ • ∑ k : ι, c k • T k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [w, div_eq_inv_mul, mul_smul]
      rw [this, hvec_zero, smul_zero]
    have hmem : (0 : ℝ³) ∈ convexHull ℝ (Set.range T) := by
      rw [← hcomb]
      exact (convex_convexHull ℝ (Set.range T)).sum_mem
        (fun k _ => hw0 k) hw1 (fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩)
    exact hnot hmem

/-- **Four-torque Carathéodory certificate theorem (Task 29, part 2b):**
No spin `ω : ℝ³` makes all `⟪ω, T k⟫` strictly positive if and only if `0`
lies in the convex hull of a subset of at most **four** torque vectors. -/
theorem blocked_iff_exists_card_le_four_zero_mem_convexHull {ι : Type*} [Fintype ι]
    (T : ι → ℝ³) :
    (¬ ∃ ω : ℝ³, ∀ k : ι, 0 < ⟪ω, T k⟫) ↔
      ∃ S : Finset ℝ³, (S : Set ℝ³) ⊆ Set.range T ∧ S.card ≤ 4 ∧
        (0 : ℝ³) ∈ convexHull ℝ (S : Set ℝ³) := by
  rw [exists_spin_iff_zero_not_mem_convexHull, not_not]
  constructor
  · intro h0
    rw [convexHull_eq_union] at h0
    simp only [Set.mem_iUnion, exists_prop] at h0
    obtain ⟨S, hsub, hind, hmem⟩ := h0
    have hcard : S.card ≤ 4 := by
      by_cases hne : S.Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        have hli : LinearIndependent ℝ (fun q : {x : S // x ≠ ⟨p₀, hp₀⟩} => (q.1 : ℝ³) - p₀) :=
          (affineIndependent_iff_linearIndependent_vsub ℝ (fun p : S => (p : ℝ³)) ⟨p₀, hp₀⟩).mp hind
        have hle := hli.fintype_card_le_finrank
        have hrank : Module.finrank ℝ ℝ³ = 3 := by simp
        have hfc : Fintype.card {x : S // x ≠ ⟨p₀, hp₀⟩} = S.card - 1 := by
          simp [Fintype.card_subtype_compl]
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨S, hsub, hcard, hmem⟩
  · rintro ⟨S, hsub, _, hmem⟩
    exact convexHull_mono hsub hmem

/-- **Expansion of a torque balance into contact weights (Task 29, part 3):**
Given a convex combination `∑_g α_g • T_g = 0` (`α_g ≥ 0`, `∑ α_g = 1`) of
zero-force contact groups (`λ_{g,i} ≥ 0`, `∑_i λ_{g,i} > 0`,
`∑_i λ_{g,i} • m_i = 0`, `T_g = ∑_i λ_{g,i} • cross x_i m_i`), the expanded
contact weights `w_i = ∑_g α_g * λ_{g,i}` are nonnegative, have strictly
positive total weight, zero net force, and zero net torque. -/
theorem expand_torque_balance {G ι : Type*} [Fintype G] [Fintype ι]
    (m x : ι → ℝ³) (lam : G → ι → ℝ) (α : G → ℝ)
    (hlam0 : ∀ g i, 0 ≤ lam g i)
    (hlam_pos : ∀ g, 0 < ∑ i : ι, lam g i)
    (hforce : ∀ g, ∑ i : ι, lam g i • m i = 0)
    (hα0 : ∀ g, 0 ≤ α g) (hα1 : ∑ g : G, α g = 1)
    (htorque : ∑ g : G, α g • (∑ i : ι, lam g i • cross (x i) (m i)) = 0) :
    let w : ι → ℝ := fun i => ∑ g : G, α g * lam g i
    (∀ i, 0 ≤ w i) ∧
    (0 < ∑ i : ι, w i) ∧
    (∑ i : ι, w i • m i = 0) ∧
    (∑ i : ι, w i • cross (x i) (m i) = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact Finset.sum_nonneg fun g _ => mul_nonneg (hα0 g) (hlam0 g i)
  · have hswap : ∑ i : ι, ∑ g : G, α g * lam g i = ∑ g : G, α g * (∑ i : ι, lam g i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hex : ∃ g : G, 0 < α g := by
      by_contra hall; push Not at hall
      have : ∑ g : G, α g ≤ 0 := Finset.sum_nonpos fun g _ => hall g
      linarith
    obtain ⟨g0, hg0⟩ := hex
    exact lt_of_lt_of_le (mul_pos hg0 (hlam_pos g0))
      (Finset.single_le_sum (fun g _ => mul_nonneg (hα0 g) (hlam_pos g).le) (Finset.mem_univ g0))
  · calc ∑ i : ι, (∑ g : G, α g * lam g i) • m i
        = ∑ i : ι, ∑ g : G, α g • (lam g i • m i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun g _ => by rw [mul_smul]
      _ = ∑ g : G, α g • (∑ i : ι, lam g i • m i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ => (Finset.smul_sum).symm
      _ = 0 := by simp [hforce]
  · calc ∑ i : ι, (∑ g : G, α g * lam g i) • cross (x i) (m i)
        = ∑ i : ι, ∑ g : G, α g • (lam g i • cross (x i) (m i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun g _ => by rw [mul_smul]
      _ = ∑ g : G, α g • (∑ i : ι, lam g i • cross (x i) (m i)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ => (Finset.smul_sum).symm
      _ = 0 := htorque

/-- **Raw-contact soundness of a four-torque certificate (Task 29):**
If at most four admissible zero-force groups (`λ_{g,i} ≥ 0`, `∑ λ_{g,i} > 0`,
`∑ λ_{g,i} • m_i = 0`) have `0` in the convex hull of their torque vectors
`T_g = ∑ λ_{g,i} • cross (x i) (m i)`, then NO rigid motion `(ω, τ)` makes
all raw contact slacks `⟪m i, cross ω (x i) + τ⟫` strictly positive. -/
theorem raw_contacts_blocked_of_four_torques {G ι : Type*} [Fintype G] [Fintype ι]
    (m x : ι → ℝ³) (lam : G → ι → ℝ)
    (hlam0 : ∀ g i, 0 ≤ lam g i)
    (hlam_pos : ∀ g, 0 < ∑ i : ι, lam g i)
    (hforce : ∀ g, ∑ i : ι, lam g i • m i = 0)
    (hfour : ∃ S : Finset ℝ³,
      (S : Set ℝ³) ⊆ Set.range (fun g => ∑ i : ι, lam g i • cross (x i) (m i)) ∧
      S.card ≤ 4 ∧ (0 : ℝ³) ∈ convexHull ℝ (S : Set ℝ³)) :
    ¬ ∃ ω τ : ℝ³, ∀ i : ι, 0 < ⟪m i, cross ω (x i) + τ⟫ := by
  rintro ⟨ω, τ, hpos⟩
  have hspin : ∀ g : G, 0 < ⟪ω, ∑ i : ι, lam g i • cross (x i) (m i)⟫ := by
    intro g
    have hτ_zero : ∑ i : ι, lam g i * ⟪m i, τ⟫ = 0 := by
      have : ⟪∑ i : ι, lam g i • m i, τ⟫ = 0 := by rw [hforce g, inner_zero_left]
      simpa [sum_inner, real_inner_smul_left] using this
    have heq : ⟪ω, ∑ i : ι, lam g i • cross (x i) (m i)⟫ =
        ∑ i : ι, lam g i * ⟪m i, cross ω (x i) + τ⟫ := by
      rw [inner_sum]
      calc ∑ i : ι, ⟪ω, lam g i • cross (x i) (m i)⟫
          = ∑ i : ι, lam g i * ⟪m i, cross ω (x i)⟫ :=
            Finset.sum_congr rfl fun i _ => by
              rw [real_inner_smul_right, ← inner_cross_eq_torque]
        _ = (∑ i : ι, lam g i * ⟪m i, cross ω (x i)⟫) +
            (∑ i : ι, lam g i * ⟪m i, τ⟫) := by rw [hτ_zero, add_zero]
        _ = ∑ i : ι, lam g i * ⟪m i, cross ω (x i) + τ⟫ := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [inner_add_right]; ring
    rw [heq]
    have hex : ∃ i : ι, 0 < lam g i := by
      by_contra hall; push Not at hall
      have : ∑ i : ι, lam g i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith [hlam_pos g]
    obtain ⟨i0, hi0⟩ := hex
    exact lt_of_lt_of_le (mul_pos hi0 (hpos i0))
      (Finset.single_le_sum (fun i _ => mul_nonneg (hlam0 g i) (hpos i).le) (Finset.mem_univ i0))
  exact (blocked_iff_exists_card_le_four_zero_mem_convexHull _).mpr hfour ⟨ω, hspin⟩

/-- Admissible opposite pair of contact indices `(i, j)` (Task 29). -/
def IsOppPair {ι : Type*} (u : ℝ³) (m : ι → ℝ³) (p : ι × ι) : Prop :=
  ⟪u, cross (m p.1) (m p.2)⟫ = 0 ∧ ⟪m p.1, m p.2⟫ < 0

/-- Admissible surrounding triple of contact indices `(i, j, k)` (Task 29). -/
def IsSurrTriple {ι : Type*} (u : ℝ³) (m : ι → ℝ³) (t : ι × ι × ι) : Prop :=
  let di := ⟪u, cross (m t.2.1) (m t.2.2)⟫
  let dj := ⟪u, cross (m t.2.2) (m t.1)⟫
  let dk := ⟪u, cross (m t.1) (m t.2.1)⟫
  (0 < di ∧ 0 < dj ∧ 0 < dk) ∨ (di < 0 ∧ dj < 0 ∧ dk < 0)

/-- Index type of **only** admissible opposite pairs and surrounding triples.
No dummy zero torques are included for inadmissible subsets. -/
abbrev AdmissibleGroup {ι : Type*} (u : ℝ³) (m : ι → ℝ³) :=
  {p : ι × ι // IsOppPair u m p} ⊕ {t : ι × ι × ι // IsSurrTriple u m t}

/-- Torque vector `T_g = ∑ λ_{g,i} • (x_i × m_i)` for an admissible group,
using the exact balancing weights from `TranslationElimPhysical`. -/
noncomputable def groupTorque {ι : Type*} (u : ℝ³) (m x : ι → ℝ³)
    (g : AdmissibleGroup u m) : ℝ³ :=
  match g with
  | Sum.inl ⟨(i, j), _⟩ =>
      (-⟪m i, m j⟫) • cross (x i) (m i) + ⟪m i, m i⟫ • cross (x j) (m j)
  | Sum.inr ⟨(i, j, k), _⟩ =>
      |⟪u, cross (m j) (m k)⟫| • cross (x i) (m i) +
      |⟪u, cross (m k) (m i)⟫| • cross (x j) (m j) +
      |⟪u, cross (m i) (m j)⟫| • cross (x k) (m k)

/-- **Full iff characterization of blocked raw contacts by at most four
admissible torques (Task 29):**
For any nonzero view `u`, any finite index type `ι` (including empty `ι` and
genuine zero torques), any nonzero normals `m i` perpendicular to `u`, and any
contact positions `x i`, there is no rigid motion `(ω, τ)` with
`0 < ⟪m i, cross ω (x i) + τ⟫` for all `i` **if and only if** `0` lies in the
convex hull of at most **four** torque vectors from `AdmissibleGroup u m`. -/
theorem raw_contacts_blocked_iff_four_torques {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ℝ³} (hu : u ≠ 0) (m x : ι → ℝ³)
    (hm_ne : ∀ i, m i ≠ 0) (hm_orth : ∀ i, ⟪u, m i⟫ = 0) :
    (¬ ∃ ω τ : ℝ³, ∀ i : ι, 0 < ⟪m i, cross ω (x i) + τ⟫) ↔
      ∃ S : Finset ℝ³,
        (S : Set ℝ³) ⊆ Set.range (groupTorque u m x) ∧
        S.card ≤ 4 ∧ (0 : ℝ³) ∈ convexHull ℝ (S : Set ℝ³) := by
  classical
  obtain ⟨e₁, e₂, e₃, c, hc, huc, hbasis, he11, he22, he33, he12, he13, he23, hcross12⟩ :=
    exists_right_handed_frame hu
  have hm_orth3 : ∀ i, ⟪e₃, m i⟫ = 0 := fun i => by
    have h := hm_orth i
    rw [huc, real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left hc.ne'
  -- For any spin ω, translation feasibility ↔ strict positivity on every admissible torque.
  have hspin_iff : ∀ ω : ℝ³,
      (∃ τ : ℝ³, ∀ i : ι, 0 < ⟪m i, cross ω (x i) + τ⟫) ↔
      (∀ g : AdmissibleGroup u m, 0 < ⟪ω, groupTorque u m x g⟫) := by
    intro ω
    have hrew : (∃ τ : ℝ³, ∀ i : ι, 0 < ⟪m i, cross ω (x i) + τ⟫) ↔
        (∃ τ : ℝ³, ∀ i : ι, 0 < ⟪m i, cross ω (x i)⟫ + ⟪m i, τ⟫) := by
      simp only [inner_add_right]
    rw [hrew, show u = c • e₃ from huc,
      exists_translation3_iff_pairs_and_triples hc hbasis he11 he22 he33 he12 he13 he23
        hcross12 m (fun i => ⟪m i, cross ω (x i)⟫) hm_ne hm_orth3]
    constructor
    · rintro ⟨hpair, htri⟩ g
      rcases g with ⟨⟨i, j⟩, h1, h2⟩ | ⟨⟨i, j, k⟩, hs⟩
      · have hp := hpair i j h1 h2
        simpa only [groupTorque, inner_add_right, real_inner_smul_right,
          inner_cross_eq_torque] using hp
      · have ht := htri i j k hs
        simpa only [groupTorque, inner_add_right, real_inner_smul_right,
          inner_cross_eq_torque] using ht
    · intro h
      refine ⟨fun i j h1 h2 => ?_, fun i j k hs => ?_⟩
      · have hp := h (Sum.inl ⟨(i, j), h1, h2⟩)
        simpa only [groupTorque, inner_add_right, real_inner_smul_right,
          inner_cross_eq_torque] using hp
      · have ht := h (Sum.inr ⟨(i, j, k), hs⟩)
        simpa only [groupTorque, inner_add_right, real_inner_smul_right,
          inner_cross_eq_torque] using ht
  have heq : (∃ ω τ : ℝ³, ∀ i : ι, 0 < ⟪m i, cross ω (x i) + τ⟫) ↔
      (∃ ω : ℝ³, ∀ g : AdmissibleGroup u m, 0 < ⟪ω, groupTorque u m x g⟫) :=
    exists_congr hspin_iff
  rw [heq]
  exact blocked_iff_exists_card_le_four_zero_mem_convexHull (groupTorque u m x)

end MinimalityExtra.FourTorques
