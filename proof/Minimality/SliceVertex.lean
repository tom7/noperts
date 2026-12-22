module

public import Minimality.SliceAffine
public import Minimality.AdjAnchor
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Slice-Vertex Lemma (Support ≤ 3) and Carbon A197 Identities

This file formalizes HT128:
1. **`(SLICE-VERTEX LEMMA)`:**
   For symmetric generators `V : Fin n → Matrix (Fin 3) (Fin 3) ℝ` and `c : Fin 3 → ℝ`
   satisfying `(BOUNDED)` (`∀ nu ≥ 0, ∑ nu_i (V_i *ᵥ c) = 0 → nu = 0`), if `Psi` is affine
   on every depth slice `{G ∈ Q : G *ᵥ c = l}` and `0 < Psi (∑ i, nu_i • V_i)` for every
   nonzero `nu ≥ 0` of support size `≤ 3`, then `0 < Psi (∑ i, mu_i • V_i)` for every
   nonzero `mu ≥ 0` (i.e., every `G ∈ Q \ {0}`).
   Also includes an explicit `n = 4` counterexample when `(BOUNDED)` fails.
2. **`(A197 DEL-64-C2)`:**
   Exact closed form of `Delta_{64} · w_{C_2}` on a depth slice (verifying the exact sign
   of `det3 u₁ u₂ u₃` vs `Delta_{64} · w_{C_2}`).
3. **`(A197 B52 ANCHOR FAMILY)`:**
   For `q · c = 1` and `t = q · e_{52}`, `B_{52} = F_1 (z_6 - z_2) + F_2 (z_5 - z_2)`
   with `F_1 = e_{52}ᵀ G e_{52} + t (z_5 - z_2)` and `F_2 = (x_6 - x_2)ᵀ G e_{52} - t (z_6 - z_2)`.
4. **`(A197 v52-OBSTRUCTION)`:**
   For any `v_{52}`-trapezoid normal `v_{52} × u`, `(v_{52} × u) · w_{C_2}` is an exact
   multiple of `B_{52}(G)` (with explicit multiplier `alpha * (n_{52} · u)` for
   `w_{C_2} = alpha (n_{52} × G(x_2 - x_6))`).
5. **Satisfiability examples** for items 1 (`n = 4`) and 3.
-/

namespace Minimality.SliceVertex

open Matrix
open Minimality.Farkas3D
open Minimality.PointwiseCorner
open Minimality.LabelL1
open Minimality.SliceAffine

/-! ### 1. `(SLICE-VERTEX LEMMA)` (Support ≤ 3 Reduction) -/

/-- Support-bounded induction step: if `S.card > 3` and `nu ≥ 0` is supported on `S`
with `∃ i ∈ S, 0 < nu i`, and `(BOUNDED)` holds, then `nu` is a strict convex combination
of two nonnegative vectors `nu₁, nu₂` on the same slice `∑ nu_k • (V_k *ᵥ c)` each supported
on a strictly smaller subset of `S`. -/
lemma slice_support_step {n : ℕ} (V : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (c : Fin 3 → ℝ)
    (hbdd : ∀ nu : Fin n → ℝ, (∀ i, 0 ≤ nu i) →
      (∑ i, nu i • (V i *ᵥ c) = 0) → ∀ i, nu i = 0)
    (S : Finset (Fin n)) (hS : 3 < S.card)
    (nu : Fin n → ℝ) (hnu_nonneg : ∀ i, 0 ≤ nu i)
    (hnu_supp : ∀ i, i ∉ S → nu i = 0) (hnu_pos : ∃ i ∈ S, 0 < nu i) :
    ∃ (t : ℝ) (nu₁ nu₂ : Fin n → ℝ) (S₁ S₂ : Finset (Fin n)),
      0 ≤ t ∧ t ≤ 1 ∧
      S₁.card < S.card ∧ S₂.card < S.card ∧
      (∀ i, 0 ≤ nu₁ i) ∧ (∀ i, i ∉ S₁ → nu₁ i = 0) ∧ (∃ i ∈ S₁, 0 < nu₁ i) ∧
      (∀ i, 0 ≤ nu₂ i) ∧ (∀ i, i ∉ S₂ → nu₂ i = 0) ∧ (∃ i ∈ S₂, 0 < nu₂ i) ∧
      (∑ i, nu₁ i • (V i *ᵥ c) = ∑ i, nu i • (V i *ᵥ c)) ∧
      (∑ i, nu₂ i • (V i *ᵥ c) = ∑ i, nu i • (V i *ᵥ c)) ∧
      (∀ i, nu i = (1 - t) * nu₁ i + t * nu₂ i) := by
  classical
  -- Case 1: some element of `S` already has `nu i₀ = 0`
  by_cases hzero : ∃ i₀ ∈ S, nu i₀ = 0
  · rcases hzero with ⟨i₀, hi₀, hnu0⟩
    refine ⟨0, nu, nu, S.erase i₀, S.erase i₀, le_rfl, zero_le_one,
      Finset.card_erase_lt_of_mem hi₀, Finset.card_erase_lt_of_mem hi₀,
      hnu_nonneg, ?_, ?_, hnu_nonneg, ?_, ?_, rfl, rfl, fun i => by ring⟩
    · intro i hi
      by_cases heq : i = i₀
      · subst heq; exact hnu0
      · exact hnu_supp i (fun hmem => hi (Finset.mem_erase.mpr ⟨heq, hmem⟩))
    · rcases hnu_pos with ⟨j, hj, hjpos⟩
      have hne : j ≠ i₀ := fun heq => by subst heq; linarith
      exact ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, hjpos⟩
    · intro i hi
      by_cases heq : i = i₀
      · subst heq; exact hnu0
      · exact hnu_supp i (fun hmem => hi (Finset.mem_erase.mpr ⟨heq, hmem⟩))
    · rcases hnu_pos with ⟨j, hj, hjpos⟩
      have hne : j ≠ i₀ := fun heq => by subst heq; linarith
      exact ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, hjpos⟩
  · -- Case 2: `0 < nu i` for all `i ∈ S`. Build kernel vector `δ` on `S`.
    push Not at hzero
    have hnu_strict : ∀ i ∈ S, 0 < nu i := fun i hi =>
      lt_of_le_of_ne (hnu_nonneg i) (Ne.symm (hzero i hi))
    let φ : (S → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun δ => ∑ i : S, δ i • (V i.1 *ᵥ c)
        map_add' := fun δ₁ δ₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun a δ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul,
            ← Finset.smul_sum] }
    have hfin_lt : Module.finrank ℝ (Fin 3 → ℝ) < Module.finrank ℝ (S → ℝ) := by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      exact hS
    have hker : LinearMap.ker φ ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rcases Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hker) with ⟨δS, hδS_ne⟩
    have hδS_ker : φ δS.1 = 0 := LinearMap.mem_ker.mp δS.2
    have hδS_nonzero : δS.1 ≠ 0 := fun h => hδS_ne (Subtype.ext h)
    let δ : Fin n → ℝ := fun i => if h : i ∈ S then δS.1 ⟨i, h⟩ else 0
    have hδ_supp : ∀ i, i ∉ S → δ i = 0 := fun i hi => dite_eq_right hi
    have hδ_sum : ∑ i, δ i • (V i *ᵥ c) = 0 := by
      have h1 : (∑ i, δ i • (V i *ᵥ c)) = ∑ i ∈ S, δ i • (V i *ᵥ c) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hδ_supp i hi])
      have h2 : (∑ i ∈ S, δ i • (V i *ᵥ c)) = ∑ i : S, δS.1 i • (V i.1 *ᵥ c) := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [δ, dite_eq_left i.2]
      rw [h1, h2]
      exact hδS_ker
    have hδ_exists : ∃ i ∈ S, δ i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hδS_nonzero
      ext i
      have := hall i.1 i.2
      simp only [δ, dite_eq_left i.2] at this
      exact this
    have hpos_ex : ∃ i_pos ∈ S, 0 < δ i_pos := by
      by_contra hnp
      push Not at hnp
      have hneg_nonneg : ∀ i, 0 ≤ -δ i := fun i => by
        by_cases hi : i ∈ S
        · exact neg_nonneg.mpr (hnp i hi)
        · simp [hδ_supp i hi]
      have hneg_sum : ∑ i, (-δ i) • (V i *ᵥ c) = 0 := by
        simp only [neg_smul, Finset.sum_neg_distrib, hδ_sum, neg_zero]
      have hzero_all := hbdd (fun i => -δ i) hneg_nonneg hneg_sum
      rcases hδ_exists with ⟨i, _, hi⟩
      exact hi (neg_eq_zero.mp (hzero_all i))
    have hneg_ex : ∃ i_neg ∈ S, δ i_neg < 0 := by
      by_contra hnn
      push Not at hnn
      have hnonneg : ∀ i, 0 ≤ δ i := fun i => by
        by_cases hi : i ∈ S
        · exact hnn i hi
        · simp [hδ_supp i hi]
      have hzero_all := hbdd δ hnonneg hδ_sum
      rcases hδ_exists with ⟨i, _, hi⟩
      exact hi (hzero_all i)
    let Sp := S.filter (fun i => 0 < δ i)
    let Sn := S.filter (fun i => δ i < 0)
    have hSp_ne : Sp.Nonempty := by
      rcases hpos_ex with ⟨i, hi, hdi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hdi⟩⟩
    have hSn_ne : Sn.Nonempty := by
      rcases hneg_ex with ⟨i, hi, hdi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hdi⟩⟩
    let t_plus := Sp.inf' hSp_ne (fun i => nu i / δ i)
    let t_minus := Sn.inf' hSn_ne (fun i => nu i / (-δ i))
    rcases Finset.exists_mem_eq_inf' hSp_ne (fun i => nu i / δ i) with ⟨i₁, hi₁_mem, hi₁_eq⟩
    rcases Finset.exists_mem_eq_inf' hSn_ne (fun i => nu i / (-δ i)) with ⟨i₂, hi₂_mem, hi₂_eq⟩
    have hi₁_S : i₁ ∈ S := (Finset.mem_filter.mp hi₁_mem).1
    have hδ₁ : 0 < δ i₁ := (Finset.mem_filter.mp hi₁_mem).2
    have hi₂_S : i₂ ∈ S := (Finset.mem_filter.mp hi₂_mem).1
    have hδ₂ : δ i₂ < 0 := (Finset.mem_filter.mp hi₂_mem).2
    have htp_pos : 0 < t_plus := by
      change 0 < Sp.inf' hSp_ne (fun i => nu i / δ i)
      rw [hi₁_eq]
      exact div_pos (hnu_strict i₁ hi₁_S) hδ₁
    have htm_pos : 0 < t_minus := by
      change 0 < Sn.inf' hSn_ne (fun i => nu i / (-δ i))
      rw [hi₂_eq]
      exact div_pos (hnu_strict i₂ hi₂_S) (neg_pos.mpr hδ₂)
    let nu₁ : Fin n → ℝ := fun i => nu i - t_plus * δ i
    let nu₂ : Fin n → ℝ := fun i => nu i + t_minus * δ i
    have hnu₁_nonneg : ∀ i, 0 ≤ nu₁ i := fun i => by
      by_cases hiS : i ∈ S
      · by_cases hdi : 0 < δ i
        · have hle : t_plus ≤ nu i / δ i :=
            Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hiS, hdi⟩)
          have hmul : t_plus * δ i ≤ nu i := (le_div_iff₀ hdi).mp hle
          dsimp only [nu₁]; linarith
        · push Not at hdi
          have hmul : t_plus * δ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt htp_pos) hdi
          dsimp only [nu₁]; linarith [hnu_nonneg i]
      · simp [nu₁, hnu_supp i hiS, hδ_supp i hiS]
    have hnu₂_nonneg : ∀ i, 0 ≤ nu₂ i := fun i => by
      by_cases hiS : i ∈ S
      · by_cases hdi : δ i < 0
        · have hle : t_minus ≤ nu i / (-δ i) :=
            Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hiS, hdi⟩)
          have hmul : t_minus * (-δ i) ≤ nu i := (le_div_iff₀ (neg_pos.mpr hdi)).mp hle
          dsimp only [nu₂]; linarith
        · push Not at hdi
          have hmul : 0 ≤ t_minus * δ i := mul_nonneg (le_of_lt htm_pos) hdi
          dsimp only [nu₂]; linarith [hnu_nonneg i]
      · simp [nu₂, hnu_supp i hiS, hδ_supp i hiS]
    have hnu₁_i₁ : nu₁ i₁ = 0 := by
      dsimp only [nu₁]
      have htp : t_plus = nu i₁ / δ i₁ := hi₁_eq
      rw [htp, div_mul_cancel₀ _ (ne_of_gt hδ₁), sub_self]
    have hnu₂_i₂ : nu₂ i₂ = 0 := by
      dsimp only [nu₂]
      have htm : t_minus = nu i₂ / (-δ i₂) := hi₂_eq
      rw [htm]
      have : nu i₂ / (-δ i₂) * δ i₂ = -nu i₂ := by
        rw [div_neg, neg_mul, div_mul_cancel₀ _ (ne_of_lt hδ₂)]
      rw [this]; ring
    have hi₁_ne_i₂ : i₁ ≠ i₂ := fun heq => by rw [heq] at hδ₁; linarith
    have hnu₁_i₂_pos : 0 < nu₁ i₂ := by
      dsimp only [nu₁]
      have hneg : t_plus * δ i₂ < 0 := mul_neg_of_pos_of_neg htp_pos hδ₂
      linarith [hnu_strict i₂ hi₂_S]
    have hnu₂_i₁_pos : 0 < nu₂ i₁ := by
      dsimp only [nu₂]
      have hpos : 0 < t_minus * δ i₁ := mul_pos htm_pos hδ₁
      linarith [hnu_strict i₁ hi₁_S]
    let t := t_plus / (t_plus + t_minus)
    have hden_pos : 0 < t_plus + t_minus := add_pos htp_pos htm_pos
    refine ⟨t, nu₁, nu₂, S.erase i₁, S.erase i₂,
      le_of_lt (div_pos htp_pos hden_pos),
      (div_le_one hden_pos).mpr (by linarith),
      Finset.card_erase_lt_of_mem hi₁_S, Finset.card_erase_lt_of_mem hi₂_S,
      hnu₁_nonneg, ?_, ⟨i₂, Finset.mem_erase.mpr ⟨hi₁_ne_i₂.symm, hi₂_S⟩, hnu₁_i₂_pos⟩,
      hnu₂_nonneg, ?_, ⟨i₁, Finset.mem_erase.mpr ⟨hi₁_ne_i₂, hi₁_S⟩, hnu₂_i₁_pos⟩,
      ?_, ?_, ?_⟩
    · intro i hi
      by_cases heq : i = i₁
      · subst heq; exact hnu₁_i₁
      · have hiS : i ∉ S := fun h => hi (Finset.mem_erase.mpr ⟨heq, h⟩)
        simp [nu₁, hnu_supp i hiS, hδ_supp i hiS]
    · intro i hi
      by_cases heq : i = i₂
      · subst heq; exact hnu₂_i₂
      · have hiS : i ∉ S := fun h => hi (Finset.mem_erase.mpr ⟨heq, h⟩)
        simp [nu₂, hnu_supp i hiS, hδ_supp i hiS]
    · simp only [nu₁, sub_smul, Finset.sum_sub_distrib, ← smul_smul, ← Finset.smul_sum,
        hδ_sum, smul_zero, sub_zero]
    · simp only [nu₂, add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum,
        hδ_sum, smul_zero, add_zero]
    · intro i
      dsimp only [t, nu₁, nu₂]
      field_simp [ne_of_gt hden_pos]
      ring

theorem slice_vertex_aux {n : ℕ} (V : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (c : Fin 3 → ℝ)
    (hbdd : ∀ nu : Fin n → ℝ, (∀ i, 0 ≤ nu i) →
      (∑ i, nu i • (V i *ᵥ c) = 0) → ∀ i, nu i = 0)
    (Psi : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (haff : ∀ (nu₁ nu₂ : Fin n → ℝ),
      (∀ i, 0 ≤ nu₁ i) → (∀ i, 0 ≤ nu₂ i) →
      (∑ i, nu₁ i • (V i *ᵥ c) = ∑ i, nu₂ i • (V i *ᵥ c)) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Psi ((1 - t) • (∑ i, nu₁ i • V i) + t • (∑ i, nu₂ i • V i)) =
        (1 - t) * Psi (∑ i, nu₁ i • V i) + t * Psi (∑ i, nu₂ i • V i))
    (hvert : ∀ S : Finset (Fin n), S.card ≤ 3 →
      ∀ nu : Fin n → ℝ, (∀ i, 0 ≤ nu i) → (∀ i, i ∉ S → nu i = 0) →
      (∃ i ∈ S, 0 < nu i) → 0 < Psi (∑ i, nu i • V i))
    (k : ℕ) :
    ∀ S : Finset (Fin n), S.card ≤ k →
      ∀ nu : Fin n → ℝ, (∀ i, 0 ≤ nu i) → (∀ i, i ∉ S → nu i = 0) →
      (∃ i ∈ S, 0 < nu i) → 0 < Psi (∑ i, nu i • V i) := by
  induction k with
  | zero =>
    intro S hSk nu _ _ ⟨i, hi, _⟩
    have : S.card = 0 := Nat.le_zero.mp hSk
    rw [Finset.card_eq_zero] at this
    subst this
    simp at hi
  | succ k ih =>
    intro S hSk nu hnu_nonneg hnu_supp hnu_pos
    by_cases hle3 : S.card ≤ 3
    · exact hvert S hle3 nu hnu_nonneg hnu_supp hnu_pos
    · have hgt3 : 3 < S.card := Nat.lt_of_not_ge hle3
      rcases slice_support_step V c hbdd S hgt3 nu hnu_nonneg hnu_supp hnu_pos with
        ⟨t, nu₁, nu₂, S₁, S₂, ht0, ht1, hS₁, hS₂,
         h1_nn, h1_supp, h1_pos, h2_nn, h2_supp, h2_pos, hs1, hs2, hcomb⟩
      have hpos1 : 0 < Psi (∑ i, nu₁ i • V i) :=
        ih S₁ (Nat.le_of_lt_succ (lt_of_lt_of_le hS₁ hSk)) nu₁ h1_nn h1_supp h1_pos
      have hpos2 : 0 < Psi (∑ i, nu₂ i • V i) :=
        ih S₂ (Nat.le_of_lt_succ (lt_of_lt_of_le hS₂ hSk)) nu₂ h2_nn h2_supp h2_pos
      have heqG : (∑ i, nu i • V i) =
          (1 - t) • (∑ i, nu₁ i • V i) + t • (∑ i, nu₂ i • V i) := by
        simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hcomb i]
      rw [heqG, haff nu₁ nu₂ h1_nn h2_nn (hs1.trans hs2.symm) t ht0 ht1]
      by_cases ht_zero : t = 0
      · subst ht_zero; simpa using hpos1
      · by_cases ht_one : t = 1
        · subst ht_one; simpa using hpos2
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
          have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_one)
          exact add_pos (mul_pos h1t_pos hpos1) (mul_pos ht_pos hpos2)

/-- **`(SLICE-VERTEX LEMMA)`:**
Let `V : Fin n → Matrix (Fin 3) (Fin 3) ℝ` be generators and `c : Fin 3 → ℝ` satisfy
`(BOUNDED)` (`∀ nu ≥ 0, ∑ nu_i (V_i *ᵥ c) = 0 → nu = 0`).
If `Psi` is affine on every depth slice in the cone `Q = {∑ mu_i V_i : mu ≥ 0}` and
`0 < Psi (∑ i, nu_i • V_i)` for every nonzero `nu ≥ 0` supported on `≤ 3` generators,
then `0 < Psi (∑ i, mu_i • V_i)` for every nonzero `mu ≥ 0` (i.e. every `G ∈ Q \ {0}`). -/
theorem slice_vertex_lemma {n : ℕ} (V : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (c : Fin 3 → ℝ)
    (hbdd : ∀ nu : Fin n → ℝ, (∀ i, 0 ≤ nu i) →
      (∑ i, nu i • (V i *ᵥ c) = 0) → ∀ i, nu i = 0)
    (Psi : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (haff : ∀ G G' : Matrix (Fin 3) (Fin 3) ℝ,
      (∃ mu : Fin n → ℝ, (∀ i, 0 ≤ mu i) ∧ G = ∑ i, mu i • V i) →
      (∃ mu' : Fin n → ℝ, (∀ i, 0 ≤ mu' i) ∧ G' = ∑ i, mu' i • V i) →
      G *ᵥ c = G' *ᵥ c →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Psi ((1 - t) • G + t • G') = (1 - t) * Psi G + t * Psi G')
    (hvert : ∀ S : Finset (Fin n), S.card ≤ 3 →
      ∀ nu : Fin n → ℝ, (∀ i, 0 ≤ nu i) → (∀ i, i ∉ S → nu i = 0) →
      (∃ i ∈ S, 0 < nu i) → 0 < Psi (∑ i, nu i • V i))
    (mu : Fin n → ℝ) (hmu_nonneg : ∀ i, 0 ≤ mu i) (hmu_pos : ∃ i, 0 < mu i) :
    0 < Psi (∑ i, mu i • V i) := by
  have haff' : ∀ (nu₁ nu₂ : Fin n → ℝ),
      (∀ i, 0 ≤ nu₁ i) → (∀ i, 0 ≤ nu₂ i) →
      (∑ i, nu₁ i • (V i *ᵥ c) = ∑ i, nu₂ i • (V i *ᵥ c)) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Psi ((1 - t) • (∑ i, nu₁ i • V i) + t • (∑ i, nu₂ i • V i)) =
        (1 - t) * Psi (∑ i, nu₁ i • V i) + t * Psi (∑ i, nu₂ i • V i) := by
    intro nu₁ nu₂ h1 h2 hs t ht0 ht1
    apply haff _ _ ⟨nu₁, h1, rfl⟩ ⟨nu₂, h2, rfl⟩
    · simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, hs]
    · exact ht0
    · exact ht1
  rcases hmu_pos with ⟨i₀, hi₀⟩
  exact slice_vertex_aux V c hbdd Psi haff' hvert n Finset.univ
    (by simp) mu hmu_nonneg (fun i hi => absurd (Finset.mem_univ i) hi)
    ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-! ### 2. `(A197 DEL-64-C2)` -/

section FrameA197

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

def vx2 : Fin 3 → ℝ := ![0, 1, 0]
def vx6 : Fin 3 → ℝ := ![0, 0, 1]
def vc : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]
def vx4 : Fin 3 → ℝ := ![a₄, b₄, c₄]
def vx5 : Fin 3 → ℝ := ![a₅, b₅, c₅]

def ve52 : Fin 3 → ℝ := vx2 - vx5 a₅ b₅ c₅
def ve64 : Fin 3 → ℝ := vx4 a₄ b₄ c₄ - vx6

def vz (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ vc a₃ b₃ c₃)

/-! ### 3. `(A197 B52 ANCHOR FAMILY)` -/

/-! ### 4. `(A197 v52-OBSTRUCTION)` -/

end FrameA197

/-! ### 5. Satisfiability Examples -/

/-- Satisfiability example 1: `slice_vertex_lemma` on `n = 4` generators
`V₀ = diag(1,0,0), V₁ = diag(0,1,0), V₂ = diag(0,0,1), V₃ = diag(1,1,1)` with `c = ![1,1,1]`
and `Psi(G) = G 0 0 + G 1 1 + G 2 2`. -/
example :
    let V : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
      ![ !![1, 0, 0; 0, 0, 0; 0, 0, 0],
         !![0, 0, 0; 0, 1, 0; 0, 0, 0],
         !![0, 0, 0; 0, 0, 0; 0, 0, 1],
         !![1, 0, 0; 0, 1, 0; 0, 0, 1] ]
    let Psi : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun G => G 0 0 + G 1 1 + G 2 2
    0 < Psi (∑ i, (![(1 : ℝ), 2, 3, 4] i) • V i) := by
  refine slice_vertex_lemma
    ![ !![(1 : ℝ), 0, 0; 0, 0, 0; 0, 0, 0],
       !![0, 0, 0; 0, 1, 0; 0, 0, 0],
       !![0, 0, 0; 0, 0, 0; 0, 0, 1],
       !![1, 0, 0; 0, 1, 0; 0, 0, 1] ]
    ![1, 1, 1] ?_ (fun G => G 0 0 + G 1 1 + G 2 2) ?_ ?_ ![1, 2, 3, 4] ?_ ?_
  · intro nu hnu hsum
    have h0 := congrFun hsum 0; have h1 := congrFun hsum 1; have h2 := congrFun hsum 2
    simp [Fin.sum_univ_four, Matrix.mulVec] at h0 h1 h2
    have hn0 : nu 0 = 0 := by linarith [hnu 0, hnu 3]
    have hn1 : nu 1 = 0 := by linarith [hnu 1, hnu 3]
    have hn2 : nu 2 = 0 := by linarith [hnu 2, hnu 3]
    have hn3 : nu 3 = 0 := by linarith [hnu 0, hnu 3]
    intro i; fin_cases i <;> assumption
  · intro G G' _ _ _ t _ _
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · intro S _ nu hnu _ ⟨i, _, hi⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      rfl | rfl | rfl | rfl <;> linarith [hnu 0, hnu 1, hnu 2, hnu 3]
  · intro i; fin_cases i <;> norm_num
  · exact ⟨0, by norm_num⟩

/-- Satisfiability example 2 (item 3): `a197_b52_anchor_family` on `G = 1` at rational shape
with `q = ![1, 0, 0]` (`q · c = 1`). -/
example :
    let a₃ : ℝ := 1; let b₃ : ℝ := 1/2; let c₃ : ℝ := 1/2
    let a₅ : ℝ := 1; let b₅ : ℝ := 0; let c₅ : ℝ := -1/2
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    let q : Fin 3 → ℝ := ![1, 0, 0]
    q ⬝ᵥ vc a₃ b₃ c₃ = 1 ∧ 0 < B52 a₃ b₃ c₃ a₅ b₅ c₅ G := by
  have hB : B52 1 (1/2) (1/2) 1 0 (-1/2) (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (ve52 1 0 (-1/2) ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ve52 1 0 (-1/2))) *
        (vz 1 (1/2) (1/2) 1 vx6 - vz 1 (1/2) (1/2) 1 vx2) +
      ((vx6 - vx2) ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ve52 1 0 (-1/2))) *
        (vz 1 (1/2) (1/2) 1 (vx5 1 0 (-1/2)) - vz 1 (1/2) (1/2) 1 vx2) := rfl
  constructor
  · simp only [vc, dotProduct_fin3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [hB]
    simp only [vz, ve52, vc, vx2, vx5, vx6,
      Matrix.one_apply, Matrix.mulVec, dotProduct_fin3, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

end Minimality.SliceVertex
