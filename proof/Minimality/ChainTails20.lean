module

public import Minimality.ChainTails18

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# ChainTails20 — Carbon A344 `[ID-H34-V012]` & `N₇.V012 = 0` boundary (`HT272`)

1. **`[ID-H34-V012]` (`id_h34_v012`):**
   `(-F.f 0 (x 4)) * ⟪x 3 - x 0, V012 x⟫ - (-F.f 0 (x 3)) * ⟪x 4 - x 0, V012 x⟫ > 0`
   from `S0xFac 9 s0x_S24 x`, `0 < t`, and `x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)`.
   Kills `z₃ ≤ z₀ ≤ z₄` unconditionally, discharging `Z4LtZ3OrZ0` / `Z4LtZ3WhenZ5Z0LeZ4`
   on `0234` (all tie cases included).
2. **`N₇.V012 = 0` boundary (`g10du_not_S2_n7_eq_zero_flip_v1`):**
   Closes `⟪F.N 7, V012 x⟫ = 0 ∧ 0 < ⟪F.N 6, V012 x⟫ ∧ (0 ≤ z₄ - z₀ ∨ z₃ - z₀ ≤ 0)`
   by flipping `v₁` to `-((F.N 0 × (x 2 - x 0)) × F.N 0)` (which is `c₁ • (x 0 - x 2)`).
   Note: `⟪F.N 4, V012 x⟫ < 0` is strictly `< 0` when `⟪F.N 7, V012 x⟫ = 0` (from `CbarIn`),
   here taken as `⟪F.N 4, V012 x⟫ < 0` or `⟪F.N 4, V012 x⟫ ≤ 0`? Wait: if `N₄.V012 = 0`,
   flipping `v₁` would give `-⟪F.N 4, x 0 - x 2⟫ = -F.f 4 (x 2) > 0` wait — `-F.f 4 (x 2) > 0`!
   So `N₄.V012 ≤ 0` (`BoxL1a`) ALREADY works even with flipped `v₁`!
3. **`g10du_closed_of_not_S2_v3`:**
   Replaces `Z4LtZ3WhenZ5Z0LeZ4` completely and isolates only `Z5GtZ2WhenN6Neg` and the
   `N₇.V012 = 0` subcase `(⟪F.N 6, V012 x⟫ ≤ 0 ∨ (z₄ < z₀ ∧ z₀ < z₃))`.
-/

namespace Minimality.ChainTails20

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.CircleViews2 Minimality.ChainTails14 Minimality.ChainTails15
  Minimality.ChainTails16 Minimality.ChainTails17 Minimality.ChainTails18 Minimality.EdgeOrient24

/-! ### 1. Carbon A344 `[ID-H34-V012]` -/

/-- Carbon A344 `[ID-H34-V012]`:
`(-F.f 0 (x 4)) * ⟪x 3 - x 0, V012 x⟫ - (-F.f 0 (x 3)) * ⟪x 4 - x 0, V012 x⟫ > 0`. -/
public theorem id_h34_v012 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < (-F.f 0 (x 4)) * ⟪x 3 - x 0, V012 x⟫ - (-F.f 0 (x 3)) * ⟪x 4 - x 0, V012 x⟫ := by
  have hE := frameE_det_ne_of_fac F
  set c0 := F.f 0 (x 4)
  set r0 := F.f 0 (x 3)
  set f0 := F.f 0 (x 5)
  have hc0_neg : c0 < 0 := F.neg 0 4 (by decide)
  have hf0_neg : f0 < 0 := F.neg 0 5 (by decide)
  have hr0_eq : r0 = s * c0 + t * f0 := by
    have h := congrArg (fun v : ℝ³ => ⟪F.N 0, v⟫) hx3
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
      F.zero 0 0 (by decide), sub_zero] at h
    exact h
  set w : ℝ³ := c0 • (x 3 - x 0) - r0 • (x 4 - x 0)
  have hw_eq : w = t • (c0 • (x 5 - x 0) - f0 • (x 4 - x 0)) := by
    dsimp [w]
    rw [hx3, hr0_eq]
    module
  -- Expand `w` in the `x 1`-frame `(x 0 - x 1, x 2 - x 1, x 6 - x 1)` using `0, 1, 2 ∈ S 0`
  have hw_n0 : ⟪F.N 0, w⟫ = 0 := by
    dsimp [w]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.inner_sub, F.zero 0 0 (by decide), sub_zero, sub_zero]
    ring
  -- Express `x 4 - x 0` and `x 5 - x 0` in `(x 0 - x 1, x 2 - x 1, x 6 - x 1)`
  have h4 := frame_eq x 1 0 2 6 hE 4
  have h5 := frame_eq x 1 0 2 6 hE 5
  -- Actually, write `w = a0 • (x 0 - x 1) + a1 • (x 2 - x 1) + a2 • (x 6 - x 1)` directly via `frame_eq`:
  -- Use `x i - x 0 = (x i - x 1) - (x 0 - x 1)`
  have hw_span : ∃ α β : ℝ, w = α • (x 0 - x 1) + β • (x 2 - x 0) := by
    have h3 := frame_eq x 1 0 2 6 hE 3
    have hx31 : x 3 - x 1 = Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
      have := congrArg (· - x 1) h3
      simp only [add_sub_cancel_left] at this
      rw [this]; ext k; simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]; ring
    have hx41 : x 4 - x 1 = Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
      have := congrArg (· - x 1) h4
      simp only [add_sub_cancel_left] at this
      rw [this]; ext k; simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]; ring
    set α := c0 * (Yf x 3 0 + Yf x 3 1 - 1) - r0 * (Yf x 4 0 + Yf x 4 1 - 1)
    set β := c0 * Yf x 3 1 - r0 * Yf x 4 1
    set γ := c0 * Yf x 3 2 - r0 * Yf x 4 2
    have hw_comb : w = α • (x 0 - x 1) + β • (x 2 - x 0) + γ • (x 6 - x 1) := by
      have h30 : x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) := by abel
      have h40 : x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
      have h21 : x 2 - x 1 = (x 2 - x 0) + (x 0 - x 1) := by abel
      dsimp [w, α, β, γ]
      rw [h30, h40, hx31, hx41, h21]
      module
    have hγ : γ = 0 := by
      have h0_6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
      have hdot := congrArg (fun v : ℝ³ => ⟪F.N 0, v⟫) hw_comb
      rw [hw_n0] at hdot
      simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
        F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide),
        sub_self, sub_zero, mul_zero, zero_add] at hdot
      exact (mul_eq_zero.mp hdot.symm).resolve_right h0_6.ne
    rw [hγ, zero_smul, add_zero] at hw_comb
    exact ⟨α, β, hw_comb⟩
  obtain ⟨α, β, hw_ab⟩ := hw_span
  have h2_w_neg : ⟪F.N 2, w⟫ < 0 := by
    rw [hw_eq, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.inner_sub, F.zero 2 0 (by decide), F.zero 2 5 (by decide), sub_self, sub_zero,
      mul_zero, zero_sub]
    have h24 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    exact mul_neg_of_pos_of_neg ht (neg_neg_of_pos (mul_pos_of_neg_of_neg hf0_neg h24))
  have hα_neg : α < 0 := by
    have hdot := congrArg (fun v : ℝ³ => ⟪F.N 2, v⟫) hw_ab
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
      F.zero 2 0 (by decide), F.zero 2 2 (by decide), sub_self, mul_zero, add_zero, sub_zero] at hdot
    rw [hdot] at h2_w_neg
    have h21 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
    nlinarith
  have hw_v012_neg : ⟪w, V012 x⟫ < 0 := by
    rw [hw_ab, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      v012_x20_eq_zero x, mul_zero, add_zero]
    exact mul_neg_of_neg_of_pos hα_neg (v012_z0_gt_z1 F)
  have h_id : (-c0) * ⟪x 3 - x 0, V012 x⟫ - (-r0) * ⟪x 4 - x 0, V012 x⟫ = -⟪w, V012 x⟫ := by
    simp only [w, inner_sub_left, real_inner_smul_left]
    ring
  rw [h_id]
  exact neg_pos.mpr hw_v012_neg

/-- `[ID-H34-V012]` kills `z₃ ≤ z₀ ≤ z₄` unconditionally. -/
public theorem not_z3_le_z0_le_z4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hz30 : ⟪x 3 - x 0, V012 x⟫ ≤ 0) (hz04 : 0 ≤ ⟪x 4 - x 0, V012 x⟫) :
    False := by
  have hpos := id_h34_v012 F ht hx3
  have hc0 : 0 < -F.f 0 (x 4) := neg_pos.mpr (F.neg 0 4 (by decide))
  have hr0 : 0 < -F.f 0 (x 3) := neg_pos.mpr (F.neg 0 3 (by decide))
  have h1 : (-F.f 0 (x 4)) * ⟪x 3 - x 0, V012 x⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0.le hz30
  have h2 : 0 ≤ (-F.f 0 (x 3)) * ⟪x 4 - x 0, V012 x⟫ := mul_nonneg hr0.le hz04
  linarith

/-! ### 2. `N₇.V012 = 0` boundary with flipped `v₁ = -((F.N 0 × (x 2 - x 0)) × F.N 0)` -/

private theorem r0432_a_mem'' : ∀ i : ZMod 4,
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0432_b_mem'' : ∀ i : ZMod 4,
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0234_a_mem'' : ∀ i : ZMod 4,
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) ∧
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0234_b_mem'' : ∀ i : ZMod 4,
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) ∧
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem inner_self_pos_of_ne {v : ℝ³} (hv : v ≠ 0) : 0 < ⟪v, v⟫ := by
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

private theorem orth_cross_eq_zero {a b w : ℝ³} (hperp : ⟪a, b⟫ = 0)
    (hcr_ne : Minimality.cross a b ≠ 0)
    (ha : ⟪w, a⟫ = 0) (hb : ⟪w, b⟫ = 0) (hc : ⟪w, Minimality.cross a b⟫ = 0) : w = 0 := by
  have ha_ne : a ≠ 0 := fun h0 => hcr_ne (by rw [h0]; ext k; simp [Minimality.cross]; fin_cases k <;> rfl)
  have hb_ne : b ≠ 0 := fun h0 => hcr_ne (by rw [h0]; ext k; simp [Minimality.cross]; fin_cases k <;> rfl)
  have ha2 : 0 < ⟪a, a⟫ := inner_self_pos_of_ne ha_ne
  have hb2 : 0 < ⟪b, b⟫ := inner_self_pos_of_ne hb_ne
  have hid : ⟪w, w⟫ * (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) -
      (⟪w, a⟫ ^ 2 * ⟪b, b⟫ + ⟪w, b⟫ ^ 2 * ⟪a, a⟫ - 2 * ⟪w, a⟫ * ⟪w, b⟫ * ⟪a, b⟫ +
        ⟪w, Minimality.cross a b⟫ ^ 2) = 0 := by
    simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  rw [hperp, ha, hb, hc] at hid
  have hw2 : ⟪w, w⟫ = 0 := by
    have hmul : ⟪w, w⟫ * (⟪a, a⟫ * ⟪b, b⟫) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (mul_pos ha2 hb2).ne'
  exact inner_self_eq_zero.mp hw2

private theorem lexPos3_or_neg {u₀ v₁ v₂ w : ℝ³}
    (hspan : ⟪w, u₀⟫ = 0 → ⟪w, v₁⟫ = 0 → ⟪w, v₂⟫ = 0 → False) :
    LexPos3 ⟪w, u₀⟫ ⟪w, v₁⟫ ⟪w, v₂⟫ ∨ LexPos3 ⟪-w, u₀⟫ ⟪-w, v₁⟫ ⟪-w, v₂⟫ := by
  by_cases h0 : ⟪w, u₀⟫ = 0
  · by_cases h1 : ⟪w, v₁⟫ = 0
    · have h2 : ⟪w, v₂⟫ ≠ 0 := fun h2 => hspan h0 h1 h2
      rcases lt_or_gt_of_ne h2 with h2lt | h2gt
      · refine Or.inr (Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩)
        · simp only [inner_neg_left, h0, neg_zero]
        · simp only [inner_neg_left, h1, neg_zero]
        · rw [inner_neg_left]; linarith
      · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, h2gt⟩⟩)
    · rcases lt_or_gt_of_ne h1 with h1lt | h1gt
      · refine Or.inr (Or.inr ⟨?_, Or.inl ?_⟩)
        · simp only [inner_neg_left, h0, neg_zero]
        · rw [inner_neg_left]; linarith
      · exact Or.inl (Or.inr ⟨h0, Or.inl h1gt⟩)
  · rcases lt_or_gt_of_ne h0 with h0lt | h0gt
    · exact Or.inr (Or.inl (by rw [inner_neg_left]; linarith))
    · exact Or.inl (Or.inl h0gt)

private theorem lexPos3_add_nonneg {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h1 : LexPos3 a₁ b₁ c₁) (h2 : LexPos3 a₂ b₂ c₂)
    (k₁ k₂ : ℝ) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hpos : 0 < k₁ ∨ 0 < k₂) :
    LexPos3 (k₁ * a₁ + k₂ * a₂) (k₁ * b₁ + k₂ * b₂) (k₁ * c₁ + k₂ * c₂) := by
  have lex_smul : ∀ {k a b c : ℝ}, 0 < k → LexPos3 a b c → LexPos3 (k * a) (k * b) (k * c) := by
    intro k a b c hk h
    rcases h with h0 | ⟨h0, h1 | ⟨h1, h2⟩⟩
    · exact Or.inl (mul_pos hk h0)
    · exact Or.inr ⟨by rw [h0, mul_zero], Or.inl (mul_pos hk h1)⟩
    · exact Or.inr ⟨by rw [h0, mul_zero], Or.inr ⟨by rw [h1, mul_zero], mul_pos hk h2⟩⟩
  have lex_add : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ},
      LexPos3 x₁ y₁ z₁ → LexPos3 x₂ y₂ z₂ → LexPos3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
    intro x₁ y₁ z₁ x₂ y₂ z₂ hx hy
    rcases hx with hx0 | ⟨hx0, hx1 | ⟨hx1, hx2⟩⟩ <;>
    rcases hy with hy0 | ⟨hy0, hy1 | ⟨hy1, hy2⟩⟩
    · exact Or.inl (add_pos hx0 hy0)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl (add_pos hx1 hy1)⟩
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, add_pos hx2 hy2⟩⟩
  rcases hpos with hk1p | hk2p
  · rcases eq_or_lt_of_le hk₂ with rfl | hk2p
    · simpa using lex_smul hk1p h1
    · exact lex_add (lex_smul hk1p h1) (lex_smul hk2p h2)
  · rcases eq_or_lt_of_le hk₁ with rfl | hk1p
    · simpa using lex_smul hk2p h2
    · exact lex_add (lex_smul hk1p h1) (lex_smul hk2p h2)

private theorem isRupert_of_rimFacings' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (u₀ v₁ v₂ : ℝ³) (hu₀ : u₀ ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hs24_off : ∀ i : ZMod k, ∀ q : Fin 7, q ≠ r i → q ≠ r (i + 1) →
      q ∉ s0x_S24 (a i) ∨ q ∉ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (a i), u₀⟫) (-⟪F.N (a i), v₁⟫) (-⟪F.N (a i), v₂⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (b i), u₀⟫ ⟪F.N (b i), v₁⟫ ⟪F.N (b i), v₂⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (r (i - 1)) - x (r i), u₀⟫
              ⟪x (r (i - 1)) - x (r i), v₁⟫
              ⟪x (r (i - 1)) - x (r i), v₂⟫ ∨
      LexPos3 ⟪x (r (i + 1)) - x (r i), u₀⟫
              ⟪x (r (i + 1)) - x (r i), v₁⟫
              ⟪x (r (i + 1)) - x (r i), v₂⟫) :
    IsRupert (univ.image x) := by
  have hedge : ∀ i : ZMod k, ∃ l : ℝ, l < 0 ∧
      x (r (i + 1)) - x (r i) = l • Minimality.cross (F.N (a i)) (F.N (b i)) := by
    intro i
    have hcr : Minimality.cross (F.N (a i)) (F.N (b i)) ≠ 0 := by
      intro h0
      have hd : Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) =
          ⟪x (r (i + 1)) - x (r i), Minimality.cross (F.N (a i)) (F.N (b i))⟫ := by
        simp only [Minimality.det3_expand, Minimality.cross, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, PiLp.inner_apply, Fin.sum_univ_three,
          RCLike.inner_apply, conj_trivial]; ring
      rw [h0, inner_zero_right] at hd
      linarith [hrim i]
    obtain ⟨l, hl⟩ := edge_smul_cross F (ha_mem i).1 (ha_mem i).2 (hb_mem i).1 (hb_mem i).2 hcr
    refine ⟨l, ?_, hl⟩
    have hdn := det3_edge_normals hl
    have hnn : 0 < ⟪Minimality.cross (F.N (a i)) (F.N (b i)),
                  Minimality.cross (F.N (a i)) (F.N (b i))⟫ := real_inner_self_pos.mpr hcr
    nlinarith [hrim i]
  have edge_q : ∀ (i : ZMod k) (q : Fin 7), q ≠ r i → q ≠ r (i + 1) →
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) u₀)
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) v₁)
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) v₂) := by
    intro i q hqi hqi1
    obtain ⟨l, hl0, hl⟩ := hedge i
    simp only [det3_edge F (ha_mem i).1 (hb_mem i).1 hl]
    have ha := F.le (a i) q
    have hb := F.le (b i) q
    have h1 : 0 ≤ (-l) * (-F.f (b i) (x q)) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ l * F.f (a i) (x q) := mul_nonneg_of_nonpos_of_nonpos hl0.le ha
    have hpos : 0 < (-l) * (-F.f (b i) (x q)) ∨ 0 < l * F.f (a i) (x q) := by
      rcases hs24_off i q hqi hqi1 with hqa | hqb
      · exact Or.inr (mul_pos_of_neg_of_neg hl0 (F.neg (a i) q hqa))
      · exact Or.inl (mul_pos (by linarith) (neg_pos.mpr (F.neg (b i) q hqb)))
    convert lexPos3_add_nonneg (hfaceA i) (hfaceB i) ((-l) * (-F.f (b i) (x q))) (l * F.f (a i) (x q)) h1 h2 hpos using 1 <;> ring
  refine isRupert_of_lex3_unimodal (univ.image x) u₀ v₁ v₂ hu₀ hk
    (fun i => x (r i)) (fun i => mem_image_of_mem x (mem_univ _)) ?_ ?_ huni
  · intro i j hji hji1
    exact edge_q i (r j) (fun h => hji (hr_inj h)) (fun h => hji1 (hr_inj h))
  · intro y hy hy' i
    obtain ⟨q, _, rfl⟩ := mem_image.mp hy
    exact edge_q i q (fun h => hy' i (by rw [h])) (fun h => hy' (i + 1) (by rw [h]))

private theorem r0432_off : ∀ (i : ZMod 4) (q : Fin 7),
    q ≠ (![0, 4, 3, 2] : ZMod 4 → Fin 7) i → q ≠ (![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) →
    q ∉ s0x_S24 ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i) ∨
    q ∉ s0x_S24 ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i) := by decide

private theorem r0234_off : ∀ (i : ZMod 4) (q : Fin 7),
    q ≠ (![0, 2, 3, 4] : ZMod 4 → Fin 7) i → q ≠ (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) →
    q ∉ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) ∨
    q ∉ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) := by decide

/-- Helper: `isRupert_of_lex3_unimodal` on `0-2-3-4` (or `0-4-3-2`) with flipped
`v₁ = -(F.N 0 × (x 2 - x 0)) × F.N 0` when `N₇.V012 = 0`, `N₄.V012 < 0`, `0 < N₆.V012`,
and `z₀ < z₄ ∨ z₃ < z₀`. -/
public theorem g10du_not_S2_n7_eq_zero_flip_v1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hOB : OB1 x) (hNotS2 : NotS2_V2 x F)
    (hn4_lt : ⟪F.N 4, V012 x⟫ < 0)
    (hn7_eq : ⟪F.N 7, V012 x⟫ = 0) (hn6_pos : 0 < ⟪F.N 6, V012 x⟫)
    (hz_case : 0 < ⟪x 4 - x 0, V012 x⟫ ∨ ⟪x 3 - x 0, V012 x⟫ < 0) :
    IsRupert (univ.image x) := by
  have hE_ne : (frameE x 1 0 2 6).det ≠ 0 := frameE_det_ne_of_fac F
  have h0 := rim0234_edge0_orient F
  have h1 := rim0234_edge1_orient F
  have hO34 := rim0234Orient34 F
  unfold Rim0234Orient34 at hO34
  obtain ⟨c, hc0, hu⟩ := v2_u0_pos_smul_V012 F hOB
  obtain ⟨c₁, hc1, hv1_orig⟩ := v2_v1_pos_smul_x20 F
  let u₀ := orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)
  let v₁ := -(Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0))
  let v₂ := -(F.N 0)
  have hu_eq : u₀ = c • V012 x := hu
  have hv1_eq : v₁ = c₁ • (x 0 - x 2) := by
    dsimp [v₁]; rw [hv1_orig, show x 0 - x 2 = -(x 2 - x 0) by abel, smul_neg]
  have hu0_ne : u₀ ≠ 0 := by
    intro h0u
    have hv := congrArg (fun v : ℝ³ => ⟪F.N 2, v⟫) h0u
    rw [inner_zero_right, hu_eq, real_inner_smul_right] at hv
    linarith [mul_pos hc0 (v012_f2_pos F hOB)]
  have hx20_ne : x 2 - x 0 ≠ 0 := by
    intro h0d
    have h := congrArg (fun v : ℝ³ => ⟪F.N 1, v⟫) h0d
    rw [inner_zero_right, F.inner_sub, F.zero 1 0 (by decide), sub_zero] at h
    linarith [F.neg 1 2 (by decide)]
  -- `z₂ < z₀` at level 1
  have h2_lt_0 : LexPos3 ⟪x 0 - x 2, u₀⟫ ⟪x 0 - x 2, v₁⟫ ⟪x 0 - x 2, v₂⟫ := by
    have h0z : ⟪x 0 - x 2, u₀⟫ = 0 := by
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, hu_eq, real_inner_smul_right,
        inner_neg_left, v012_x20_eq_zero x, neg_zero, mul_zero]
    have h1p : 0 < ⟪x 0 - x 2, v₁⟫ := by
      rw [hv1_eq, real_inner_smul_right]
      exact mul_pos hc1 (inner_self_pos_of_ne (by rw [show x 0 - x 2 = -(x 2 - x 0) by abel]; exact neg_ne_zero.mpr hx20_ne))
    exact Or.inr ⟨h0z, Or.inl h1p⟩
  -- `z₃ ≠ z₂` and `z₄ ≠ z₃` in `LexPos3`
  have horth_basis : ∀ w : ℝ³, ⟪w, u₀⟫ = 0 → ⟪w, v₁⟫ = 0 → ⟪w, v₂⟫ = 0 → w = 0 := by
    intro w hwu hwv1 hwv2
    have hw_x20 : ⟪w, x 2 - x 0⟫ = 0 := by
      rw [hv1_eq, real_inner_smul_right] at hwv1
      have h02 := (mul_eq_zero.mp hwv1).resolve_left hc1.ne'
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_right] at h02
      linarith
    have hw_n0 : ⟪w, F.N 0⟫ = 0 := by
      dsimp [v₂] at hwv2; rw [inner_neg_right] at hwv2; linarith
    have hperp0 : ⟪F.N 0, x 2 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide), sub_self]
    have hcr_ne : Minimality.cross (F.N 0) (x 2 - x 0) ≠ 0 := by
      intro h0c; apply hu0_ne; dsimp [u₀]; rw [h0c, smul_zero]
    have hwu_cr : ⟪w, Minimality.cross (F.N 0) (x 2 - x 0)⟫ = 0 := by
      dsimp [u₀] at hwu; rw [real_inner_smul_right] at hwu
      exact (mul_eq_zero.mp hwu).resolve_left (orientSign_ne_zero x)
    exact orth_cross_eq_zero hperp0 hcr_ne hw_n0 hw_x20 hwu_cr
  have h32_or : LexPos3 ⟪x 3 - x 2, u₀⟫ ⟪x 3 - x 2, v₁⟫ ⟪x 3 - x 2, v₂⟫ ∨
                LexPos3 ⟪x 2 - x 3, u₀⟫ ⟪x 2 - x 3, v₁⟫ ⟪x 2 - x 3, v₂⟫ := by
    have hne : x 3 - x 2 ≠ 0 := by
      intro h0d
      have h := congrArg (fun v : ℝ³ => ⟪F.N 0, v⟫) h0d
      rw [inner_zero_right, F.inner_sub, F.zero 0 2 (by decide), sub_zero] at h
      linarith [F.neg 0 3 (by decide)]
    simpa [show -(x 3 - x 2) = x 2 - x 3 by abel] using
      lexPos3_or_neg (fun h0 h1 h2 => hne (horth_basis (x 3 - x 2) h0 h1 h2))
  have h43_or : LexPos3 ⟪x 4 - x 3, u₀⟫ ⟪x 4 - x 3, v₁⟫ ⟪x 4 - x 3, v₂⟫ ∨
                LexPos3 ⟪x 3 - x 4, u₀⟫ ⟪x 3 - x 4, v₁⟫ ⟪x 3 - x 4, v₂⟫ := by
    have hne : x 4 - x 3 ≠ 0 := by
      intro h0d
      have h := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) h0d
      rw [inner_zero_right, F.inner_sub, F.zero 7 3 (by decide), sub_zero] at h
      linarith [F.neg 7 4 (by decide)]
    simpa [show -(x 4 - x 3) = x 3 - x 4 by abel] using
      lexPos3_or_neg (fun h0 h1 h2 => hne (horth_basis (x 4 - x 3) h0 h1 h2))
  -- Facings:
  have h0_lex : LexPos3 (-⟪F.N 0, u₀⟫) (-⟪F.N 0, v₁⟫) (-⟪F.N 0, v₂⟫) := by
    have h0u : -⟪F.N 0, u₀⟫ = 0 := by rw [hu_eq, real_inner_smul_right, v012_f0_eq_zero F, mul_zero, neg_zero]
    have h0v1 : -⟪F.N 0, v₁⟫ = 0 := by
      rw [hv1_eq, real_inner_smul_right, F.inner_sub, F.zero 0 0 (by decide), F.zero 0 2 (by decide), sub_self, mul_zero, neg_zero]
    have h0v2 : 0 < -⟪F.N 0, v₂⟫ := by dsimp [v₂]; rw [inner_neg_right, neg_neg]; exact nn24 F 0
    exact Or.inr ⟨h0u, Or.inr ⟨h0v1, h0v2⟩⟩
  have hf7_lex : LexPos3 (-⟪F.N 7, u₀⟫) (-⟪F.N 7, v₁⟫) (-⟪F.N 7, v₂⟫) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [hu_eq, real_inner_smul_right, hn7_eq, mul_zero, neg_zero]
    · rw [hv1_eq, real_inner_smul_right, F.inner_sub, F.zero 7 2 (by decide), sub_zero]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hc1 (F.neg 7 0 (by decide)))
  have hf4_lex : LexPos3 (-⟪F.N 4, u₀⟫) (-⟪F.N 4, v₁⟫) (-⟪F.N 4, v₂⟫) :=
    Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hn4_lt))
  have hf6_lex : LexPos3 ⟪F.N 6, u₀⟫ ⟪F.N 6, v₁⟫ ⟪F.N 6, v₂⟫ :=
    Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hn6_pos)
  have huni_both :
      (∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
        LexPos3 ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                 x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), u₀⟫
                ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                 x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), v₁⟫
                ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                 x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), v₂⟫ ∨
        LexPos3 ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                 x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), u₀⟫
                ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                 x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), v₁⟫
                ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                 x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), v₂⟫) ∧
      (∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
        LexPos3 ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                 x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), u₀⟫
                ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                 x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), v₁⟫
                ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                 x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), v₂⟫ ∨
        LexPos3 ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                 x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), u₀⟫
                ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                 x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), v₁⟫
                ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                 x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), v₂⟫) := by
    rcases hz_case with hz40 | hz30
    · have hz30_pos : 0 < ⟪x 3 - x 0, V012 x⟫ := by
        by_contra hle; exact not_z3_le_z0_le_z4 F ht hx3 (not_lt.mp hle) hz40.le
      have hz32_pos : 0 < ⟪x 3 - x 2, u₀⟫ := by
        rw [show x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) by abel, hu_eq, real_inner_smul_right,
          inner_sub_left, v012_x20_eq_zero x, sub_zero]
        exact mul_pos hc0 hz30_pos
      have hz40_pos : 0 < ⟪x 4 - x 0, u₀⟫ := by
        rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hz40
      rcases h43_or with h4_gt_3 | h3_gt_4
      · refine ⟨⟨3, fun i hi => ?_⟩, ⟨1, fun i hi => ?_⟩⟩
        · fin_cases i
          · exact Or.inl (Or.inl hz40_pos)
          · exact Or.inr (Or.inl hz32_pos)
          · exact Or.inr h4_gt_3
          · exact False.elim (hi rfl)
        · fin_cases i
          · exact Or.inr (Or.inl hz40_pos)
          · exact False.elim (hi rfl)
          · exact Or.inl h4_gt_3
          · exact Or.inl (Or.inl hz32_pos)
      · refine ⟨⟨2, fun i hi => ?_⟩, ⟨2, fun i hi => ?_⟩⟩
        · fin_cases i
          · exact Or.inl (Or.inl hz40_pos)
          · exact Or.inr (Or.inl hz32_pos)
          · exact False.elim (hi rfl)
          · exact Or.inl h3_gt_4
        · fin_cases i
          · exact Or.inr (Or.inl hz40_pos)
          · exact Or.inr h3_gt_4
          · exact False.elim (hi rfl)
          · exact Or.inl (Or.inl hz32_pos)
    · have hz40_neg : ⟪x 4 - x 0, V012 x⟫ < 0 := by
        by_contra hle; exact not_z3_le_z0_le_z4 F ht hx3 hz30.le (not_lt.mp hle)
      have hz04_pos : 0 < ⟪x 0 - x 4, u₀⟫ := by
        rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
        exact mul_pos hc0 (neg_pos.mpr hz40_neg)
      have hz23_pos : 0 < ⟪x 2 - x 3, u₀⟫ := by
        rw [show x 2 - x 3 = (x 2 - x 0) - (x 3 - x 0) by abel, hu_eq, real_inner_smul_right,
          inner_sub_left, v012_x20_eq_zero x, zero_sub]
        exact mul_pos hc0 (neg_pos.mpr hz30)
      rcases h43_or with h4_gt_3 | h3_gt_4
      · refine ⟨⟨0, fun i hi => ?_⟩, ⟨0, fun i hi => ?_⟩⟩
        · fin_cases i
          · exact False.elim (hi rfl)
          · exact Or.inl h2_lt_0
          · exact Or.inl (Or.inl hz23_pos)
          · exact Or.inr (Or.inl hz04_pos)
        · fin_cases i
          · exact False.elim (hi rfl)
          · exact Or.inl (Or.inl hz04_pos)
          · exact Or.inr (Or.inl hz23_pos)
          · exact Or.inr h2_lt_0
      · refine ⟨⟨0, fun i hi => ?_⟩, ⟨0, fun i hi => ?_⟩⟩
        · fin_cases i
          · exact False.elim (hi rfl)
          · exact Or.inl h2_lt_0
          · exact Or.inl (Or.inl hz23_pos)
          · exact Or.inr (Or.inl hz04_pos)
        · fin_cases i
          · exact False.elim (hi rfl)
          · exact Or.inl (Or.inl hz04_pos)
          · exact Or.inr (Or.inl hz23_pos)
          · exact Or.inr h2_lt_0
  rcases lt_or_gt_of_ne hE_ne with hdet_lt | hdet_gt
  · have hos : orientSign x = -1 := by unfold orientSign; simp [not_lt.mpr hdet_lt.le]
    rw [hos] at h0 h1 hO34
    have hrim_rev : ∀ i : ZMod 4, Minimality.det3
        (x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
         x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i))
        (F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i))
        (F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i)) < 0 := by
      intro i; fin_cases i
      · change Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
        rw [show x 4 - x 0 = -(x 0 - x 4) by abel]
        have hd : Minimality.det3 (-(x 0 - x 4)) (F.N 4) (F.N 3) =
            -Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) := by
          simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
        rw [hd]; linarith [hO34.2]
      · change Minimality.det3 (x 3 - x 4) (F.N 8) (F.N 3) < 0
        rw [show x 3 - x 4 = -(x 4 - x 3) by abel]
        have hd : Minimality.det3 (-(x 4 - x 3)) (F.N 8) (F.N 3) =
            -Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) := by
          simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
        rw [hd]; linarith [hO34.1]
      · change Minimality.det3 (x 2 - x 3) (F.N 7) (F.N 6) < 0
        rw [show x 2 - x 3 = -(x 3 - x 2) by abel]
        have hd : Minimality.det3 (-(x 3 - x 2)) (F.N 7) (F.N 6) =
            -Minimality.det3 (x 3 - x 2) (F.N 7) (F.N 6) := by
          simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
        rw [hd]; linarith [h1]
      · change Minimality.det3 (x 0 - x 2) (F.N 0) (F.N 2) < 0
        rw [show x 0 - x 2 = -(x 2 - x 0) by abel]
        have hd : Minimality.det3 (-(x 2 - x 0)) (F.N 0) (F.N 2) =
            -Minimality.det3 (x 2 - x 0) (F.N 0) (F.N 2) := by
          simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
        rw [hd]; linarith [h0]
    have hfaceA_rev : ∀ i : ZMod 4,
        LexPos3 (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), u₀⟫)
                (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), v₁⟫)
                (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), v₂⟫) := by
      intro i; fin_cases i
      · exact hf4_lex
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hNotS2.2))
      · exact hf7_lex
      · exact h0_lex
    have hfaceB_rev : ∀ i : ZMod 4,
        LexPos3 ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), u₀⟫
                ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), v₁⟫
                ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), v₂⟫ := by
      intro i; fin_cases i
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
      · exact hf6_lex
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
    exact isRupert_of_rimFacings' F u₀ v₁ v₂ hu0_ne (by decide : 3 ≤ 4) ![0, 4, 3, 2]
      (by decide : Function.Injective (![0, 4, 3, 2] : ZMod 4 → Fin 7))
      ![4, 8, 7, 0] ![3, 3, 6, 2] r0432_a_mem'' r0432_b_mem'' r0432_off
      hrim_rev hfaceA_rev hfaceB_rev huni_both.2
  · have hos : orientSign x = 1 := by unfold orientSign; simp [hdet_gt]
    rw [hos, one_mul] at h0 h1 hO34
    have hrim : ∀ i : ZMod 4, Minimality.det3
        (x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
         x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i))
        (F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i))
        (F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i)) < 0 := by
      intro i; fin_cases i
      · exact h0
      · exact h1
      · exact hO34.1
      · change Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0; simpa using hO34.2
    have hfaceA : ∀ i : ZMod 4,
        LexPos3 (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), u₀⟫)
                (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), v₁⟫)
                (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), v₂⟫) := by
      intro i; fin_cases i
      · exact h0_lex
      · exact hf7_lex
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hNotS2.2))
      · exact hf4_lex
    have hfaceB : ∀ i : ZMod 4,
        LexPos3 ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), u₀⟫
                ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), v₁⟫
                ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), v₂⟫ := by
      intro i; fin_cases i
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
      · exact hf6_lex
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
    exact isRupert_of_rimFacings' F u₀ v₁ v₂ hu0_ne (by decide : 3 ≤ 4) ![0, 2, 3, 4]
      (by decide : Function.Injective (![0, 2, 3, 4] : ZMod 4 → Fin 7))
      ![0, 7, 8, 4] ![2, 6, 3, 3] r0234_a_mem'' r0234_b_mem'' r0234_off
      hrim hfaceA hfaceB huni_both.1

/-! ### 3. `g10du_closed_of_not_S2_v3` (zero `Z4` hypothesis!) -/

/-- Remaining subcase on the codimension-1 boundary `⟪F.N 7, V012 x⟫ = 0`:
either `⟪F.N 4, V012 x⟫ = 0` or `⟪F.N 6, V012 x⟫ ≤ 0` or `z₄ ≤ z₀ ≤ z₃` (`z₄ < z₀ < z₃` + ties). -/
public def N7Eq0OpenSubcase (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 7, V012 x⟫ = 0 →
    (⟪F.N 4, V012 x⟫ = 0 ∨ ⟪F.N 6, V012 x⟫ ≤ 0 ∨
      (⟪x 4 - x 0, V012 x⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 0, V012 x⟫)) →
    IsRupert (univ.image x)

/-- Remaining subcase on `⟪F.N 6, V012 x⟫ < 0`: `0-2-5-3-4` with `z₃ < z₅` needs `z₄ < z₃ ∨ z₄ < z₀`. -/
public def Z4LtZ3OrZ0WhenN6Neg (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 6, V012 x⟫ < 0 → Z4LtZ3OrZ0 x

/-- **`¬S₂` theorem (`g10du_closed_of_not_S2_v3`):**
Completely discharges `Z4LtZ3OrZ0` / `Z4LtZ3WhenZ5Z0LeZ4` on `0 ≤ N₆.V012` (`0234`) via `[ID-H34-V012]`,
and closes the `N₇.V012 = 0` boundary when `0 < N₆.V012`, `N₄.V012 < 0`, and `z₀ < z₄ ∨ z₃ < z₀`. -/
public theorem g10du_closed_of_not_S2_v3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hOB : OB1 x) (hL1a : BoxL1a x F) (hNotS2 : NotS2_V2 x F)
    (hN7Bdry : N7Eq0OpenSubcase x F)
    (hZ52 : Z5GtZ2WhenN6Neg x F)
    (hZ4_n6 : Z4LtZ3OrZ0WhenN6Neg x F) :
    IsRupert (univ.image x) := by
  rcases eq_or_lt_of_le hL1a.1.2 with hn7_eq | hn7_lt
  · by_cases hn4 : ⟪F.N 4, V012 x⟫ = 0
    · exact hN7Bdry hn7_eq (Or.inl hn4)
    · have hn4_lt : ⟪F.N 4, V012 x⟫ < 0 := lt_of_le_of_ne hL1a.1.1 hn4
      by_cases hn6 : 0 < ⟪F.N 6, V012 x⟫
      · by_cases hz : 0 < ⟪x 4 - x 0, V012 x⟫ ∨ ⟪x 3 - x 0, V012 x⟫ < 0
        · exact g10du_not_S2_n7_eq_zero_flip_v1 F ht hx3 hOB hNotS2 hn4_lt hn7_eq hn6 hz
        · push Not at hz
          exact hN7Bdry hn7_eq (Or.inr (Or.inr hz))
      · exact hN7Bdry hn7_eq (Or.inr (Or.inl (not_lt.mp hn6)))
  · by_cases hn6 : 0 ≤ ⟪F.N 6, V012 x⟫
    · -- `0 ≤ N₆.V012`: `0234` / `0432` completely discharged via `[ID-H34-V012]`!
      have hE_ne : (frameE x 1 0 2 6).det ≠ 0 := frameE_det_ne_of_fac F
      have h0 := rim0234_edge0_orient F
      have h1 := rim0234_edge1_orient F
      have hO34 := rim0234Orient34 F
      unfold Rim0234Orient34 at hO34
      obtain ⟨c, hc0, hu⟩ := v2_u0_pos_smul_V012 F hOB
      let u₀ := orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)
      let v₁ := Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)
      let v₂ := -(F.N 0)
      have hu_eq : u₀ = c • V012 x := hu
      have h0_lt_2 : LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫ := by
        have h0z : ⟪x 2 - x 0, u₀⟫ = 0 := by
          rw [hu_eq, real_inner_smul_right, v012_x20_eq_zero x, mul_zero]
        exact Or.inr ⟨h0z, Or.inl (v2_v1_x20_pos F)⟩
      have h32_or := lexPos3_x32_or_x23 F
      have h43_or : LexPos3 ⟪x 4 - x 3, u₀⟫ ⟪x 4 - x 3, v₁⟫ ⟪x 4 - x 3, v₂⟫ ∨
                    LexPos3 ⟪x 3 - x 4, u₀⟫ ⟪x 3 - x 4, v₁⟫ ⟪x 3 - x 4, v₂⟫ := by
        have horth : ∀ w : ℝ³, ⟪w, u₀⟫ = 0 → ⟪w, v₁⟫ = 0 → ⟪w, v₂⟫ = 0 → w = 0 := by
          intro w hwu hwv1 hwv2
          obtain ⟨c₁, hc1, hv1⟩ := v2_v1_pos_smul_x20 F
          have hcr_ne : Minimality.cross (F.N 0) (x 2 - x 0) ≠ 0 := by
            intro h0c
            have h := congrArg (fun v : ℝ³ => ⟪F.N 2, v⟫) (show u₀ = 0 by dsimp [u₀]; rw [h0c, smul_zero])
            rw [inner_zero_right, hu_eq, real_inner_smul_right] at h
            linarith [mul_pos hc0 (v012_f2_pos F hOB)]
          have hwu_cr : ⟪w, Minimality.cross (F.N 0) (x 2 - x 0)⟫ = 0 := by
            dsimp [u₀] at hwu; rw [real_inner_smul_right] at hwu
            exact (mul_eq_zero.mp hwu).resolve_left (orientSign_ne_zero x)
          have hw_x20 : ⟪w, x 2 - x 0⟫ = 0 := by
            dsimp [v₁] at hwv1; rw [hv1, real_inner_smul_right] at hwv1
            exact (mul_eq_zero.mp hwv1).resolve_left hc1.ne'
          have hw_n0 : ⟪w, F.N 0⟫ = 0 := by
            dsimp [v₂] at hwv2; rw [inner_neg_right] at hwv2; linarith
          have hperp0 : ⟪F.N 0, x 2 - x 0⟫ = 0 := by
            rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide), sub_self]
          exact orth_cross_eq_zero hperp0 hcr_ne hw_n0 hw_x20 hwu_cr
        have hne : x 4 - x 3 ≠ 0 := by
          intro h0d
          have h := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) h0d
          rw [inner_zero_right, F.inner_sub, F.zero 7 3 (by decide), sub_zero] at h
          linarith [F.neg 7 4 (by decide)]
        simpa [show -(x 4 - x 3) = x 3 - x 4 by abel] using
          lexPos3_or_neg (fun h0' h1' h2' => hne (horth (x 4 - x 3) h0' h1' h2'))
      have hf4_lex := v2_f4_lexPos3_of_le F hOB hL1a.1.1
      have hf6_lex := v2_f6_lexPos3_of_nonneg F hOB hn6
      have h0_lex : LexPos3 (-⟪F.N 0, u₀⟫) (-⟪F.N 0, v₁⟫) (-⟪F.N 0, v₂⟫) := by
        have h0u : -⟪F.N 0, u₀⟫ = 0 := by
          rw [hu_eq, real_inner_smul_right, v012_f0_eq_zero F, mul_zero, neg_zero]
        have h0v1 : -⟪F.N 0, v₁⟫ = 0 := by
          dsimp [v₁]
          have h : ⟪F.N 0, Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫ = 0 := by
            simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
          rw [h, neg_zero]
        have h0v2 : 0 < -⟪F.N 0, v₂⟫ := by dsimp [v₂]; rw [inner_neg_right, neg_neg]; exact nn24 F 0
        exact Or.inr ⟨h0u, Or.inr ⟨h0v1, h0v2⟩⟩
      -- Unimodality on `0234` and `0432` from `h0_lt_2`, `h32_or`, `h43_or`, and `not_z3_le_z0_le_z4`:
      have huni_both :
          (∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
            LexPos3 ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                     x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), u₀⟫
                    ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                     x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), v₁⟫
                    ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                     x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), v₂⟫ ∨
            LexPos3 ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                     x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), u₀⟫
                    ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                     x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), v₁⟫
                    ⟪x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                     x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i), v₂⟫) ∧
          (∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
            LexPos3 ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                     x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), u₀⟫
                    ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                     x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), v₁⟫
                    ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) -
                     x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), v₂⟫ ∨
            LexPos3 ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                     x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), u₀⟫
                    ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                     x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), v₁⟫
                    ⟪x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
                     x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i), v₂⟫) := by
        by_cases hz30 : 0 < ⟪x 3 - x 0, V012 x⟫
        · have hz32_pos : 0 < ⟪x 3 - x 2, u₀⟫ := by
            rw [show x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) by abel, hu_eq, real_inner_smul_right,
              inner_sub_left, v012_x20_eq_zero x, sub_zero]
            exact mul_pos hc0 hz30
          rcases h43_or with h4_gt_3 | h3_gt_4
          · have hz43_ge : 0 ≤ ⟪x 4 - x 3, u₀⟫ := by
              rcases h4_gt_3 with h0p | ⟨h0z, _⟩
              · exact h0p.le
              · exact h0z.symm.le
            have hz40_pos : 0 < ⟪x 4 - x 0, u₀⟫ := by
              have h3u : 0 < ⟪x 3 - x 0, u₀⟫ := by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hz30
              have : ⟪x 4 - x 0, u₀⟫ = ⟪x 4 - x 3, u₀⟫ + ⟪x 3 - x 0, u₀⟫ := by
                rw [← inner_add_left]; congr 1; abel
              linarith
            refine ⟨⟨3, fun i hi => ?_⟩, ⟨1, fun i hi => ?_⟩⟩
            · fin_cases i
              · exact Or.inl (Or.inl hz40_pos)
              · exact Or.inr (Or.inl hz32_pos)
              · exact Or.inr h4_gt_3
              · exact False.elim (hi rfl)
            · fin_cases i
              · exact Or.inr (Or.inl hz40_pos)
              · exact False.elim (hi rfl)
              · exact Or.inl h4_gt_3
              · exact Or.inl (Or.inl hz32_pos)
          · refine ⟨⟨2, fun i hi => ?_⟩, ⟨2, fun i hi => ?_⟩⟩
            · fin_cases i
              · exact Or.inr h0_lt_2
              · exact Or.inr (Or.inl hz32_pos)
              · exact False.elim (hi rfl)
              · exact Or.inl h3_gt_4
            · fin_cases i
              · exact Or.inl h0_lt_2
              · exact Or.inr h3_gt_4
              · exact False.elim (hi rfl)
              · exact Or.inl (Or.inl hz32_pos)
        · have hz30_le : ⟪x 3 - x 0, V012 x⟫ ≤ 0 := not_lt.mp hz30
          have hz40_neg : ⟪x 4 - x 0, V012 x⟫ < 0 := by
            by_contra hle; exact not_z3_le_z0_le_z4 F ht hx3 hz30_le (not_lt.mp hle)
          have hz04_pos : 0 < ⟪x 0 - x 4, u₀⟫ := by
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz40_neg)
          rcases h32_or with h3_gt_2 | h2_gt_3
          · have hz30_eq : ⟪x 3 - x 0, V012 x⟫ = 0 := by
              have h3u : 0 ≤ ⟪x 3 - x 2, u₀⟫ := by
                rcases h3_gt_2 with h0p | ⟨h0z, _⟩
                · exact h0p.le
                · dsimp [u₀]; exact h0z.symm.le
              rw [show x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) by abel, hu_eq, real_inner_smul_right,
                inner_sub_left, v012_x20_eq_zero x, sub_zero] at h3u
              have h3ge : 0 ≤ ⟪x 3 - x 0, V012 x⟫ := by nlinarith
              linarith
            have hz34_pos : 0 < ⟪x 3 - x 4, u₀⟫ := by
              rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hu_eq, real_inner_smul_right,
                inner_sub_left, hz30_eq, zero_sub]
              exact mul_pos hc0 (neg_pos.mpr hz40_neg)
            refine ⟨⟨2, fun i hi => ?_⟩, ⟨2, fun i hi => ?_⟩⟩
            · fin_cases i
              · exact Or.inr h0_lt_2
              · exact Or.inr h3_gt_2
              · exact False.elim (hi rfl)
              · exact Or.inl (Or.inl hz34_pos)
            · fin_cases i
              · exact Or.inl h0_lt_2
              · exact Or.inr (Or.inl hz34_pos)
              · exact False.elim (hi rfl)
              · exact Or.inl h3_gt_2
          · rcases h43_or with h4_gt_3 | h3_gt_4
            · refine ⟨⟨1, fun i hi => ?_⟩, ⟨3, fun i hi => ?_⟩⟩
              · fin_cases i
                · exact Or.inr h0_lt_2
                · exact False.elim (hi rfl)
                · exact Or.inl h2_gt_3
                · exact Or.inr (Or.inl hz04_pos)
              · fin_cases i
                · exact Or.inl h0_lt_2
                · exact Or.inl (Or.inl hz04_pos)
                · exact Or.inr h2_gt_3
                · exact False.elim (hi rfl)
            · refine ⟨⟨1, fun i hi => ?_⟩, ⟨3, fun i hi => ?_⟩⟩
              · fin_cases i
                · exact Or.inr h0_lt_2
                · exact False.elim (hi rfl)
                · exact Or.inl h2_gt_3
                · exact Or.inr (Or.inl hz04_pos)
              · fin_cases i
                · exact Or.inl h0_lt_2
                · exact Or.inl (Or.inl hz04_pos)
                · exact Or.inr h2_gt_3
                · exact False.elim (hi rfl)
      rcases lt_or_gt_of_ne hE_ne with hdet_lt | hdet_gt
      · have hos : orientSign x = -1 := by unfold orientSign; simp [not_lt.mpr hdet_lt.le]
        rw [hos] at h0 h1 hO34
        have hrim_rev : ∀ i : ZMod 4, Minimality.det3
            (x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
             x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i))
            (F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i))
            (F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i)) < 0 := by
          intro i; fin_cases i
          · change Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
            rw [show x 4 - x 0 = -(x 0 - x 4) by abel]
            have hd : Minimality.det3 (-(x 0 - x 4)) (F.N 4) (F.N 3) =
                -Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) := by
              simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
            rw [hd]; linarith [hO34.2]
          · change Minimality.det3 (x 3 - x 4) (F.N 8) (F.N 3) < 0
            rw [show x 3 - x 4 = -(x 4 - x 3) by abel]
            have hd : Minimality.det3 (-(x 4 - x 3)) (F.N 8) (F.N 3) =
                -Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) := by
              simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
            rw [hd]; linarith [hO34.1]
          · change Minimality.det3 (x 2 - x 3) (F.N 7) (F.N 6) < 0
            rw [show x 2 - x 3 = -(x 3 - x 2) by abel]
            have hd : Minimality.det3 (-(x 3 - x 2)) (F.N 7) (F.N 6) =
                -Minimality.det3 (x 3 - x 2) (F.N 7) (F.N 6) := by
              simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
            rw [hd]; linarith [h1]
          · change Minimality.det3 (x 0 - x 2) (F.N 0) (F.N 2) < 0
            rw [show x 0 - x 2 = -(x 2 - x 0) by abel]
            have hd : Minimality.det3 (-(x 2 - x 0)) (F.N 0) (F.N 2) =
                -Minimality.det3 (x 2 - x 0) (F.N 0) (F.N 2) := by
              simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
            rw [hd]; linarith [h0]
        have hfaceA_rev : ∀ i : ZMod 4,
            LexPos3 (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), u₀⟫)
                    (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), v₁⟫)
                    (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), v₂⟫) := by
          intro i; fin_cases i
          · exact hf4_lex
          · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hNotS2.2))
          · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hn7_lt))
          · exact h0_lex
        have hfaceB_rev : ∀ i : ZMod 4,
            LexPos3 ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), u₀⟫
                    ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), v₁⟫
                    ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), v₂⟫ := by
          intro i; fin_cases i
          · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
          · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
          · exact hf6_lex
          · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
        exact isRupert_of_c012_tie_02_mm_oriented F (by decide : 3 ≤ 4) ![0, 4, 3, 2]
          (by decide : Function.Injective (![0, 4, 3, 2] : ZMod 4 → Fin 7))
          ![4, 8, 7, 0] ![3, 3, 6, 2] r0432_a_mem'' r0432_b_mem'' hrim_rev hfaceA_rev hfaceB_rev huni_both.2
      · have hos : orientSign x = 1 := by unfold orientSign; simp [hdet_gt]
        rw [hos, one_mul] at h0 h1 hO34
        have hrim : ∀ i : ZMod 4, Minimality.det3
            (x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
             x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i))
            (F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i))
            (F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i)) < 0 := by
          intro i; fin_cases i
          · exact h0
          · exact h1
          · exact hO34.1
          · change Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0; simpa using hO34.2
        have hfaceA : ∀ i : ZMod 4,
            LexPos3 (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), u₀⟫)
                    (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), v₁⟫)
                    (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), v₂⟫) := by
          intro i; fin_cases i
          · exact h0_lex
          · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hn7_lt))
          · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hNotS2.2))
          · exact hf4_lex
        have hfaceB : ∀ i : ZMod 4,
            LexPos3 ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), u₀⟫
                    ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), v₁⟫
                    ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), v₂⟫ := by
          intro i; fin_cases i
          · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
          · exact hf6_lex
          · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
          · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
        exact isRupert_of_c012_tie_02_mm_oriented F (by decide : 3 ≤ 4) ![0, 2, 3, 4]
          (by decide : Function.Injective (![0, 2, 3, 4] : ZMod 4 → Fin 7))
          ![0, 7, 8, 4] ![2, 6, 3, 3] r0234_a_mem'' r0234_b_mem'' hrim hfaceA hfaceB huni_both.1
    · have hn6_lt : ⟪F.N 6, V012 x⟫ < 0 := not_le.mp hn6
      exact g10du_not_S2_n6_neg F hOB hL1a hNotS2 hn6_lt (rim02534Orient_of_edgeOrient24 F)
        (hZ52 hn6_lt) (hZ4_n6 hn6_lt)

end Minimality.ChainTails20
