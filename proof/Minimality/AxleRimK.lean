module

public import Minimality.TailEVT
public import Minimality.CornerFrame

@[expose] public section

set_option autoImplicit false

/-!
# General `k`-gon Axle-Rim Theorem (`AxleRimK.lean`)

* `isRupert_of_edgeView_axleRim_k`: general `k ≥ 3` ("before `p 0`") axle-rim form of Theorem 8.10,
  inserting `w = p 0 - h • u` between `p (-1)` and `p 0` via `tiltDirK p η = (p (-1) - p 0) + η • (p 0 - p 1)`.
  Torque non-orthogonality `hW` is automatic because `{u, p (-1) - p 0, p 0 - p 1}` is a basis of `ℝ³`
  and `Wv (p (a + 1) - p a) (p 0 - p a) ≠ 0` by `Wv_ne_zero_of_parPairAt`.
* `isRupert_of_edgeView_axleRim_k_after`: the mirror ("after `p 0`") form, inserting `w` between
  `p 0` and `p 1` with middles over `[p 0, p 1]`, proved by point reflection `Frame.isRupert_neg`
  and index reversal `i ↦ -i`.
-/

namespace Minimality.AxleRimK

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality

/-- Insert `w` between `p (k - 1)` and `p 0` (at index `k` of `ZMod (k + 1)`). -/
noncomputable def rimInsert {k : ℕ} (p : ZMod k → ℝ³) (w : ℝ³) (i : ZMod (k + 1)) : ℝ³ :=
  if i.val < k then p (i.val : ZMod k) else w

/-- Tilt direction `d(η) = (p (-1) - p 0) + η • (p 0 - p 1)`. -/
noncomputable def tiltDirK {k : ℕ} (p : ZMod k → ℝ³) (η : ℝ) : ℝ³ :=
  (p (-1) - p 0) + η • (p 0 - p 1)

private lemma rimInsert_of_lt {k : ℕ} (p : ZMod k → ℝ³) (w : ℝ³) {i : ZMod (k + 1)}
    (hi : i.val < k) : rimInsert p w i = p (i.val : ZMod k) :=
  ite_eq_left hi

private lemma rimInsert_of_eq {k : ℕ} (p : ZMod k → ℝ³) (w : ℝ³) {i : ZMod (k + 1)}
    (hi : i.val = k) : rimInsert p w i = w :=
  ite_eq_right (by omega)

private lemma det3_basis_perp_eq_zero {a b u W : ℝ³} (hdet : det3 a b u ≠ 0)
    (ha : ⟪W, a⟫ = 0) (hb : ⟪W, b⟫ = 0) (hu : ⟪W, u⟫ = 0) : W = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![a.ofLp, b.ofLp, u.ofLp]
  have hMdet : M.det ≠ 0 := by
    have heq : M.det = det3 a b u := by
      simp only [M, det3_expand, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [heq]; exact hdet
  have hmul : M *ᵥ W.ofLp = 0 := by
    ext i
    fin_cases i
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using ha
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using hb
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using hu
  have hW0 : W.ofLp = 0 := by
    have hinv := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet)
    calc W.ofLp = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ W.ofLp := (Matrix.one_mulVec _).symm
      _ = (M⁻¹ * M) *ᵥ W.ofLp := by rw [hinv]
      _ = M⁻¹ *ᵥ (M *ᵥ W.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ 0 := by rw [hmul]
      _ = 0 := Matrix.mulVec_zero _
  ext i; exact congrFun hW0 i

private lemma zmod_neg_one_cast {k : ℕ} (hk : 3 ≤ k) : ((k - 1 : ℕ) : ZMod k) = -1 := by
  have hk1 : 1 ≤ k := by omega
  rw [Nat.cast_sub hk1, Nat.cast_one, ZMod.natCast_self, zero_sub]

private lemma zmod_neg_one_val {k : ℕ} (hk : 3 ≤ k) : ((-1 : ZMod k)).val = k - 1 := by
  rw [← zmod_neg_one_cast hk, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma zmod_val_add_one {n : ℕ} (hn : 1 < n) {i : ZMod n} (hi : i.val + 1 < n) :
    (i + 1).val = i.val + 1 := by
  haveI : Fact (1 < n) := ⟨hn⟩
  rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hi]

private lemma zmod_ne_of_val_ne {n : ℕ} [NeZero n] {i j : ZMod n} (h : i.val ≠ j.val) : i ≠ j :=
  fun heq => h (congrArg ZMod.val heq)

/-- **General `k`-gon axle-rim form of Theorem 8.10 (`s128`)**.
Edge view `u` with `w = p 0 - h • u ∈ V` (`h > 0`), strictly convex `k`-gon rim `p : ZMod k → ℝ³`
(`3 ≤ k`), middles `M` over `[p (-1), p 0]` with `0 < s < 1` and `0 < δ`, parallel pair `(a, 0)`
(`a ≠ 0`, `a + 1 ≠ 0`) depth-separated with `p 1, ..., p a` above `p 0` and `p (a + 1), ..., p (-1)`
below `p 0`, and every other point strictly inside. Tilt `u + ε • d(η)` exposes `w` between
`p (-1)` and `p 0`, and `hW` holds automatically for at least one of `η_max / 3` or `2 * η_max / 3`. -/
theorem isRupert_of_edgeView_axleRim_k (V M : Finset ℝ³) (u : ℝ³) (hu : u ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (p : ZMod k → ℝ³) (h : ℝ) (hh : 0 < h)
    (hwV : p 0 - h • u ∈ V) (hpV : ∀ i, p i ∈ V)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) u)
    (hrest : ∀ v ∈ V, v ∉ M → v ≠ p 0 - h • u → (∀ j, v ≠ p j) → ∀ i,
      0 < det3 (p (i + 1) - p i) (v - p i) u)
    (hM : ∀ m ∈ M, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ 0 < δ ∧
      m = p (-1) + s • (p 0 - p (-1)) + δ • u)
    (a : ZMod k) (ha0 : a ≠ 0) (ha1 : a + 1 ≠ 0) (hpp : ParPairAt p u a 0)
    (hz1 : ∀ s : ℕ, 0 < s → s ≤ a.val → ⟪p 0, u⟫ < ⟪p (s : ZMod k), u⟫)
    (hz2 : ∀ s : ℕ, a.val < s → s < k → ⟪p (s : ZMod k), u⟫ < ⟪p 0, u⟫) :
    IsRupert V := by
  haveI : Fact (1 < k) := ⟨by omega⟩
  haveI : Fact (1 < k + 1) := ⟨by omega⟩
  let w : ℝ³ := p 0 - h • u
  let p' : ZMod (k + 1) → ℝ³ := rimInsert p w
  have hp'_lt_i : ∀ {i : ZMod (k + 1)}, i.val < k → p' i = p (i.val : ZMod k) :=
    fun hi => rimInsert_of_lt p w hi
  have hp'_eq_i : ∀ {i : ZMod (k + 1)}, i.val = k → p' i = w :=
    fun hi => rimInsert_of_eq p w hi
  have hp'V : ∀ i : ZMod (k + 1), p' i ∈ V := by
    intro i
    dsimp [p', rimInsert]
    split_ifs
    · exact hpV _
    · exact hwV
  have hneg1_ne0 : (-1 : ZMod k) ≠ 0 :=
    zmod_ne_of_val_ne (by rw [zmod_neg_one_val hk, ZMod.val_zero]; omega)
  have hneg1_ne1 : (-1 : ZMod k) ≠ 1 :=
    zmod_ne_of_val_ne (by rw [zmod_neg_one_val hk, ZMod.val_one]; omega)
  have h1_ne0 : (1 : ZMod k) ≠ 0 :=
    zmod_ne_of_val_ne (by rw [ZMod.val_one, ZMod.val_zero]; omega)
  have hD01q : 0 < det3 (p 1 - p 0) (p (-1) - p 0) u := by
    simpa using hcyc 0 (-1) hneg1_ne0 (by simpa using hneg1_ne1)
  have ha_val_pos : 0 < a.val := by
    by_contra h0
    have hv : a.val = 0 := by omega
    apply ha0
    rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_zero]
  have ha_val_lt : a.val + 1 < k := by
    have hlt := ZMod.val_lt a
    by_contra hge
    have heq : a.val = k - 1 := by omega
    apply ha1
    rw [← ZMod.natCast_zmod_val a, heq, zmod_neg_one_cast hk, neg_add_cancel]
  have ha0_cyc : 0 < det3 (p (a + 1) - p a) (p 0 - p a) u :=
    hcyc a 0 ha0.symm (by simpa [eq_comm] using ha1)
  have hpar_q : det3 (p (a + 1) - p a) (p (-1) - p 0) u < 0 := by
    have hq := hpp (-1) hneg1_ne0
    exact (mul_neg_iff.mp hq).elim (fun h => absurd h.2 ha0_cyc.not_gt) (fun h => h.1)
  have hpar_1 : det3 (p (a + 1) - p a) (p 1 - p 0) u < 0 := by
    have h1 := hpp 1 h1_ne0
    exact (mul_neg_iff.mp h1).elim (fun h => absurd h.2 ha0_cyc.not_gt) (fun h => h.1)
  let A_par : ℝ := -det3 (p (a + 1) - p a) (p (-1) - p 0) u
  let B_par : ℝ := det3 (p (a + 1) - p a) (p 0 - p 1) u
  have hA_par : 0 < A_par := neg_pos.mpr hpar_q
  have hB_par : 0 < B_par := by
    have heq : det3 (p (a + 1) - p a) (p 0 - p 1) u =
        -det3 (p (a + 1) - p a) (p 1 - p 0) u := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    dsimp [B_par]; rw [heq]; exact neg_pos.mpr hpar_1
  let η_max : ℝ := A_par / B_par
  have hη_max : 0 < η_max := div_pos hA_par hB_par
  let η₁ : ℝ := η_max / 3
  let η₂ : ℝ := 2 * η_max / 3
  let W : ℝ³ := Wv (p (a + 1) - p a) (p 0 - p a)
  let η : ℝ := if ⟪W, tiltDirK p η₁⟫ = 0 then η₂ else η₁
  have hη_pos : 0 < η := by dsimp [η]; split_ifs <;> dsimp [η₁, η₂] <;> linarith
  have hη_lt : η < η_max := by dsimp [η]; split_ifs <;> dsimp [η₁, η₂] <;> linarith
  have hAB_pos : 0 < A_par - η * B_par := by
    have hmul : η * B_par < η_max * B_par := mul_lt_mul_of_pos_right hη_lt hB_par
    have hmaxB : η_max * B_par = A_par := div_mul_cancel₀ A_par hB_par.ne'
    linarith
  let d : ℝ³ := tiltDirK p η
  have hW_ne0 : W ≠ 0 := Minimality.EdgeTilt.Wv_ne_zero_of_parPairAt (by omega : 2 ≤ k) hpp
  have hW_basis : ⟪W, u⟫ ≠ 0 ∨ ⟪W, d⟫ ≠ 0 := by
    by_cases huW : ⟪W, u⟫ = 0
    · right
      dsimp [d, η]
      split_ifs with h0
      · intro h2
        have hlin : (η₂ - η₁) * ⟪W, p 0 - p 1⟫ = 0 := by
          calc (η₂ - η₁) * ⟪W, p 0 - p 1⟫
              = (⟪W, p (-1) - p 0⟫ + η₂ * ⟪W, p 0 - p 1⟫) -
                (⟪W, p (-1) - p 0⟫ + η₁ * ⟪W, p 0 - p 1⟫) := by ring
            _ = ⟪W, tiltDirK p η₂⟫ - ⟪W, tiltDirK p η₁⟫ := by
                simp [tiltDirK, inner_add_right, real_inner_smul_right]
            _ = 0 := by rw [h0, h2, sub_zero]
        have hdiff : η₂ - η₁ ≠ 0 := by dsimp [η₁, η₂]; linarith
        have hWp01 : ⟪W, p 0 - p 1⟫ = 0 := (mul_eq_zero.mp hlin).resolve_left hdiff
        have hWq0 : ⟪W, p (-1) - p 0⟫ = 0 := by
          have := h0
          simp only [tiltDirK, inner_add_right, real_inner_smul_right, hWp01, mul_zero,
            add_zero] at this
          exact this
        have hdet_ne : det3 (p (-1) - p 0) (p 0 - p 1) u ≠ 0 := by
          have heq : det3 (p (-1) - p 0) (p 0 - p 1) u = det3 (p 1 - p 0) (p (-1) - p 0) u := by
            simp only [det3_expand, PiLp.sub_apply]; ring
          rw [heq]; exact hD01q.ne'
        exact hW_ne0 (det3_basis_perp_eq_zero hdet_ne hWq0 hWp01 huW)
      · exact h0
    · exact Or.inl huW
  -- 1. Cyclic rim tests for p'
  have hcyc' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j : ZMod (k + 1), j ≠ i → j ≠ i + 1 →
      0 < det3 (p' (i + 1) - p' i) (p' j - p' i) (u + ε • d) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hji : j = i
    · simp [hji]
    · by_cases hji1 : j = i + 1
      · simp [hji1]
      · simp only [det3_add_smul]
        refine Eventually.mono (eventually_pos_affine ?_) (fun ε hε _ _ => hε)
        have hi_lt : i.val < k + 1 := ZMod.val_lt i
        have hj_lt : j.val < k + 1 := ZMod.val_lt j
        have hji_val : j.val ≠ i.val := fun h => hji (ZMod.val_injective (k + 1) h)
        have hji1_val : j.val ≠ (i + 1).val := fun h => hji1 (ZMod.val_injective (k + 1) h)
        by_cases hik : i.val < k - 1
        · have hi1_val : (i + 1).val = i.val + 1 := zmod_val_add_one (by omega) (by omega)
          have hpi : p' i = p (i.val : ZMod k) := hp'_lt_i (by omega)
          have hpi1 : p' (i + 1) = p ((i.val : ZMod k) + 1) := by
            rw [hp'_lt_i (by omega), hi1_val, Nat.cast_add, Nat.cast_one]
          by_cases hjk : j.val < k
          · left
            have hpj : p' j = p (j.val : ZMod k) := hp'_lt_i hjk
            rw [hpi, hpi1, hpj]
            have hne1 : (j.val : ZMod k) ≠ (i.val : ZMod k) := zmod_ne_of_val_ne (by
              rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hjk,
                Nat.mod_eq_of_lt (by omega)]; exact hji_val)
            have hne2 : (j.val : ZMod k) ≠ (i.val : ZMod k) + 1 := by
              intro h
              have hv := congrArg ZMod.val h
              rw [show (i.val : ZMod k) + 1 = ((i.val + 1 : ℕ) : ZMod k) by push_cast; rfl,
                ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hjk,
                Nat.mod_eq_of_lt (by omega), ← hi1_val] at hv
              exact hji1_val hv
            exact hcyc (i.val : ZMod k) (j.val : ZMod k) hne1 hne2
          · have hjk_eq : j.val = k := by omega
            have hpj : p' j = w := hp'_eq_i hjk_eq
            by_cases hi0 : i.val = 0
            · right
              rw [hpi, hpi1, hpj, hi0, Nat.cast_zero, zero_add]
              refine ⟨?_, ?_⟩
              · dsimp [w]; simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
              · have hB : det3 (p 1 - p 0) (w - p 0) d = h * det3 (p 1 - p 0) (p (-1) - p 0) u := by
                  dsimp [w, d, tiltDirK]
                  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
                rw [hB]; exact mul_pos hh hD01q
            · left
              rw [hpi, hpi1, hpj]
              have hA : det3 (p ((i.val : ZMod k) + 1) - p (i.val : ZMod k)) (w - p (i.val : ZMod k)) u =
                  det3 (p ((i.val : ZMod k) + 1) - p (i.val : ZMod k)) (p 0 - p (i.val : ZMod k)) u := by
                dsimp [w]; simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
              rw [hA]
              have hne1 : (0 : ZMod k) ≠ (i.val : ZMod k) := zmod_ne_of_val_ne (by
                rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)
              have hne2 : (0 : ZMod k) ≠ (i.val : ZMod k) + 1 := by
                intro h
                have hv := congrArg ZMod.val h
                rw [show (i.val : ZMod k) + 1 = ((i.val + 1 : ℕ) : ZMod k) by push_cast; rfl,
                  ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
                omega
              exact hcyc (i.val : ZMod k) 0 hne1 hne2
        · by_cases hik1 : i.val = k - 1
          · have hi1_val : (i + 1).val = k := by
              rw [zmod_val_add_one (by omega) (by omega), hik1]; omega
            have hpi : p' i = p (-1) := by
              rw [hp'_lt_i (by omega), hik1, zmod_neg_one_cast hk]
            have hpi1 : p' (i + 1) = w := hp'_eq_i hi1_val
            have hj_ne_k : j.val ≠ k := by intro h; apply hji1_val; omega
            have hjk : j.val < k := by omega
            have hpj : p' j = p (j.val : ZMod k) := hp'_lt_i hjk
            by_cases hj0 : j.val = 0
            · right
              rw [hpi, hpi1, hpj, hj0, Nat.cast_zero]
              refine ⟨?_, ?_⟩
              · dsimp [w]; simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
              · have hB : det3 (w - p (-1)) (p 0 - p (-1)) d =
                    h * η * det3 (p 1 - p 0) (p (-1) - p 0) u := by
                  dsimp [w, d, tiltDirK]
                  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
                rw [hB]; exact mul_pos (mul_pos hh hη_pos) hD01q
            · left
              rw [hpi, hpi1, hpj]
              have hA : det3 (w - p (-1)) (p (j.val : ZMod k) - p (-1)) u =
                  det3 (p ((-1 : ZMod k) + 1) - p (-1)) (p (j.val : ZMod k) - p (-1)) u := by
                dsimp [w]; rw [neg_add_cancel]
                simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
              rw [hA]
              have hne1 : (j.val : ZMod k) ≠ -1 := zmod_ne_of_val_ne (by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjk, zmod_neg_one_val hk]; omega)
              have hne2 : (j.val : ZMod k) ≠ (-1 : ZMod k) + 1 := by
                rw [neg_add_cancel]
                exact zmod_ne_of_val_ne (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjk, ZMod.val_zero]; omega)
              exact hcyc (-1) (j.val : ZMod k) hne1 hne2
          · have hik_eq : i.val = k := by omega
            have hi1_val : (i + 1).val = 0 := by
              rw [ZMod.val_add, hik_eq, ZMod.val_one, Nat.mod_self]
            have hpi : p' i = w := hp'_eq_i hik_eq
            have hpi1 : p' (i + 1) = p 0 := by
              rw [hp'_lt_i (by omega), hi1_val, Nat.cast_zero]
            have hj_ne0 : j.val ≠ 0 := by rw [← hi1_val]; exact hji1_val
            have hj_nek : j.val ≠ k := by intro h; apply hji_val; omega
            have hjk : j.val < k := by omega
            have hpj : p' j = p (j.val : ZMod k) := hp'_lt_i hjk
            right
            rw [hpi, hpi1, hpj]
            refine ⟨?_, ?_⟩
            · dsimp [w]; simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
            · by_cases hj1 : j.val = 1
              · rw [hj1, Nat.cast_one]
                have hB : det3 (p 0 - w) (p 1 - w) d = h * det3 (p 1 - p 0) (p (-1) - p 0) u := by
                  dsimp [w, d, tiltDirK]
                  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
                rw [hB]; exact mul_pos hh hD01q
              · by_cases hj_last : j.val = k - 1
                · rw [hj_last, zmod_neg_one_cast hk]
                  have hB : det3 (p 0 - w) (p (-1) - w) d =
                      h * η * det3 (p 1 - p 0) (p (-1) - p 0) u := by
                    dsimp [w, d, tiltDirK]
                    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                    ring
                  rw [hB]; exact mul_pos (mul_pos hh hη_pos) hD01q
                · have hB : det3 (p 0 - w) (p (j.val : ZMod k) - w) d =
                      h * (det3 (p ((-1 : ZMod k) + 1) - p (-1)) (p (j.val : ZMod k) - p (-1)) u +
                        η * det3 (p (0 + 1) - p 0) (p (j.val : ZMod k) - p 0) u) := by
                    dsimp [w, d, tiltDirK]
                    rw [neg_add_cancel, zero_add]
                    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                    ring
                  have hne_q1 : (j.val : ZMod k) ≠ -1 := zmod_ne_of_val_ne (by
                    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjk, zmod_neg_one_val hk]; omega)
                  have hne_q2 : (j.val : ZMod k) ≠ (-1 : ZMod k) + 1 := by
                    rw [neg_add_cancel]
                    exact zmod_ne_of_val_ne (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjk, ZMod.val_zero]; omega)
                  have hne_01 : (j.val : ZMod k) ≠ 0 := zmod_ne_of_val_ne (by
                    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjk, ZMod.val_zero]; omega)
                  have hne_02 : (j.val : ZMod k) ≠ (0 : ZMod k) + 1 := by
                    rw [zero_add]
                    exact zmod_ne_of_val_ne (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjk, ZMod.val_one]; omega)
                  rw [hB]
                  exact mul_pos hh (add_pos (hcyc (-1) (j.val : ZMod k) hne_q1 hne_q2)
                    (mul_pos hη_pos (hcyc 0 (j.val : ZMod k) hne_01 hne_02)))
  -- 2. ParPairAt for p' at (a', 0)
  let a' : ZMod (k + 1) := (a.val : ZMod (k + 1))
  have ha'_val : a'.val = a.val := by
    dsimp [a']; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have ha'1_val : (a' + 1).val = a.val + 1 := by
    rw [zmod_val_add_one (by omega) (by omega), ha'_val]
  have hpa' : p' a' = p a := by
    rw [hp'_lt_i (by omega), ha'_val, ZMod.natCast_zmod_val]
  have hpa'1 : p' (a' + 1) = p (a + 1) := by
    rw [hp'_lt_i (by omega), ha'1_val, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hp0' : p' 0 = p 0 := by
    rw [hp'_lt_i (by rw [ZMod.val_zero]; omega), ZMod.val_zero, Nat.cast_zero]
  have hpp' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt p' (u + ε • d) a' 0 := by
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 (p' (a' + 1) - p' a') (p' 0 - p' a') (u + ε • d) := by
      simp only [det3_add_smul]
      apply eventually_pos_affine
      left; rw [hpa', hpa'1, hp0']; exact ha0_cyc
    have hneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j : ZMod (k + 1), j ≠ 0 →
        det3 (p' (a' + 1) - p' a') (p' j - p' 0) (u + ε • d) < 0 := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj0 : j = 0
      · simp [hj0]
      · have hj_lt : j.val < k + 1 := ZMod.val_lt j
        have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < (-det3 (p' (a' + 1) - p' a') (p' j - p' 0) u) +
              ε * (-det3 (p' (a' + 1) - p' a') (p' j - p' 0) d) := by
          apply eventually_pos_affine
          rw [hpa', hpa'1, hp0']
          by_cases hjk : j.val < k
          · left
            rw [hp'_lt_i hjk]
            have hne0 : (j.val : ZMod k) ≠ 0 := zmod_ne_of_val_ne (by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjk, ZMod.val_zero]
              intro h; apply hj0; apply ZMod.val_injective (k + 1); rw [ZMod.val_zero]; exact h)
            have hlt0 := hpp (j.val : ZMod k) hne0
            have hneg0 : det3 (p (a + 1) - p a) (p (j.val : ZMod k) - p 0) u < 0 :=
              (mul_neg_iff.mp hlt0).elim (fun h => absurd h.2 ha0_cyc.not_gt) (fun h => h.1)
            exact neg_pos.mpr hneg0
          · have hjk_eq : j.val = k := by omega
            rw [hp'_eq_i hjk_eq]
            right
            refine ⟨?_, ?_⟩
            · dsimp [w]; simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
            · have hB : -det3 (p (a + 1) - p a) (w - p 0) d = h * (A_par - η * B_par) := by
                dsimp [w, d, tiltDirK, A_par, B_par]
                simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                ring
              rw [hB]; exact mul_pos hh hAB_pos
        refine Eventually.mono hlt (fun ε hε _ => ?_)
        rw [det3_add_smul]; linarith only [hε]
    filter_upwards [hpos, hneg] with ε hεp hεn j hj
    exact mul_neg_of_neg_of_pos (hεn j hj) hεp
  -- 3. DepthSepZ for p' at (a', 0)
  have hlt_ev : ∀ (x y : ℝ³), ⟪y, u⟫ < ⟪x, u⟫ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪y, u + ε • d⟫ < ⟪x, u + ε • d⟫ := by
    intro x y hxy
    have haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (⟪x, u⟫ - ⟪y, u⟫) + ε * (⟪x, d⟫ - ⟪y, d⟫) :=
      eventually_pos_affine (Or.inl (sub_pos.mpr hxy))
    filter_upwards [haff] with ε hε
    simp only [inner_add_right, real_inner_smul_right] at hε ⊢
    linarith only [hε]
  have hz' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DepthSepZ (fun i => ⟪p' i, u + ε • d⟫) a' 0 := by
    have hp'_lt : ∀ s : ℕ, s < k → p' (s : ZMod (k + 1)) = p (s : ZMod k) := by
      intro s hs
      have hval : ((s : ZMod (k + 1))).val = s := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hp'_lt_i (by rw [hval]; exact hs), hval]
    have hp'_k : p' (k : ZMod (k + 1)) = w := by
      have hval : ((k : ZMod (k + 1))).val = k := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_self k)]
      exact hp'_eq_i hval
    have h_up : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ s : ℕ, 0 < s → s ≤ a.val → ⟪p' 0, u + ε • d⟫ < ⟪p' (s : ZMod (k + 1)), u + ε • d⟫ := by
      have hfin : ∀ s : Fin k, 0 < s.val → s.val ≤ a.val →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪p' 0, u + ε • d⟫ < ⟪p' (s.val : ZMod (k + 1)), u + ε • d⟫ := by
        intro s hs1 hs2
        rw [hp0', hp'_lt s.val s.isLt]
        exact hlt_ev _ _ (hz1 s.val hs1 hs2)
      have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s : Fin k,
          0 < s.val → s.val ≤ a.val → ⟪p' 0, u + ε • d⟫ < ⟪p' (s.val : ZMod (k + 1)), u + ε • d⟫ := by
        rw [Filter.eventually_all]
        intro s
        by_cases h1 : 0 < s.val ∧ s.val ≤ a.val
        · exact Eventually.mono (hfin s h1.1 h1.2) (fun ε hε _ _ => hε)
        · exact Eventually.of_forall (fun _ hs1 hs2 => absurd ⟨hs1, hs2⟩ h1)
      filter_upwards [hall] with ε hε s hs1 hs2
      exact hε ⟨s, by omega⟩ hs1 hs2
    have h_dn : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ s : ℕ, a.val < s → s < k → ⟪p' (s : ZMod (k + 1)), u + ε • d⟫ < ⟪p' 0, u + ε • d⟫ := by
      have hfin : ∀ s : Fin k, a.val < s.val →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪p' (s.val : ZMod (k + 1)), u + ε • d⟫ < ⟪p' 0, u + ε • d⟫ := by
        intro s hs1
        rw [hp0', hp'_lt s.val s.isLt]
        exact hlt_ev _ _ (hz2 s.val hs1 s.isLt)
      have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s : Fin k,
          a.val < s.val → ⟪p' (s.val : ZMod (k + 1)), u + ε • d⟫ < ⟪p' 0, u + ε • d⟫ := by
        rw [Filter.eventually_all]
        intro s
        by_cases h1 : a.val < s.val
        · exact Eventually.mono (hfin s h1) (fun ε hε _ => hε)
        · exact Eventually.of_forall (fun _ hs1 => absurd hs1 h1)
      filter_upwards [hall] with ε hε s hs1 hsk
      exact hε ⟨s, hsk⟩ hs1
    have h_w : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪p' (k : ZMod (k + 1)), u + ε • d⟫ < ⟪p' 0, u + ε • d⟫ := by
      rw [hp0', hp'_k]
      have huu : 0 < ⟪u, u⟫ :=
        lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hu))
      apply hlt_ev (p 0) w
      dsimp [w]; simp only [inner_sub_left, real_inner_smul_left]
      linarith [mul_pos hh huu]
    filter_upwards [h_up, h_dn, h_w] with ε hu_ε hd_ε hw_ε
    left
    have ha'_sub : (a' - 0 : ZMod (k + 1)).val = a.val := by rw [sub_zero, ha'_val]
    rw [ha'_sub]
    refine ⟨?_, ?_⟩
    · intro s hs1 hs2
      simpa [zero_add] using hu_ε s hs1 hs2
    · intro s hs1 hs2
      by_cases hsk : s < k
      · simpa [zero_add] using hd_ε s hs1 hsk
      · have hsk_eq : s = k := by omega
        subst hsk_eq
        simpa [zero_add] using hw_ε
  -- 4. Interior points hrest'
  have hrest' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ V, (∀ j : ZMod (k + 1), v ≠ p' j) →
      ∀ i : ZMod (k + 1), 0 < det3 (p' (i + 1) - p' i) (v - p' i) (u + ε • d) := by
    refine Filter.eventually_all_finset V |>.2 fun v hvV => ?_
    by_cases hvp : ∀ j : ZMod (k + 1), v ≠ p' j
    · simp only [det3_add_smul]
      refine Eventually.mono ?_ (fun ε hε _ => hε)
      rw [Filter.eventually_all]
      intro i
      apply eventually_pos_affine
      have hvw : v ≠ w := by
        have hk_val : ((k : ZMod (k + 1))).val = k := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_self k)]
        rw [← hp'_eq_i hk_val]; exact hvp (k : ZMod (k + 1))
      have hvk : ∀ j : ZMod k, v ≠ p j := by
        intro j
        have hj_val : ((j.val : ZMod (k + 1))).val = j.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt j; omega)]
        have hj_eq : p' (j.val : ZMod (k + 1)) = p j := by
          rw [hp'_lt_i (by rw [hj_val]; exact ZMod.val_lt j), hj_val, ZMod.natCast_zmod_val]
        rw [← hj_eq]; exact hvp (j.val : ZMod (k + 1))
      have hi_lt : i.val < k + 1 := ZMod.val_lt i
      by_cases hvM : v ∈ M
      · obtain ⟨s, δ, hs0, hs1, hδ0, rfl⟩ := hM v hvM
        by_cases hik : i.val < k - 1
        · have hi1_val : (i + 1).val = i.val + 1 := zmod_val_add_one (by omega) (by omega)
          have hpi : p' i = p (i.val : ZMod k) := hp'_lt_i (by omega)
          have hpi1 : p' (i + 1) = p ((i.val : ZMod k) + 1) := by
            rw [hp'_lt_i (by omega), hi1_val, Nat.cast_add, Nat.cast_one]
          left
          rw [hpi, hpi1]
          have hlin : det3 (p ((i.val : ZMod k) + 1) - p (i.val : ZMod k))
                ((p (-1) + s • (p 0 - p (-1)) + δ • u) - p (i.val : ZMod k)) u =
              (1 - s) * det3 (p ((i.val : ZMod k) + 1) - p (i.val : ZMod k)) (p (-1) - p (i.val : ZMod k)) u +
              s * det3 (p ((i.val : ZMod k) + 1) - p (i.val : ZMod k)) (p 0 - p (i.val : ZMod k)) u := by
            simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hlin]
          by_cases hi0 : i.val = 0
          · have heq0 : (i.val : ZMod k) = 0 := by rw [hi0, Nat.cast_zero]
            rw [heq0, zero_add]
            have hzero : det3 (p 1 - p 0) (p 0 - p 0) u = 0 := by
              simp only [det3_expand, PiLp.sub_apply]; ring
            rw [hzero, mul_zero, add_zero]
            exact mul_pos (sub_pos.mpr hs1) hD01q
          · have hne0_1 : (0 : ZMod k) ≠ (i.val : ZMod k) := zmod_ne_of_val_ne (by
              rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)
            have hne0_2 : (0 : ZMod k) ≠ (i.val : ZMod k) + 1 := by
              intro h
              have hv := congrArg ZMod.val h
              rw [show (i.val : ZMod k) + 1 = ((i.val + 1 : ℕ) : ZMod k) by push_cast; rfl,
                ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
              omega
            have hpos2 : 0 < s * det3 (p ((i.val : ZMod k) + 1) - p (i.val : ZMod k)) (p 0 - p (i.val : ZMod k)) u :=
              mul_pos hs0 (hcyc (i.val : ZMod k) 0 hne0_1 hne0_2)
            have hnonneg1 : 0 ≤ (1 - s) * det3 (p ((i.val : ZMod k) + 1) - p (i.val : ZMod k))
                (p (-1) - p (i.val : ZMod k)) u := by
              by_cases hi_last : i.val = k - 2
              · have heq_last : (i.val : ZMod k) + 1 = -1 := by
                  rw [← zmod_neg_one_cast hk, hi_last, ← Nat.cast_one, ← Nat.cast_add]
                  congr 1; omega
                rw [heq_last]
                have hzero : det3 (p (-1) - p (i.val : ZMod k)) (p (-1) - p (i.val : ZMod k)) u = 0 := by
                  simp only [det3_expand, PiLp.sub_apply]; ring
                rw [hzero, mul_zero]
              · have hne_q1 : (-1 : ZMod k) ≠ (i.val : ZMod k) := zmod_ne_of_val_ne (by
                  rw [zmod_neg_one_val hk, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)
                have hne_q2 : (-1 : ZMod k) ≠ (i.val : ZMod k) + 1 := by
                  intro h
                  have hv := congrArg ZMod.val h
                  rw [zmod_neg_one_val hk,
                    show (i.val : ZMod k) + 1 = ((i.val + 1 : ℕ) : ZMod k) by push_cast; rfl,
                    ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
                  omega
                exact mul_nonneg (sub_pos.mpr hs1).le (hcyc (i.val : ZMod k) (-1) hne_q1 hne_q2).le
            linarith
        · by_cases hik1 : i.val = k - 1
          · have hi1_val : (i + 1).val = k := by
              rw [zmod_val_add_one (by omega) (by omega), hik1]; omega
            have hpi : p' i = p (-1) := by
              rw [hp'_lt_i (by omega), hik1, zmod_neg_one_cast hk]
            have hpi1 : p' (i + 1) = w := hp'_eq_i hi1_val
            right; rw [hpi, hpi1]
            refine ⟨?_, ?_⟩
            · dsimp [w]
              simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            · have hB : det3 (w - p (-1)) ((p (-1) + s • (p 0 - p (-1)) + δ • u) - p (-1)) d =
                  (δ + h * s) * η * det3 (p 1 - p 0) (p (-1) - p 0) u := by
                dsimp [w, d, tiltDirK]
                simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                ring
              rw [hB]; exact mul_pos (mul_pos (add_pos hδ0 (mul_pos hh hs0)) hη_pos) hD01q
          · have hik_eq : i.val = k := by omega
            have hi1_val : (i + 1).val = 0 := by
              rw [ZMod.val_add, hik_eq, ZMod.val_one, Nat.mod_self]
            have hpi : p' i = w := hp'_eq_i hik_eq
            have hpi1 : p' (i + 1) = p 0 := by
              rw [hp'_lt_i (by omega), hi1_val, Nat.cast_zero]
            right; rw [hpi, hpi1]
            refine ⟨?_, ?_⟩
            · dsimp [w]
              simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            · have hB : det3 (p 0 - w) ((p (-1) + s • (p 0 - p (-1)) + δ • u) - w) d =
                  h * (1 - s) * η * det3 (p 1 - p 0) (p (-1) - p 0) u := by
                dsimp [w, d, tiltDirK]
                simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                ring
              rw [hB]; exact mul_pos (mul_pos (mul_pos hh (sub_pos.mpr hs1)) hη_pos) hD01q
      · -- v ∉ M
        have hv_pos := hrest v hvV hvM hvw hvk
        by_cases hik : i.val < k - 1
        · have hi1_val : (i + 1).val = i.val + 1 := zmod_val_add_one (by omega) (by omega)
          have hpi : p' i = p (i.val : ZMod k) := hp'_lt_i (by omega)
          have hpi1 : p' (i + 1) = p ((i.val : ZMod k) + 1) := by
            rw [hp'_lt_i (by omega), hi1_val, Nat.cast_add, Nat.cast_one]
          left; rw [hpi, hpi1]; exact hv_pos (i.val : ZMod k)
        · by_cases hik1 : i.val = k - 1
          · have hi1_val : (i + 1).val = k := by
              rw [zmod_val_add_one (by omega) (by omega), hik1]; omega
            have hpi : p' i = p (-1) := by
              rw [hp'_lt_i (by omega), hik1, zmod_neg_one_cast hk]
            have hpi1 : p' (i + 1) = w := hp'_eq_i hi1_val
            left; rw [hpi, hpi1]
            have hA : det3 (w - p (-1)) (v - p (-1)) u =
                det3 (p ((-1 : ZMod k) + 1) - p (-1)) (v - p (-1)) u := by
              dsimp [w]; rw [neg_add_cancel]
              simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [hA]; exact hv_pos (-1)
          · have hik_eq : i.val = k := by omega
            have hi1_val : (i + 1).val = 0 := by
              rw [ZMod.val_add, hik_eq, ZMod.val_one, Nat.mod_self]
            have hpi : p' i = w := hp'_eq_i hik_eq
            have hpi1 : p' (i + 1) = p 0 := by
              rw [hp'_lt_i (by omega), hi1_val, Nat.cast_zero]
            right; rw [hpi, hpi1]
            refine ⟨?_, ?_⟩
            · dsimp [w]; simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
            · have hB : det3 (p 0 - w) (v - w) d =
                  h * (det3 (p ((-1 : ZMod k) + 1) - p (-1)) (v - p (-1)) u +
                    η * det3 (p (0 + 1) - p 0) (v - p 0) u) := by
                dsimp [w, d, tiltDirK]
                rw [neg_add_cancel, zero_add]
                simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                ring
              rw [hB]
              exact mul_pos hh (add_pos (hv_pos (-1)) (mul_pos hη_pos (hv_pos 0)))
    · exact Eventually.of_forall fun _ h => absurd h hvp
  have hW_p' : ⟪Wv (p' (a' + 1) - p' a') (p' 0 - p' a'), u⟫ ≠ 0 ∨
      ⟪Wv (p' (a' + 1) - p' a') (p' 0 - p' a'), d⟫ ≠ 0 := by
    rw [hpa', hpa'1, hp0']
    exact hW_basis
  exact isRupert_rimTilt_torque V (by omega : 3 ≤ k + 1) p' hp'V hu hpp' hz' hcyc' hrest' hW_p'

/-- **Mirror ("after `p 0`") `k`-gon axle-rim form of Theorem 8.10 (`s128`)**:
inserts `w = p 0 - h • u` between `p 0` and `p 1` with middles `M` over `[p 0, p 1]`
(`m = p 0 + s • (p 1 - p 0) + δ • u`, `0 < s < 1`, `0 < δ`), and depth separation with
`p 1, ..., p a` below `p 0` and `p (a + 1), ..., p (-1)` above `p 0`. Proved by applying
`isRupert_of_edgeView_axleRim_k` to the point-reflected set `V.image Neg.neg`, `u' = -u`,
and reversed rim `p_rev i = -p (-i)`. -/
theorem isRupert_of_edgeView_axleRim_k_after (V M : Finset ℝ³) (u : ℝ³) (hu : u ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (p : ZMod k → ℝ³) (h : ℝ) (hh : 0 < h)
    (hwV : p 0 - h • u ∈ V) (hpV : ∀ i, p i ∈ V)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) u)
    (hrest : ∀ v ∈ V, v ∉ M → v ≠ p 0 - h • u → (∀ j, v ≠ p j) → ∀ i,
      0 < det3 (p (i + 1) - p i) (v - p i) u)
    (hM : ∀ m ∈ M, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ 0 < δ ∧
      m = p 0 + s • (p 1 - p 0) + δ • u)
    (a : ZMod k) (ha0 : a ≠ 0) (ha1 : a + 1 ≠ 0) (hpp : ParPairAt p u a 0)
    (hz1 : ∀ s : ℕ, 0 < s → s ≤ a.val → ⟪p (s : ZMod k), u⟫ < ⟪p 0, u⟫)
    (hz2 : ∀ s : ℕ, a.val < s → s < k → ⟪p 0, u⟫ < ⟪p (s : ZMod k), u⟫) :
    IsRupert V := by
  refine Minimality.Frame.isRupert_neg V ?_
  let V' : Finset ℝ³ := V.image Neg.neg
  let M' : Finset ℝ³ := M.image Neg.neg
  let u' : ℝ³ := -u
  let p' : ZMod k → ℝ³ := fun i => -p (-i)
  have hu' : u' ≠ 0 := neg_ne_zero.mpr hu
  have hwV' : p' 0 - h • u' ∈ V' := by
    have heq : p' 0 - h • u' = -(p 0 - h • u) := by dsimp [p', u']; simp [neg_zero]; abel
    rw [heq]; exact mem_image_of_mem _ hwV
  have hpV' : ∀ i, p' i ∈ V' := fun i => mem_image_of_mem _ (hpV (-i))
  have hcyc' : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p' (i + 1) - p' i) (p' j - p' i) u' := by
    intro i j hji hji1
    have heq : det3 (p' (i + 1) - p' i) (p' j - p' i) u' =
        det3 (p ((-i - 1) + 1) - p (-i - 1)) (p (-j) - p (-i - 1)) u := by
      dsimp [p', u']
      have hidx : (-i - 1 : ZMod k) + 1 = -i := by ring
      have hneg_add : -(i + 1 : ZMod k) = -i - 1 := by ring
      rw [hidx, hneg_add]
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply]
      ring
    rw [heq]
    refine hcyc (-i - 1) (-j) ?_ ?_
    · intro h0; apply hji1
      have : -j = -(i + 1) := by rw [h0]; ring
      exact neg_inj.mp this
    · intro h0; apply hji
      have : -j = -i := by rw [h0]; ring
      exact neg_inj.mp this
  have hrest' : ∀ v ∈ V', v ∉ M' → v ≠ p' 0 - h • u' → (∀ j, v ≠ p' j) → ∀ i,
      0 < det3 (p' (i + 1) - p' i) (v - p' i) u' := by
    intro v hv hvM hvw hvp i
    rcases mem_image.mp hv with ⟨v₀, hv₀V, rfl⟩
    have hv₀M : v₀ ∉ M := fun h => hvM (mem_image_of_mem _ h)
    have hv₀w : v₀ ≠ p 0 - h • u := by
      intro h; apply hvw; rw [h]; dsimp [p', u']; simp [neg_zero]; abel
    have hv₀p : ∀ j, v₀ ≠ p j := by
      intro j h; apply hvp (-j); dsimp [p']; rw [neg_neg, h]
    have heq : det3 (p' (i + 1) - p' i) (-v₀ - p' i) u' =
        det3 (p ((-i - 1) + 1) - p (-i - 1)) (v₀ - p (-i - 1)) u := by
      dsimp [p', u']
      have hidx : (-i - 1 : ZMod k) + 1 = -i := by ring
      have hneg_add : -(i + 1 : ZMod k) = -i - 1 := by ring
      rw [hidx, hneg_add]
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply]
      ring
    rw [heq]
    exact hrest v₀ hv₀V hv₀M hv₀w hv₀p (-i - 1)
  have hM' : ∀ m ∈ M', ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ 0 < δ ∧
      m = p' (-1) + s • (p' 0 - p' (-1)) + δ • u' := by
    intro m hm
    rcases mem_image.mp hm with ⟨m₀, hm₀M, rfl⟩
    obtain ⟨s, δ, hs0, hs1, hδ0, rfl⟩ := hM m₀ hm₀M
    refine ⟨1 - s, δ, sub_pos.mpr hs1, sub_lt_self 1 hs0, hδ0, ?_⟩
    dsimp [p', u']; simp only [neg_zero, neg_neg]
    module
  let a' : ZMod k := -a - 1
  have ha'0 : a' ≠ 0 := by
    intro h0; apply ha1
    have : a + 1 = -a' := by dsimp [a']; ring
    rw [this, h0, neg_zero]
  have ha'1 : a' + 1 ≠ 0 := by
    intro h0; apply ha0
    have : a = -(a' + 1) := by dsimp [a']; ring
    rw [this, h0, neg_zero]
  have hpp' : ParPairAt p' u' a' 0 := by
    intro j hj0
    have hj'0 : -j ≠ 0 := neg_ne_zero.mpr hj0
    have horig := hpp (-j) hj'0
    have heq1 : det3 (p' (a' + 1) - p' a') (p' j - p' 0) u' =
        det3 (p (a + 1) - p a) (p (-j) - p 0) u := by
      dsimp [p', u', a']
      have h1 : -(-a - 1 + 1 : ZMod k) = a := by ring
      have h2 : -(-a - 1 : ZMod k) = a + 1 := by ring
      rw [h1, h2, neg_zero]
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply]; ring
    have heq2 : det3 (p' (a' + 1) - p' a') (p' 0 - p' a') u' =
        det3 (p (a + 1) - p a) (p 0 - p a) u := by
      dsimp [p', u', a']
      have h1 : -(-a - 1 + 1 : ZMod k) = a := by ring
      have h2 : -(-a - 1 : ZMod k) = a + 1 := by ring
      rw [h1, h2, neg_zero]
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply]; ring
    rw [heq1, heq2]; exact horig
  have ha'_val : a'.val = k - 1 - a.val := by
    have ha_lt := ZMod.val_lt a
    have ha_pos : 0 < a.val := by
      by_contra h0
      have : a.val = 0 := by omega
      apply ha0; rw [← ZMod.natCast_zmod_val a, this, Nat.cast_zero]
    have ha1_lt : a.val + 1 < k := by
      by_contra hge
      have heq : a.val = k - 1 := by omega
      apply ha1; rw [← ZMod.natCast_zmod_val a, heq, zmod_neg_one_cast hk, neg_add_cancel]
    have heq : a' = ((k - 1 - a.val : ℕ) : ZMod k) := by
      dsimp [a']
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one,
        ZMod.natCast_zmod_val]
      ring
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hz'1 : ∀ s : ℕ, 0 < s → s ≤ a'.val → ⟪p' 0, u'⟫ < ⟪p' (s : ZMod k), u'⟫ := by
    intro s hs1 hs2
    have heq0 : ⟪p' 0, u'⟫ = ⟪p 0, u⟫ := by dsimp [p', u']; simp [neg_zero]
    have heqs : ⟪p' (s : ZMod k), u'⟫ = ⟪p ((k - s : ℕ) : ZMod k), u⟫ := by
      dsimp [p', u']
      have hks : (-(s : ZMod k)) = ((k - s : ℕ) : ZMod k) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [hks, inner_neg_left, inner_neg_right, neg_neg]
    rw [heq0, heqs]
    exact hz2 (k - s) (by omega) (by omega)
  have hz'2 : ∀ s : ℕ, a'.val < s → s < k → ⟪p' (s : ZMod k), u'⟫ < ⟪p' 0, u'⟫ := by
    intro s hs1 hs2
    have heq0 : ⟪p' 0, u'⟫ = ⟪p 0, u⟫ := by dsimp [p', u']; simp [neg_zero]
    have heqs : ⟪p' (s : ZMod k), u'⟫ = ⟪p ((k - s : ℕ) : ZMod k), u⟫ := by
      dsimp [p', u']
      have hks : (-(s : ZMod k)) = ((k - s : ℕ) : ZMod k) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [hks, inner_neg_left, inner_neg_right, neg_neg]
    rw [heq0, heqs]
    exact hz1 (k - s) (by omega) (by omega)
  exact isRupert_of_edgeView_axleRim_k V' M' u' hu' hk p' h hh hwV' hpV' hcyc' hrest' hM'
    a' ha'0 ha'1 hpp' hz'1 hz'2

/-- Corollary (`k = 4, a = 1`): recovers `AxleRim.isRupert_of_edgeView_axleRim` from
`isRupert_of_edgeView_axleRim_k`. -/
theorem isRupert_of_edgeView_axleRim_of_k (V M : Finset ℝ³) (u : ℝ³) (hu : u ≠ 0)
    (p : ZMod 4 → ℝ³) (h : ℝ) (hh : 0 < h) (hwV : p 0 - h • u ∈ V) (hpV : ∀ i, p i ∈ V)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) u)
    (hrest : ∀ v ∈ V, v ∉ M → v ≠ p 0 - h • u → (∀ j, v ≠ p j) → ∀ i,
      0 < det3 (p (i + 1) - p i) (v - p i) u)
    (hM : ∀ m ∈ M, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ 0 < δ ∧ m = p 3 + s • (p 0 - p 3) + δ • u)
    (hpp : ParPairAt p u 1 0)
    (hz1 : ⟪p 0, u⟫ < ⟪p 1, u⟫) (hz2 : ⟪p 2, u⟫ < ⟪p 0, u⟫) (hz3 : ⟪p 3, u⟫ < ⟪p 0, u⟫) :
    IsRupert V := by
  have hM' : ∀ m ∈ M, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ 0 < δ ∧
      m = p (-1) + s • (p 0 - p (-1)) + δ • u := by
    simpa [show (-1 : ZMod 4) = 3 by decide] using hM
  refine isRupert_of_edgeView_axleRim_k V M u hu (by omega : 3 ≤ 4) p h hh hwV hpV hcyc hrest
    hM' 1 (by decide) (by decide) hpp ?_ ?_
  · intro s hs1 hs2
    have hval : (1 : ZMod 4).val = 1 := by decide
    rw [hval] at hs2
    have hs : s = 1 := by omega
    subst hs; simpa using hz1
  · intro s hs1 hs2
    have hval : (1 : ZMod 4).val = 1 := by decide
    rw [hval] at hs1
    interval_cases s
    · simpa using hz2
    · simpa using hz3

end Minimality.AxleRimK

#print axioms Minimality.AxleRimK.isRupert_of_edgeView_axleRim_k
#print axioms Minimality.AxleRimK.isRupert_of_edgeView_axleRim_k_after
#print axioms Minimality.AxleRimK.isRupert_of_edgeView_axleRim_of_k
