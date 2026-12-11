module

public import Minimality.MidQuad
public import Minimality.ResidueRows

@[expose] public section

/-!
# Middle piece loose ends (HT146): piercing from `Facts`, `σ₁ = 0` / `σ₂ = 0`, and `g = 0`

* **Part A (`pierce_of_facts`, `hpierce_of_facts`)**: derives the 5 piercing determinant signs
  `o(0,2,3,5) > 0`, `o(0,2,3,6) < 0`, `o(5,6,0,2) < 0`, `o(5,6,2,3) < 0`, `o(5,6,3,0) < 0`
  from `Facts Y s t`, and produces the positive affine piercing weights `(a0, a2, a3, m5, m6)`
  on `x` via Cramer's rule and `frameY`.
* **Part B (`isRupert_mid_quad_s1_zero`, `isRupert_mid_quad_s2_zero`)**: parallel-side strata
  `hs1 = 0` or `hs2 = 0` via eventual `ParPairAt` along the tilt `d_l` (`l = 1, 2`).
* **Part C (`isRupert_mid_quad_g0`)**: `g = 0` (`⟪F.N 4, x 3 - x 2⟫ = 0`) with facet `E` turned up
  by the tilt for `l = 1, 2` at views `23` and `32`.
-/

namespace Minimality.MidQuad2

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.Frame Minimality.T24 Minimality.T24.TailCerts
  Minimality.T24.SAT Minimality.T24.ResidueRows

/-! ### Part A: Piercing from `Facts` -/

/-- **HT146 Part A (determinant form)**: the five piercing determinant signs follow from `Facts Y s t`. -/
theorem pierce_of_facts {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 5 - Y 0]).det ∧
    (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 6 - Y 0]).det < 0 ∧
    (Matrix.of ![Y 6 - Y 5, Y 0 - Y 5, Y 2 - Y 5]).det < 0 ∧
    (Matrix.of ![Y 6 - Y 5, Y 2 - Y 5, Y 3 - Y 5]).det < 0 ∧
    (Matrix.of ![Y 6 - Y 5, Y 3 - Y 5, Y 0 - Y 5]).det < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 5 - Y 0]).det =
        (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det * (-1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]; exact H.f0
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 6 - Y 0]).det =
        -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]; exact neg_lt_zero.mpr H.d0
  · have h : (Matrix.of ![Y 6 - Y 5, Y 0 - Y 5, Y 2 - Y 5]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]; exact H.c6
  · have h : (Matrix.of ![Y 6 - Y 5, Y 2 - Y 5, Y 3 - Y 5]).det =
        (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]; linarith [H.f6]
  · have h3 : Y 3 = Y 0 + s • (Y 4 - Y 0) + t • (Y 5 - Y 0) := by
      rw [← sub_add_cancel (Y 3) (Y 0), H.hx3]; abel
    have h : (Matrix.of ![Y 6 - Y 5, Y 3 - Y 5, Y 0 - Y 5]).det =
        -s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h, neg_mul]; exact neg_lt_zero.mpr (mul_pos H.hs H.a6)

set_option maxHeartbeats 800000 in
/-- Cramer's rule: the 5 strict determinant signs in `Fin 3 → ℝ` yield a positive affine
piercing relation `a0 • Y 0 + a2 • Y 2 + a3 • Y 3 = m5 • Y 5 + m6 • Y 6`. -/
theorem pierce_affine_of_det {Y : Fin 7 → Fin 3 → ℝ}
    (ho1 : 0 < (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 5 - Y 0]).det)
    (ho2 : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 6 - Y 0]).det < 0)
    (ho3 : (Matrix.of ![Y 6 - Y 5, Y 0 - Y 5, Y 2 - Y 5]).det < 0)
    (ho4 : (Matrix.of ![Y 6 - Y 5, Y 2 - Y 5, Y 3 - Y 5]).det < 0)
    (ho5 : (Matrix.of ![Y 6 - Y 5, Y 3 - Y 5, Y 0 - Y 5]).det < 0) :
    ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • Y 0 + a2 • Y 2 + a3 • Y 3 = m5 • Y 5 + m6 • Y 6 := by
  let w0 := -(Matrix.of ![Y 6 - Y 5, Y 2 - Y 5, Y 3 - Y 5]).det
  let w2 := -(Matrix.of ![Y 6 - Y 5, Y 3 - Y 5, Y 0 - Y 5]).det
  let w3 := -(Matrix.of ![Y 6 - Y 5, Y 0 - Y 5, Y 2 - Y 5]).det
  let k5 := -(Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 6 - Y 0]).det
  let k6 := (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 5 - Y 0]).det
  have hw0 : 0 < w0 := neg_pos.mpr ho4
  have hw2 : 0 < w2 := neg_pos.mpr ho5
  have hw3 : 0 < w3 := neg_pos.mpr ho3
  have hk5 : 0 < k5 := neg_pos.mpr ho2
  have hk6 : 0 < k6 := ho1
  let S := w0 + w2 + w3
  have hS : 0 < S := by positivity
  have hS_eq : w0 + w2 + w3 = k5 + k6 := by
    dsimp [w0, w2, w3, k5, k6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  refine ⟨w0 / S, w2 / S, w3 / S, k5 / S, k6 / S,
    div_pos hw0 hS, div_pos hw2 hS, div_pos hw3 hS, div_pos hk5 hS, div_pos hk6 hS,
    ?_, ?_, ?_⟩
  · rw [← add_div, ← add_div]; exact div_self hS.ne'
  · rw [← add_div, ← hS_eq]; exact div_self hS.ne'
  · ext c
    have hnum : w0 * Y 0 c + w2 * Y 2 c + w3 * Y 3 c = k5 * Y 5 c + k6 * Y 6 c := by
      fin_cases c <;>
      · dsimp [w0, w2, w3, k5, k6]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
        ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiv := congrArg (· / S) hnum
    simpa [add_div, div_mul_eq_mul_div] using hdiv

/-- **HT146 Part A (`hpierce` on `x`)**: from `F : S0xFac 9 s0x_S24 x` and `hs, ht, hx3`,
produces the `hpierce` hypothesis of `isRupert_mid_quad`. -/
theorem hpierce_of_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • x 0 + a2 • x 2 + a3 • x 3 = m5 • x 5 + m6 • x 6 := by
  have H := facts_of_fac F hs ht hx3
  obtain ⟨ho1, ho2, ho3, ho4, ho5⟩ := pierce_of_facts H
  obtain ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, hY⟩ :=
    pierce_affine_of_det ho1 ho2 ho3 ho4 ho5
  have hE := frameE_det_ne_of_fac F
  have hrepr : ∀ v : Fin 7,
      WithLp.ofLp (x v - x 1) = Matrix.mulVec (frameE x 1 0 2 6) (frameY x 1 0 2 6 v) := by
    intro v
    rw [frameY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE),
      Matrix.one_mulVec]
  refine ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, ?_⟩
  apply PiLp.ext
  intro c
  have hmul : Matrix.mulVec (frameE x 1 0 2 6)
      (a0 • frameY x 1 0 2 6 0 + a2 • frameY x 1 0 2 6 2 + a3 • frameY x 1 0 2 6 3) =
      Matrix.mulVec (frameE x 1 0 2 6)
      (m5 • frameY x 1 0 2 6 5 + m6 • frameY x 1 0 2 6 6) := by
    rw [hY]
  have hm := congrFun hmul c
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ← hrepr, Pi.add_apply, Pi.smul_apply,
    PiLp.sub_apply, smul_eq_mul] at hm
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination hm + (hasum - hmsum) * x 1 c

/-! ### Parts B & C: `mid_tilt_Rupert_g0` and `isRupert_mid_quad_ev` -/

private lemma mid_tilt_Rupert_g0 {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD T24.SAT.s0x_S24 c U Dn) {p J v₁ v₂ : Fin 7} (hpJ : p ≠ J)
    (hp₁ : p ∈ T24.SAT.s0x_S24 6) (hp₂ : p ∈ T24.SAT.s0x_S24 7)
    (hJ₁ : J ∈ T24.SAT.s0x_S24 6) (hJ₂ : J ∈ T24.SAT.s0x_S24 7)
    (hv₁ : v₁ ∈ T24.SAT.s0x_S24 7) (hv₁' : v₁ ∉ T24.SAT.s0x_S24 6) (hv₂' : v₂ ∉ T24.SAT.s0x_S24 7)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, x J - x p⟫ ∨
      (⟪F.N t, x J - x p⟫ = 0 ∧
       0 < ⟪F.N t, (1 : ℝ) • (x v₁ - x p) + (x v₂ - x p)⟫ ∧
       0 < ⟪F.N t, (2 : ℝ) • (x v₁ - x p) + (x v₂ - x p)⟫))
    (hD : ∀ t ∈ Dn, t ≠ 6 → t ≠ 7 → ⟪F.N t, x J - x p⟫ < 0 ∨
      (⟪F.N t, x J - x p⟫ = 0 ∧
       ⟪F.N t, (1 : ℝ) • (x v₁ - x p) + (x v₂ - x p)⟫ < 0 ∧
       ⟪F.N t, (2 : ℝ) • (x v₁ - x p) + (x v₂ - x p)⟫ < 0))
    {a b d : ZMod 4} (hba : b ≠ a) (hba1 : b ≠ a + 1)
    (hda : d ≠ a) (hda1 : d ≠ a + 1) (hdb : d ≠ b)
    (hmatch1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (0 < det3 (x (c (a + 1)) - x (c a)) (x (c b) - x (c a))
          (x J - x p + ε • ((1 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) ∧
       det3 (x (c (a + 1)) - x (c a)) (x (c d) - x (c b))
          (x J - x p + ε • ((1 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) < 0) ∨
      (det3 (x (c (a + 1)) - x (c a)) (x (c b) - x (c a))
          (x J - x p + ε • ((1 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) < 0 ∧
       0 < det3 (x (c (a + 1)) - x (c a)) (x (c d) - x (c b))
          (x J - x p + ε • ((1 : ℝ) • (x v₁ - x p) + (x v₂ - x p)))))
    (hmatch2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (0 < det3 (x (c (a + 1)) - x (c a)) (x (c b) - x (c a))
          (x J - x p + ε • ((2 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) ∧
       det3 (x (c (a + 1)) - x (c a)) (x (c d) - x (c b))
          (x J - x p + ε • ((2 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) < 0) ∨
      (det3 (x (c (a + 1)) - x (c a)) (x (c b) - x (c a))
          (x J - x p + ε • ((2 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) < 0 ∧
       0 < det3 (x (c (a + 1)) - x (c a)) (x (c d) - x (c b))
          (x J - x p + ε • ((2 : ℝ) • (x v₁ - x p) + (x v₂ - x p)))))
    (hz : DepthSepZ (fun i => ⟪x (c i), x J - x p⟫) a b) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hJp : x J ≠ x p := fun h => hpJ (hx h).symm
  have hcell : ∀ l : ℝ, l = 1 ∨ l = 2 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn ((x J - x p) + ε • (l • (x v₁ - x p) + (x v₂ - x p))) := by
    intro l hl
    have hl_pos : 0 < l := by rcases hl with rfl | rfl <;> norm_num
    refine ev_cellAt_tilt F (fun t ht => ?_) (fun t ht => ?_)
    · rcases hU t ht with hpos | ⟨hz0, h1, h2⟩
      · exact Or.inl hpos
      · refine Or.inr ⟨hz0, ?_⟩
        rcases hl with rfl | rfl <;> assumption
    · by_cases h6 : t = 6
      · subst h6
        refine Or.inr ⟨?_, evTilt_back₁ F hp₁ hv₁' v₂ hl_pos⟩
        rw [F.inner_sub, F.zero _ _ hJ₁, F.zero _ _ hp₁, sub_zero]
      · by_cases h7 : t = 7
        · subst h7
          refine Or.inr ⟨?_, evTilt_back₂ F hp₂ v₁ hv₂' hl_pos.le⟩
          rw [F.inner_sub, F.zero _ _ hJ₂, F.zero _ _ hp₂, sub_zero]
        · rcases hD t ht h6 h7 with hneg | ⟨hz0, h1, h2⟩
          · exact Or.inl hneg
          · refine Or.inr ⟨hz0, ?_⟩
            rcases hl with rfl | rfl <;> assumption
  have hpp1_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt (fun i => x (c i))
      ((x J - x p) + ε • ((1 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) a b :=
    hmatch1.mono fun _ h => parPairAt_of_det_sign hba hba1 hda hda1 hdb h
  have hpp2_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt (fun i => x (c i))
      ((x J - x p) + ε • ((2 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) a b :=
    hmatch2.mono fun _ h => parPairAt_of_det_sign hba hba1 hda hda1 hdb h
  obtain ⟨ε₁, hpp₁, _⟩ := (hpp1_ev.and self_mem_nhdsWithin).exists
  have hW0 : Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)) ≠ 0 :=
    @Wv_ne_zero_of_parPairAt 4 _ (by omega) (fun i => x (c i)) _ a b hpp₁
  obtain ⟨l, hl12, hW⟩ := exists_tilt_Wv_ne hW0 (fun hu h1 h2 =>
    eq_zero_of_perp_edgeFrame F hJp hp₁ hp₂ hJ₁ hJ₂ hv₁ hv₁' hv₂' hu h1 h2)
  rcases hl12 with hl1 | hl2
  · rw [hl1] at hW
    have hW1 : ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), x J - x p⟫ ≠ 0 ∨
        ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), (1 : ℝ) • (x v₁ - x p) + (x v₂ - x p)⟫ ≠ 0 := by
      simpa using hW
    exact mid_tilt_Rupert_aux F hc hcyc (hcell 1 (Or.inl rfl)) hpp1_ev hz hW1
  · rw [hl2] at hW
    have hW2 : ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), x J - x p⟫ ≠ 0 ∨
        ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), (2 : ℝ) • (x v₁ - x p) + (x v₂ - x p)⟫ ≠ 0 := by
      simpa using hW
    exact mid_tilt_Rupert_aux F hc hcyc (hcell 2 (Or.inr rfl)) hpp2_ev hz hW2

private lemma rim_signs_of_cell {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD T24.SAT.s0x_S24 c U Dn) {u d : ℝ³}
    (hcell : ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn (u + ε • d)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d)) ∨
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d) < 0) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  obtain ⟨ε₀, hC₀, _⟩ := (hcell.and self_mem_nhdsWithin).exists
  have hc20 : c 2 ≠ c 0 := fun h => absurd (hc h) (by decide)
  have hc21 : c 2 ≠ c 1 := fun h => absurd (hc h) (by decide)
  rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hC₀ with hp₀ | hn₀
  · left
    refine hcell.mono fun ε hC => ?_
    rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hC with hp | hn
    · exact hp
    · exfalso
      let ψ : ℝ → ℝ := fun t =>
        det3 (x (c 1) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d) + t • (u + ε • d))
      have hψ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≠ 0 := fun t ht => by
        have hseg : CellAt F U Dn ((1 - t) • (u + ε₀ • d) + t • (u + ε • d)) := by
          have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · simp [hC₀.1 k hk]
            · rcases eq_or_lt_of_le h1t with _ | h1t_pos
              · have : t = 1 := by linarith
                subst this; simp [hC.1 k hk]
              · exact add_pos (mul_pos h1t_pos (hC₀.1 k hk)) (mul_pos ht_pos (hC.1 k hk))
          · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · simp [hC₀.2 k hk]
            · rcases eq_or_lt_of_le h1t with _ | h1t_pos
              · have : t = 1 := by linarith
                subst this; simp [hC.2 k hk]
              · exact add_neg (mul_neg_of_pos_of_neg h1t_pos (hC₀.2 k hk))
                  (mul_neg_of_pos_of_neg ht_pos (hC.2 k hk))
        rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hseg with hp' | hn'
        · exact (hp' 0 (c 2) hc20 hc21).ne'
        · exact (hn' 0 (c 2) hc20 hc21).ne
      have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
        dsimp [ψ]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      have hψ0 : 0 < ψ 0 := by simpa [ψ] using hp₀ 0 (c 2) hc20 hc21
      have hψ1 : ψ 1 < 0 := by simpa [ψ] using hn 0 (c 2) hc20 hc21
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont ⟨hψ1.le, hψ0.le⟩
      exact hψ_ne t ht hft
  · right
    refine hcell.mono fun ε hC => ?_
    rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hC with hp | hn
    · exfalso
      let ψ : ℝ → ℝ := fun t =>
        det3 (x (c 1) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d) + t • (u + ε • d))
      have hψ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≠ 0 := fun t ht => by
        have hseg : CellAt F U Dn ((1 - t) • (u + ε₀ • d) + t • (u + ε • d)) := by
          have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · simp [hC₀.1 k hk]
            · rcases eq_or_lt_of_le h1t with _ | h1t_pos
              · have : t = 1 := by linarith
                subst this; simp [hC.1 k hk]
              · exact add_pos (mul_pos h1t_pos (hC₀.1 k hk)) (mul_pos ht_pos (hC.1 k hk))
          · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · simp [hC₀.2 k hk]
            · rcases eq_or_lt_of_le h1t with _ | h1t_pos
              · have : t = 1 := by linarith
                subst this; simp [hC.2 k hk]
              · exact add_neg (mul_neg_of_pos_of_neg h1t_pos (hC₀.2 k hk))
                  (mul_neg_of_pos_of_neg ht_pos (hC.2 k hk))
        rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hseg with hp' | hn'
        · exact (hp' 0 (c 2) hc20 hc21).ne'
        · exact (hn' 0 (c 2) hc20 hc21).ne
      have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
        dsimp [ψ]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      have hψ0 : ψ 0 < 0 := by simpa [ψ] using hn₀ 0 (c 2) hc20 hc21
      have hψ1 : 0 < ψ 1 := by simpa [ψ] using hp 0 (c 2) hc20 hc21
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont ⟨hψ0.le, hψ1.le⟩
      exact hψ_ne t ht hft
    · exact hn

set_option maxHeartbeats 1600000 in
/-- **Unified eventual-sign / `g ≥ 0` quad theorem** covering `hs1 = 0`, `hs2 = 0`, and `g = 0`. -/
theorem isRupert_mid_quad_ev {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE' : 0 < ⟪F.N 4, x 3 - x 2⟫ ∨
      (⟪F.N 4, x 3 - x 2⟫ = 0 ∧
       0 < ⟪F.N 4, (1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)⟫ ∧
       0 < ⟪F.N 4, (2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)⟫ ∧
       ⟪F.N 4, (1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)⟫ < 0 ∧
       ⟪F.N 4, (2 : ℝ) • (x 6 - x 3) + (x 5 - x 3)⟫ < 0))
    (hs12_nz : det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) ≠ 0 ∨
               det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) ≠ 0)
    (hs1_ev :
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ),
          det3 (x 5 - x 0) (x 6 - x 3) ((x 3 - x 2) + ε • ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) < 0 ∧
          det3 (x 5 - x 0) (x 6 - x 3) ((x 3 - x 2) + ε • ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) < 0) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          det3 (x 5 - x 0) (x 2 - x 6) ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) < 0 ∧
          det3 (x 5 - x 0) (x 2 - x 6) ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) < 0)) ∨
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (x 5 - x 0) (x 6 - x 3) ((x 3 - x 2) + ε • ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) ∧
          0 < det3 (x 5 - x 0) (x 6 - x 3) ((x 3 - x 2) + ε • ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)))) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (x 5 - x 0) (x 2 - x 6) ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) ∧
          0 < det3 (x 5 - x 0) (x 2 - x 6) ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3))))))
    (hs2_ev :
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ),
          det3 (x 3 - x 5) (x 0 - x 6) ((x 3 - x 2) + ε • ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) < 0 ∧
          det3 (x 3 - x 5) (x 0 - x 6) ((x 3 - x 2) + ε • ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) < 0) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (x 2 - x 5) (x 0 - x 6) ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) ∧
          0 < det3 (x 2 - x 5) (x 0 - x 6) ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3))))) ∨
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (x 3 - x 5) (x 0 - x 6) ((x 3 - x 2) + ε • ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) ∧
          0 < det3 (x 3 - x 5) (x 0 - x 6) ((x 3 - x 2) + ε • ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)))) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          det3 (x 2 - x 5) (x 0 - x 6) ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) < 0 ∧
          det3 (x 2 - x 5) (x 0 - x 6) ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) < 0)))
    (hpierce : ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • x 0 + a2 • x 2 + a3 • x 3 = m5 • x 5 + m6 • x 6)
    (hdist : ∀ i ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) →
      ⟪x i - x j, x 3 - x 2⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  let u : ℝ³ := x 3 - x 2
  let z : Fin 7 → ℝ := fun i => ⟪x i, u⟫
  have hne : ∀ i ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) → z i ≠ z j := by
    intro i hi j hj hij h23 h32 heq
    apply hdist i hi j hj hij h23 h32
    rw [inner_sub_left]; exact sub_eq_zero.mpr heq
  have hz23 : z 2 < z 3 := by
    have h0 : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h =>
        absurd (EdgeViewLink.inj_of_fac24 F (a₁ := 3) (a₂ := 2) h) (by decide))))
    dsimp [z, u]; rw [inner_sub_left] at h0; linarith
  have hD3_neg : ⟪F.N 3, x 2 - x 3⟫ < 0 := by
    have h3 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
    have h2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
    rw [F.inner_sub, h3, sub_zero]; exact h2
  have hU23 : ∀ t ∈ U23, 0 < ⟪F.N t, x 3 - x 2⟫ ∨
      (⟪F.N t, x 3 - x 2⟫ = 0 ∧
       0 < ⟪F.N t, (1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)⟫ ∧
       0 < ⟪F.N t, (2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)⟫) := by
    intro t ht; fin_cases t <;> simp [U23] at ht <;> dsimp
    · exact Or.inl (by
        have heq : ⟪F.N 3, x 3 - x 2⟫ = -⟪F.N 3, x 2 - x 3⟫ := by rw [← inner_neg_right]; simp
        rw [heq]; exact neg_pos.mpr hD3_neg)
    · rcases hE' with hpos | ⟨hz0, h1, h2, _, _⟩
      · exact Or.inl hpos
      · exact Or.inr ⟨hz0, h1, h2⟩
    · exact Or.inl (by
        have h0 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
        have h2 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
        rw [F.inner_sub, h0, zero_sub]; exact neg_pos.mpr h2)
  have hD23 : ∀ t ∈ Dn23, t ≠ 6 → t ≠ 7 → ⟪F.N t, x 3 - x 2⟫ < 0 ∨
      (⟪F.N t, x 3 - x 2⟫ = 0 ∧
       ⟪F.N t, (1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)⟫ < 0 ∧
       ⟪F.N t, (2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)⟫ < 0) := by
    intro t ht h6 h7; fin_cases t <;> simp [Dn23] at ht <;> dsimp
    · exact Or.inl (by
        have h0 : F.f 0 (x 2) = 0 := F.zero 0 2 (by decide)
        have h3 : F.f 0 (x 3) < 0 := F.neg 0 3 (by decide)
        rw [F.inner_sub, h0, sub_zero]; exact h3)
    · exact Or.inl hB'
    · exact Or.inl (by
        have h3 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
        have h2 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
        rw [F.inner_sub, h2, sub_zero]; exact h3)
    · exact Or.inl (by
        have h3 : F.f 5 (x 3) < 0 := F.neg 5 3 (by decide)
        have h2 : F.f 5 (x 2) = 0 := F.zero 5 2 (by decide)
        rw [F.inner_sub, h2, sub_zero]; exact h3)
    · exact absurd rfl h6
    · exact absurd rfl h7
  have hU32 : ∀ t ∈ U32, 0 < ⟪F.N t, x 2 - x 3⟫ ∨
      (⟪F.N t, x 2 - x 3⟫ = 0 ∧
       0 < ⟪F.N t, (1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)⟫ ∧
       0 < ⟪F.N t, (2 : ℝ) • (x 6 - x 3) + (x 5 - x 3)⟫) := by
    intro t ht; fin_cases t <;> simp [U32] at ht <;> dsimp
    · exact Or.inl (by
        have h0 : F.f 0 (x 2) = 0 := F.zero 0 2 (by decide)
        have h3 : F.f 0 (x 3) < 0 := F.neg 0 3 (by decide)
        rw [F.inner_sub, h0, zero_sub]; exact neg_pos.mpr h3)
    · exact Or.inl (by
        have heq : ⟪F.N 1, x 2 - x 3⟫ = -⟪F.N 1, x 3 - x 2⟫ := by rw [← inner_neg_right]; simp
        rw [heq]; exact neg_pos.mpr hB')
    · exact Or.inl (by
        have h3 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
        have h2 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
        rw [F.inner_sub, h2, zero_sub]; exact neg_pos.mpr h3)
    · exact Or.inl (by
        have h3 : F.f 5 (x 3) < 0 := F.neg 5 3 (by decide)
        have h2 : F.f 5 (x 2) = 0 := F.zero 5 2 (by decide)
        rw [F.inner_sub, h2, zero_sub]; exact neg_pos.mpr h3)
  have hD32 : ∀ t ∈ Dn32, t ≠ 6 → t ≠ 7 → ⟪F.N t, x 2 - x 3⟫ < 0 ∨
      (⟪F.N t, x 2 - x 3⟫ = 0 ∧
       ⟪F.N t, (1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)⟫ < 0 ∧
       ⟪F.N t, (2 : ℝ) • (x 6 - x 3) + (x 5 - x 3)⟫ < 0) := by
    intro t ht h6 h7; fin_cases t <;> simp [Dn32] at ht <;> dsimp
    · exact Or.inl hD3_neg
    · rcases hE' with hpos | ⟨hz0, _, _, h1, h2⟩
      · exact Or.inl (by
          have heq : ⟪F.N 4, x 2 - x 3⟫ = -⟪F.N 4, x 3 - x 2⟫ := by rw [← inner_neg_right]; simp
          rw [heq]; exact neg_lt_zero.mpr hpos)
      · exact Or.inr ⟨by
          have heq : ⟪F.N 4, x 2 - x 3⟫ = -⟪F.N 4, x 3 - x 2⟫ := by rw [← inner_neg_right]; simp
          rw [heq, hz0, neg_zero], h1, h2⟩
    · exact absurd rfl h6
    · exact absurd rfl h7
    · exact Or.inl (by
        have h0 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
        have h2 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
        rw [F.inner_sub, h0, sub_zero]; exact h2)
  have hcell23 : ∀ l : ℝ, l = 1 ∨ l = 2 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U23 Dn23 ((x 3 - x 2) + ε • (l • (x 6 - x 2) + (x 5 - x 2))) := by
    intro l hl
    have hl_pos : 0 < l := by rcases hl with rfl | rfl <;> norm_num
    refine ev_cellAt_tilt F (fun t ht => ?_) (fun t ht => ?_)
    · rcases hU23 t ht with hpos | ⟨hz0, h1, h2⟩
      · exact Or.inl hpos
      · refine Or.inr ⟨hz0, ?_⟩; rcases hl with rfl | rfl <;> assumption
    · by_cases h6 : t = 6
      · subst h6
        refine Or.inr ⟨?_, evTilt_back₁ F (by decide) (by decide) 5 hl_pos⟩
        rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
      · by_cases h7 : t = 7
        · subst h7
          refine Or.inr ⟨?_, evTilt_back₂ F (by decide) 6 (by decide) hl_pos.le⟩
          rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
        · rcases hD23 t ht h6 h7 with hneg | ⟨hz0, h1, h2⟩
          · exact Or.inl hneg
          · refine Or.inr ⟨hz0, ?_⟩; rcases hl with rfl | rfl <;> assumption
  have hcell32 : ∀ l : ℝ, l = 1 ∨ l = 2 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U32 Dn32 ((x 2 - x 3) + ε • (l • (x 6 - x 3) + (x 5 - x 3))) := by
    intro l hl
    have hl_pos : 0 < l := by rcases hl with rfl | rfl <;> norm_num
    refine ev_cellAt_tilt F (fun t ht => ?_) (fun t ht => ?_)
    · rcases hU32 t ht with hpos | ⟨hz0, h1, h2⟩
      · exact Or.inl hpos
      · refine Or.inr ⟨hz0, ?_⟩; rcases hl with rfl | rfl <;> assumption
    · by_cases h6 : t = 6
      · subst h6
        refine Or.inr ⟨?_, evTilt_back₁ F (by decide) (by decide) 5 hl_pos⟩
        rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
      · by_cases h7 : t = 7
        · subst h7
          refine Or.inr ⟨?_, evTilt_back₂ F (by decide) 6 (by decide) hl_pos.le⟩
          rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
        · rcases hD32 t ht h6 h7 with hneg | ⟨hz0, h1, h2⟩
          · exact Or.inl hneg
          · refine Or.inr ⟨hz0, ?_⟩; rcases hl with rfl | rfl <;> assumption
  have htend_ge0 : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 a b (u + ε • d)) → 0 ≤ det3 a b u := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b u)) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact ge_of_tendsto hlim (hev.mono fun _ h => h.le)
  have htend_le0 : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), det3 a b (u + ε • d) < 0) → det3 a b u ≤ 0 := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b u)) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact le_of_tendsto hlim (hev.mono fun _ h => h.le)
  have htend_ge0_neg : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 a b (-u + ε • d)) → 0 ≤ det3 a b (-u) := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (-u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (-u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b (-u))) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact ge_of_tendsto hlim (hev.mono fun _ h => h.le)
  have htend_le0_neg : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), det3 a b (-u + ε • d) < 0) → det3 a b (-u) ≤ 0 := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (-u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (-u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b (-u))) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact le_of_tendsto hlim (hev.mono fun _ h => h.le)
  have hd_neg_u : x 2 - x 3 = -u := by dsimp [u]; abel
  have same_two : ∀ {c : ZMod 4 → Fin 7}, Function.Injective c →
      ∀ {U Dn : Finset (Fin 9)}, S0xCycUD T24.SAT.s0x_S24 c U Dn →
      ∀ {u0 d1 d2 : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn (u0 + ε • d1)) →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn (u0 + ε • d2)) →
      (∃ i q, q ≠ c i ∧ q ≠ c (i + 1) ∧ det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) u0 ≠ 0) →
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
          0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u0 + ε • d1)) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
          0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u0 + ε • d2))) ∨
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
          det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u0 + ε • d1) < 0) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
          det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u0 + ε • d2) < 0)) := by
    intro c hc U Dn hcyc u0 d1 d2 hc1 hc2 hnon
    rcases rim_signs_of_cell F hc hcyc hc1 with hr1 | hr1 <;>
      rcases rim_signs_of_cell F hc hcyc hc2 with hr2 | hr2
    · exact Or.inl ⟨hr1, hr2⟩
    · exfalso; obtain ⟨i, q, hq1, hq2, hnz⟩ := hnon
      have hcont1 : Continuous (fun ε : ℝ => det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u0 + ε • d1)) := by
        simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      have hcont2 : Continuous (fun ε : ℝ => det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u0 + ε • d2)) := by
        simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      have hge := ge_of_tendsto (by simpa using (hcont1.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto)
        (hr1.mono fun _ h => (h i q hq1 hq2).le)
      have hle := le_of_tendsto (by simpa using (hcont2.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto)
        (hr2.mono fun _ h => (h i q hq1 hq2).le)
      exact hnz (le_antisymm hle hge)
    · exfalso; obtain ⟨i, q, hq1, hq2, hnz⟩ := hnon
      have hcont1 : Continuous (fun ε : ℝ => det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u0 + ε • d1)) := by
        simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      have hcont2 : Continuous (fun ε : ℝ => det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u0 + ε • d2)) := by
        simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      have hle := le_of_tendsto (by simpa using (hcont1.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto)
        (hr1.mono fun _ h => (h i q hq1 hq2).le)
      have hge := ge_of_tendsto (by simpa using (hcont2.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto)
        (hr2.mono fun _ h => (h i q hq1 hq2).le)
      exact hnz (le_antisymm hle hge)
    · exact Or.inr ⟨hr1, hr2⟩
  have hnon23 : ∃ i q, q ≠ cQuad23 i ∧ q ≠ cQuad23 (i + 1) ∧
      det3 (x (cQuad23 (i + 1)) - x (cQuad23 i)) (x q - x (cQuad23 i)) (x 3 - x 2) ≠ 0 := by
    rcases hs12_nz with hs1 | hs2
    · by_cases h3 : det3 (x 5 - x 0) (x 3 - x 0) (x 3 - x 2) = 0
      · refine ⟨0, 6, by decide, by decide, fun h6 => hs1 ?_⟩
        change det3 (x 5 - x 0) (x 3 - x 0) (x 3 - x 2) = 0 at h3
        change det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 2) = 0 at h6
        have hdiff : det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) =
            det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 2) - det3 (x 5 - x 0) (x 3 - x 0) (x 3 - x 2) := by
          simp only [det3_expand, PiLp.sub_apply]; ring
        rw [hdiff, h6, h3, sub_zero]
      · exact ⟨0, 3, by decide, by decide, h3⟩
    · by_cases h0 : det3 (x 3 - x 5) (x 0 - x 5) (x 3 - x 2) = 0
      · refine ⟨1, 6, by decide, by decide, fun h6 => hs2 ?_⟩
        change det3 (x 3 - x 5) (x 0 - x 5) (x 3 - x 2) = 0 at h0
        change det3 (x 3 - x 5) (x 6 - x 5) (x 3 - x 2) = 0 at h6
        have hdiff : det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) =
            det3 (x 3 - x 5) (x 0 - x 5) (x 3 - x 2) - det3 (x 3 - x 5) (x 6 - x 5) (x 3 - x 2) := by
          simp only [det3_expand, PiLp.sub_apply]; ring
        rw [hdiff, h0, h6, sub_zero]
      · exact ⟨1, 0, by decide, by decide, h0⟩
  have hnon32 : ∃ i q, q ≠ cQuad32 i ∧ q ≠ cQuad32 (i + 1) ∧
      det3 (x (cQuad32 (i + 1)) - x (cQuad32 i)) (x q - x (cQuad32 i)) (x 2 - x 3) ≠ 0 := by
    rcases hs12_nz with hs1 | hs2
    · by_cases h2 : det3 (x 5 - x 0) (x 2 - x 0) (x 2 - x 3) = 0
      · refine ⟨0, 6, by decide, by decide, fun h6 => hs1 ?_⟩
        change det3 (x 5 - x 0) (x 2 - x 0) (x 2 - x 3) = 0 at h2
        change det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 3) = 0 at h6
        have hdiff : det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) =
            det3 (x 5 - x 0) (x 2 - x 0) (x 2 - x 3) - det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 3) := by
          simp only [det3_expand, PiLp.sub_apply]; ring
        rw [hdiff, h2, h6, sub_zero]
      · exact ⟨0, 2, by decide, by decide, h2⟩
    · by_cases h0 : det3 (x 2 - x 5) (x 0 - x 5) (x 2 - x 3) = 0
      · refine ⟨1, 6, by decide, by decide, fun h6 => hs2 ?_⟩
        change det3 (x 2 - x 5) (x 0 - x 5) (x 2 - x 3) = 0 at h0
        change det3 (x 2 - x 5) (x 6 - x 5) (x 2 - x 3) = 0 at h6
        have hdiff : det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) =
            det3 (x 2 - x 5) (x 6 - x 5) (x 2 - x 3) - det3 (x 2 - x 5) (x 0 - x 5) (x 2 - x 3) := by
          simp only [det3_expand, PiLp.sub_apply]; ring
        rw [hdiff, h6, h0, sub_zero]
      · exact ⟨1, 0, by decide, by decide, h0⟩
  have hsign23 := same_two inj_cQuad23 cyc_cQuad23 (hcell23 1 (Or.inl rfl)) (hcell23 2 (Or.inr rfl)) hnon23
  have hsign32 := same_two inj_cQuad32 cyc_cQuad32 (hcell32 1 (Or.inl rfl)) (hcell32 2 (Or.inr rfl)) hnon32
  have h05 := hne 0 (by decide) 5 (by decide) (by decide) (by decide) (by decide)
  have h06 := hne 0 (by decide) 6 (by decide) (by decide) (by decide) (by decide)
  have h02 := hne 0 (by decide) 2 (by decide) (by decide) (by decide) (by decide)
  have h03 := hne 0 (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  have h56 := hne 5 (by decide) 6 (by decide) (by decide) (by decide) (by decide)
  have h52 := hne 5 (by decide) 2 (by decide) (by decide) (by decide) (by decide)
  have h53 := hne 5 (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  have h62 := hne 6 (by decide) 2 (by decide) (by decide) (by decide) (by decide)
  have h63 := hne 6 (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  have hnp : ¬ ((z 0 < z 5 ∧ z 2 < z 5 ∧ z 3 < z 5 ∧ z 0 < z 6 ∧ z 2 < z 6 ∧ z 3 < z 6) ∨
                (z 5 < z 0 ∧ z 5 < z 2 ∧ z 5 < z 3 ∧ z 6 < z 0 ∧ z 6 < z 2 ∧ z 6 < z 3)) :=
    not_pierce_sep hpierce
  let go23 : ∀ {a b d : ZMod 4}, b ≠ a → b ≠ a + 1 → d ≠ a → d ≠ a + 1 → d ≠ b →
      DepthSepZ (z4 (z 0) (z 5) (z 3) (z 6)) a b →
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ),
          det3 (x (cQuad23 (a + 1)) - x (cQuad23 a)) (x (cQuad23 d) - x (cQuad23 b))
            ((x 3 - x 2) + ε • ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) < 0 ∧
          det3 (x (cQuad23 (a + 1)) - x (cQuad23 a)) (x (cQuad23 d) - x (cQuad23 b))
            ((x 3 - x 2) + ε • ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) < 0) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad23 i → q ≠ cQuad23 (i + 1) →
          0 < det3 (x (cQuad23 (i + 1)) - x (cQuad23 i)) (x q - x (cQuad23 i))
            ((x 3 - x 2) + ε • ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)))) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad23 i → q ≠ cQuad23 (i + 1) →
          0 < det3 (x (cQuad23 (i + 1)) - x (cQuad23 i)) (x q - x (cQuad23 i))
            ((x 3 - x 2) + ε • ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2))))) ∨
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (x (cQuad23 (a + 1)) - x (cQuad23 a)) (x (cQuad23 d) - x (cQuad23 b))
            ((x 3 - x 2) + ε • ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) ∧
          0 < det3 (x (cQuad23 (a + 1)) - x (cQuad23 a)) (x (cQuad23 d) - x (cQuad23 b))
            ((x 3 - x 2) + ε • ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)))) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad23 i → q ≠ cQuad23 (i + 1) →
          det3 (x (cQuad23 (i + 1)) - x (cQuad23 i)) (x q - x (cQuad23 i))
            ((x 3 - x 2) + ε • ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) < 0) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad23 i → q ≠ cQuad23 (i + 1) →
          det3 (x (cQuad23 (i + 1)) - x (cQuad23 i)) (x q - x (cQuad23 i))
            ((x 3 - x 2) + ε • ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) < 0)) →
      IsRupert (univ.image x) := by
    intro a b d hba hba1 hda hda1 hdb hz23' hok
    have hz' : DepthSepZ (fun i => ⟪x (cQuad23 i), x 3 - x 2⟫) a b := by
      have heq : (fun i => ⟪x (cQuad23 i), x 3 - x 2⟫) = z4 (z 0) (z 5) (z 3) (z 6) := by
        ext i; fin_cases i <;> rfl
      rw [heq]; exact hz23'
    have hcb : cQuad23 b ≠ cQuad23 a := fun h => hba (inj_cQuad23 h)
    have hcb1 : cQuad23 b ≠ cQuad23 (a + 1) := fun h => hba1 (inj_cQuad23 h)
    rcases hok with ⟨hneg, hr1, hr2⟩ | ⟨hpos, hr1, hr2⟩
    · refine mid_tilt_Rupert_g0 F inj_cQuad23 cyc_cQuad23 (p := 2) (J := 3) (v₁ := 6) (v₂ := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hU23 hD23 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and hneg).mono fun ε ⟨h1, h2, _⟩ =>
          Or.inl ⟨h1 a (cQuad23 b) hcb hcb1, h2⟩
      · exact (hr2.and hneg).mono fun ε ⟨h1, _, h2⟩ =>
          Or.inl ⟨h1 a (cQuad23 b) hcb hcb1, h2⟩
    · refine mid_tilt_Rupert_g0 F inj_cQuad23 cyc_cQuad23 (p := 2) (J := 3) (v₁ := 6) (v₂ := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hU23 hD23 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and hpos).mono fun ε ⟨h1, h2, _⟩ =>
          Or.inr ⟨h1 a (cQuad23 b) hcb hcb1, h2⟩
      · exact (hr2.and hpos).mono fun ε ⟨h1, _, h2⟩ =>
          Or.inr ⟨h1 a (cQuad23 b) hcb hcb1, h2⟩
  let go32 : ∀ {a b d : ZMod 4}, b ≠ a → b ≠ a + 1 → d ≠ a → d ≠ a + 1 → d ≠ b →
      DepthSepZ (z4 (z 0) (z 5) (z 2) (z 6)) a b →
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ),
          det3 (x (cQuad32 (a + 1)) - x (cQuad32 a)) (x (cQuad32 d) - x (cQuad32 b))
            ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) < 0 ∧
          det3 (x (cQuad32 (a + 1)) - x (cQuad32 a)) (x (cQuad32 d) - x (cQuad32 b))
            ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) < 0) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad32 i → q ≠ cQuad32 (i + 1) →
          0 < det3 (x (cQuad32 (i + 1)) - x (cQuad32 i)) (x q - x (cQuad32 i))
            ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)))) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad32 i → q ≠ cQuad32 (i + 1) →
          0 < det3 (x (cQuad32 (i + 1)) - x (cQuad32 i)) (x q - x (cQuad32 i))
            ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3))))) ∨
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (x (cQuad32 (a + 1)) - x (cQuad32 a)) (x (cQuad32 d) - x (cQuad32 b))
            ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) ∧
          0 < det3 (x (cQuad32 (a + 1)) - x (cQuad32 a)) (x (cQuad32 d) - x (cQuad32 b))
            ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3)))) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad32 i → q ≠ cQuad32 (i + 1) →
          det3 (x (cQuad32 (i + 1)) - x (cQuad32 i)) (x q - x (cQuad32 i))
            ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) < 0) ∧
       (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad32 i → q ≠ cQuad32 (i + 1) →
          det3 (x (cQuad32 (i + 1)) - x (cQuad32 i)) (x q - x (cQuad32 i))
            ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) < 0)) →
      IsRupert (univ.image x) := by
    intro a b d hba hba1 hda hda1 hdb hz32' hok
    have hz' : DepthSepZ (fun i => ⟪x (cQuad32 i), x 2 - x 3⟫) a b := by
      have hpos : (fun i => ⟪x (cQuad32 i), x 3 - x 2⟫) = z4 (z 0) (z 5) (z 2) (z 6) := by
        ext i; fin_cases i <;> rfl
      have h23 : x 2 - x 3 = -(x 3 - x 2) := by abel
      rw [h23]
      exact ds_neg_of (by rw [hpos]; exact hz32')
    have hcb : cQuad32 b ≠ cQuad32 a := fun h => hba (inj_cQuad32 h)
    have hcb1 : cQuad32 b ≠ cQuad32 (a + 1) := fun h => hba1 (inj_cQuad32 h)
    rcases hok with ⟨hneg, hr1, hr2⟩ | ⟨hpos, hr1, hr2⟩
    · refine mid_tilt_Rupert_g0 F inj_cQuad32 cyc_cQuad32 (p := 3) (J := 2) (v₁ := 6) (v₂ := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hU32 hD32 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and hneg).mono fun ε ⟨h1, h2, _⟩ =>
          Or.inl ⟨h1 a (cQuad32 b) hcb hcb1, h2⟩
      · exact (hr2.and hneg).mono fun ε ⟨h1, _, h2⟩ =>
          Or.inl ⟨h1 a (cQuad32 b) hcb hcb1, h2⟩
    · refine mid_tilt_Rupert_g0 F inj_cQuad32 cyc_cQuad32 (p := 3) (J := 2) (v₁ := 6) (v₂ := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hU32 hD32 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and hpos).mono fun ε ⟨h1, h2, _⟩ =>
          Or.inr ⟨h1 a (cQuad32 b) hcb hcb1, h2⟩
      · exact (hr2.and hpos).mono fun ε ⟨h1, _, h2⟩ =>
          Or.inr ⟨h1 a (cQuad32 b) hcb hcb1, h2⟩
  -- Identical `det3` identities for ALL `v : ℝ³`
  have hd_23_20 : ∀ v : ℝ³, det3 (x 6 - x 3) (x 5 - x 0) v = -det3 (x 5 - x 0) (x 6 - x 3) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_23_32 : ∀ v : ℝ³, det3 (x 0 - x 6) (x 5 - x 3) v = det3 (x 3 - x 5) (x 0 - x 6) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_23_02 : ∀ v : ℝ³, det3 (x 5 - x 0) (x 3 - x 6) v = -det3 (x 5 - x 0) (x 6 - x 3) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_23_10 : ∀ v : ℝ³, det3 (x 3 - x 5) (x 6 - x 0) v = -det3 (x 3 - x 5) (x 0 - x 6) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_23_21 : ∀ v : ℝ³, det3 (x 6 - x 3) (x 0 - x 5) v = det3 (x 5 - x 0) (x 6 - x 3) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_23_31 : ∀ v : ℝ³, det3 (x 0 - x 6) (x 3 - x 5) v = -det3 (x 3 - x 5) (x 0 - x 6) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_02 : ∀ v : ℝ³, det3 (x 5 - x 0) (x 6 - x 2) v = -det3 (x 5 - x 0) (x 2 - x 6) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_20 : ∀ v : ℝ³, det3 (x 6 - x 2) (x 5 - x 0) v = det3 (x 5 - x 0) (x 2 - x 6) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_21 : ∀ v : ℝ³, det3 (x 6 - x 2) (x 0 - x 5) v = -det3 (x 5 - x 0) (x 2 - x 6) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_32 : ∀ v : ℝ³, det3 (x 0 - x 6) (x 5 - x 2) v = det3 (x 2 - x 5) (x 0 - x 6) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_10 : ∀ v : ℝ³, det3 (x 2 - x 5) (x 6 - x 0) v = -det3 (x 2 - x 5) (x 0 - x 6) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_31 : ∀ v : ℝ³, det3 (x 0 - x 6) (x 2 - x 5) v = -det3 (x 2 - x 5) (x 0 - x 6) v := by
    intro v; simp only [det3_expand, PiLp.sub_apply]; ring
  have z01 : (0 + 1 : ZMod 4) = 1 := by decide
  have z11 : (1 + 1 : ZMod 4) = 2 := by decide
  have z21 : (2 + 1 : ZMod 4) = 3 := by decide
  have z31 : (3 + 1 : ZMod 4) = 0 := by decide
  have c23_0 : cQuad23 0 = 0 := rfl
  have c23_1 : cQuad23 1 = 5 := rfl
  have c23_2 : cQuad23 2 = 3 := rfl
  have c23_3 : cQuad23 3 = 6 := rfl
  have c32_0 : cQuad32 0 = 0 := rfl
  have c32_1 : cQuad32 1 = 5 := rfl
  have c32_2 : cQuad32 2 = 2 := rfl
  have c32_3 : cQuad32 3 = 6 := rfl
  rcases hsign23 with ⟨hr23_1, hr23_2⟩ | ⟨hr23_1, hr23_2⟩ <;>
    rcases hsign32 with ⟨hr32_1, hr32_2⟩ | ⟨hr32_1, hr32_2⟩
  · exfalso
    rcases hs12_nz with hs1 | hs2
    · have h23_3 := htend_ge0 (hr23_1.mono fun _ h => h 0 3 (by decide) (by decide))
      have h23_6 := htend_ge0 (hr23_1.mono fun _ h => h 0 6 (by decide) (by decide))
      have h32_2 := htend_ge0_neg (by
        rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 0 2 (by decide) (by decide))
      have h32_6 := htend_ge0_neg (by
        rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 0 6 (by decide) (by decide))
      change 0 ≤ det3 (x 5 - x 0) (x 3 - x 0) u at h23_3
      change 0 ≤ det3 (x 5 - x 0) (x 6 - x 0) u at h23_6
      change 0 ≤ det3 (x 5 - x 0) (x 2 - x 0) (-u) at h32_2
      change 0 ≤ det3 (x 5 - x 0) (x 6 - x 0) (-u) at h32_6
      have heq3 : det3 (x 5 - x 0) (x 3 - x 0) u = -det3 (x 5 - x 0) (x 2 - x 0) (-u) := by
        simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
      have heq6 : det3 (x 5 - x 0) (x 6 - x 0) u = -det3 (x 5 - x 0) (x 6 - x 0) (-u) := by
        simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
      have hdiff : det3 (x 5 - x 0) (x 6 - x 3) u =
          det3 (x 5 - x 0) (x 6 - x 0) u - det3 (x 5 - x 0) (x 3 - x 0) u := by
        simp only [det3_expand, PiLp.sub_apply, u]; ring
      apply hs1; change det3 (x 5 - x 0) (x 6 - x 3) u = 0; rw [hdiff]; linarith
    · have h23_0 := htend_ge0 (hr23_1.mono fun _ h => h 1 0 (by decide) (by decide))
      have h23_6 := htend_ge0 (hr23_1.mono fun _ h => h 1 6 (by decide) (by decide))
      have h32_0 := htend_ge0_neg (by
        rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 1 0 (by decide) (by decide))
      have h32_6 := htend_ge0_neg (by
        rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 1 6 (by decide) (by decide))
      change 0 ≤ det3 (x 3 - x 5) (x 0 - x 5) u at h23_0
      change 0 ≤ det3 (x 3 - x 5) (x 6 - x 5) u at h23_6
      change 0 ≤ det3 (x 2 - x 5) (x 0 - x 5) (-u) at h32_0
      change 0 ≤ det3 (x 2 - x 5) (x 6 - x 5) (-u) at h32_6
      have heq0 : det3 (x 3 - x 5) (x 0 - x 5) u = -det3 (x 2 - x 5) (x 0 - x 5) (-u) := by
        simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
      have heq6 : det3 (x 3 - x 5) (x 6 - x 5) u = -det3 (x 2 - x 5) (x 6 - x 5) (-u) := by
        simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
      have hdiff : det3 (x 3 - x 5) (x 0 - x 6) u =
          det3 (x 3 - x 5) (x 0 - x 5) u - det3 (x 3 - x 5) (x 6 - x 5) u := by
        simp only [det3_expand, PiLp.sub_apply, u]; ring
      apply hs2; change det3 (x 3 - x 5) (x 0 - x 6) u = 0; rw [hdiff]; linarith
  · -- `hsign23 > 0`, `hsign32 < 0`
    rcases hs1_ev with ⟨hs1_23_neg, hs1_32_neg⟩ | ⟨hs1_23_pos, hs1_32_pos⟩ <;>
      rcases hs2_ev with ⟨hs2_23_neg, hs2_32_pos⟩ | ⟨hs2_23_pos, hs2_32_neg⟩
    · -- P4 = (0,2), (1,3), (2,1), (3,2)
      rcases quad_cover_P4 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31]; exact hs1_23_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31]; exact hs2_23_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_21]; exact hs1_23_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_32]; exact hs2_23_neg, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_02]; exact hs1_32_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31]; exact hs2_32_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_21]; exact hs1_32_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_32]; exact hs2_32_pos, hr32_1, hr32_2⟩)
    · -- P3 = (0,2), (1,0), (2,1), (3,1)
      rcases quad_cover_P3 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31]; exact hs1_23_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_10]; exact hs2_23_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_21]; exact hs1_23_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_31]; exact hs2_23_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_02]; exact hs1_32_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_10]; exact hs2_32_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_21]; exact hs1_32_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_31]; exact hs2_32_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr32_1, hr32_2⟩)
    · -- P1 = (0,3), (1,3), (2,0), (3,2)
      rcases quad_cover_P1 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_02]; exact hs1_23_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31]; exact hs2_23_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_20]; exact hs1_23_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_32]; exact hs2_23_neg, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31]; exact hs1_32_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31]; exact hs2_32_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_20]; exact hs1_32_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_32]; exact hs2_32_pos, hr32_1, hr32_2⟩)
    · -- P2 = (0,3), (1,0), (2,0), (3,1)
      rcases quad_cover_P2 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_02]; exact hs1_23_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_10]; exact hs2_23_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_20]; exact hs1_23_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_31]; exact hs2_23_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31]; exact hs1_32_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_10]; exact hs2_32_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_20]; exact hs1_32_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_31]; exact hs2_32_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr32_1, hr32_2⟩)
  · -- `hsign23 < 0`, `hsign32 > 0` (reflected orientation)
    rcases hs1_ev with ⟨hs1_23_neg, hs1_32_neg⟩ | ⟨hs1_23_pos, hs1_32_pos⟩ <;>
      rcases hs2_ev with ⟨hs2_23_neg, hs2_32_pos⟩ | ⟨hs2_23_pos, hs2_32_neg⟩
    · -- P2
      rcases quad_cover_P2 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_02]; exact hs1_23_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_10]; exact hs2_23_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_20]; exact hs1_23_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_31]; exact hs2_23_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31]; exact hs1_32_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_10]; exact hs2_32_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_20]; exact hs1_32_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_31]; exact hs2_32_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr32_1, hr32_2⟩)
    · -- P1
      rcases quad_cover_P1 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_02]; exact hs1_23_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31]; exact hs2_23_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_20]; exact hs1_23_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_32]; exact hs2_23_pos, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31]; exact hs1_32_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31]; exact hs2_32_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_20]; exact hs1_32_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_32]; exact hs2_32_neg, hr32_1, hr32_2⟩)
    · -- P3
      rcases quad_cover_P3 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31]; exact hs1_23_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_10]; exact hs2_23_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_21]; exact hs1_23_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_31]; exact hs2_23_neg.mono fun _ h => ⟨neg_pos.mpr h.1, neg_pos.mpr h.2⟩, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_02]; exact hs1_32_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_10]; exact hs2_32_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_21]; exact hs1_32_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_31]; exact hs2_32_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr32_1, hr32_2⟩)
    · -- P4
      rcases quad_cover_P4 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31]; exact hs1_23_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31]; exact hs2_23_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_21]; exact hs1_23_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simp only [c23_0, c23_1, c23_2, c23_3, z01, z11, z21, z31, hd_23_32]; exact hs2_23_pos, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_02]; exact hs1_32_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31]; exact hs2_32_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_21]; exact hs1_32_pos.mono fun _ h => ⟨neg_lt_zero.mpr h.1, neg_lt_zero.mpr h.2⟩, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simp only [c32_0, c32_1, c32_2, c32_3, z01, z11, z21, z31, hd_32_32]; exact hs2_32_neg, hr32_1, hr32_2⟩)
  · exfalso
    rcases hs12_nz with hs1 | hs2
    · have h23_3 := htend_le0 (hr23_1.mono fun _ h => h 0 3 (by decide) (by decide))
      have h23_6 := htend_le0 (hr23_1.mono fun _ h => h 0 6 (by decide) (by decide))
      have h32_2 := htend_le0_neg (by
        rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 0 2 (by decide) (by decide))
      have h32_6 := htend_le0_neg (by
        rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 0 6 (by decide) (by decide))
      change det3 (x 5 - x 0) (x 3 - x 0) u ≤ 0 at h23_3
      change det3 (x 5 - x 0) (x 6 - x 0) u ≤ 0 at h23_6
      change det3 (x 5 - x 0) (x 2 - x 0) (-u) ≤ 0 at h32_2
      change det3 (x 5 - x 0) (x 6 - x 0) (-u) ≤ 0 at h32_6
      have heq3 : det3 (x 5 - x 0) (x 3 - x 0) u = -det3 (x 5 - x 0) (x 2 - x 0) (-u) := by
        simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
      have heq6 : det3 (x 5 - x 0) (x 6 - x 0) u = -det3 (x 5 - x 0) (x 6 - x 0) (-u) := by
        simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
      have hdiff : det3 (x 5 - x 0) (x 6 - x 3) u =
          det3 (x 5 - x 0) (x 6 - x 0) u - det3 (x 5 - x 0) (x 3 - x 0) u := by
        simp only [det3_expand, PiLp.sub_apply, u]; ring
      apply hs1; change det3 (x 5 - x 0) (x 6 - x 3) u = 0; rw [hdiff]; linarith
    · have h23_0 := htend_le0 (hr23_1.mono fun _ h => h 1 0 (by decide) (by decide))
      have h23_6 := htend_le0 (hr23_1.mono fun _ h => h 1 6 (by decide) (by decide))
      have h32_0 := htend_le0_neg (by
        rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 1 0 (by decide) (by decide))
      have h32_6 := htend_le0_neg (by
        rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 1 6 (by decide) (by decide))
      change det3 (x 3 - x 5) (x 0 - x 5) u ≤ 0 at h23_0
      change det3 (x 3 - x 5) (x 6 - x 5) u ≤ 0 at h23_6
      change det3 (x 2 - x 5) (x 0 - x 5) (-u) ≤ 0 at h32_0
      change det3 (x 2 - x 5) (x 6 - x 5) (-u) ≤ 0 at h32_6
      have heq0 : det3 (x 3 - x 5) (x 0 - x 5) u = -det3 (x 2 - x 5) (x 0 - x 5) (-u) := by
        simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
      have heq6 : det3 (x 3 - x 5) (x 6 - x 5) u = -det3 (x 2 - x 5) (x 6 - x 5) (-u) := by
        simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
      have hdiff : det3 (x 3 - x 5) (x 0 - x 6) u =
          det3 (x 3 - x 5) (x 0 - x 5) u - det3 (x 3 - x 5) (x 6 - x 5) u := by
        simp only [det3_expand, PiLp.sub_apply, u]; ring
      apply hs2; change det3 (x 3 - x 5) (x 0 - x 6) u = 0; rw [hdiff]; linarith

private lemma ev_det3_of_eq_zero_pos {a b u d : ℝ³} (h0 : det3 a b u = 0) (hd : 0 < det3 a b d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 a b (u + ε • d) := by
  have heq : ∀ ε : ℝ, det3 a b (u + ε • d) = det3 a b u + ε * det3 a b d := fun ε => by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [heq, h0, zero_add]
  exact mul_pos hε hd

private lemma ev_det3_of_eq_zero_neg {a b u d : ℝ³} (h0 : det3 a b u = 0) (hd : det3 a b d < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), det3 a b (u + ε • d) < 0 := by
  have heq : ∀ ε : ℝ, det3 a b (u + ε • d) = det3 a b u + ε * det3 a b d := fun ε => by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [heq, h0, zero_add]
  exact mul_neg_of_pos_of_neg hε hd

/-- **HT146 Part B (`σ₁ = 0`)**: `isRupert_mid_quad` with `hs1 = 0`, `hs2 ≠ 0`, and
matching nonzero first-order tilt determinants for `l = 1, 2` at views `23` and `32`. -/
theorem isRupert_mid_quad_s1_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE' : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hs1 : det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) = 0)
    (hs2 : det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) ≠ 0)
    (hs1_d :
      (det3 (x 5 - x 0) (x 6 - x 3) ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) < 0 ∧
       det3 (x 5 - x 0) (x 6 - x 3) ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) < 0 ∧
       det3 (x 5 - x 0) (x 2 - x 6) ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) < 0 ∧
       det3 (x 5 - x 0) (x 2 - x 6) ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) < 0) ∨
      (0 < det3 (x 5 - x 0) (x 6 - x 3) ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) ∧
       0 < det3 (x 5 - x 0) (x 6 - x 3) ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) ∧
       0 < det3 (x 5 - x 0) (x 2 - x 6) ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) ∧
       0 < det3 (x 5 - x 0) (x 2 - x 6) ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3))))
    (hpierce : ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • x 0 + a2 • x 2 + a3 • x 3 = m5 • x 5 + m6 • x 6)
    (hdist : ∀ i ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) →
      ⟪x i - x j, x 3 - x 2⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  have hs1_32 : det3 (x 5 - x 0) (x 2 - x 6) (x 2 - x 3) = 0 := by
    have heq : det3 (x 5 - x 0) (x 2 - x 6) (x 2 - x 3) =
        det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [heq, hs1]
  have hs2_32_eq : det3 (x 2 - x 5) (x 0 - x 6) (x 2 - x 3) =
      -det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  refine isRupert_mid_quad_ev F hB' (Or.inl hE') (Or.inr hs2) ?_ ?_ hpierce hdist
  · rcases hs1_d with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨(ev_det3_of_eq_zero_neg hs1 h1).and (ev_det3_of_eq_zero_neg hs1 h2),
        (ev_det3_of_eq_zero_neg hs1_32 h3).and (ev_det3_of_eq_zero_neg hs1_32 h4)⟩
    · exact Or.inr ⟨(ev_det3_of_eq_zero_pos hs1 h1).and (ev_det3_of_eq_zero_pos hs1 h2),
        (ev_det3_of_eq_zero_pos hs1_32 h3).and (ev_det3_of_eq_zero_pos hs1_32 h4)⟩
  · rcases lt_or_gt_of_ne hs2 with hs2_neg | hs2_pos
    · have hs2_32_pos : 0 < det3 (x 2 - x 5) (x 0 - x 6) (x 2 - x 3) := by
        rw [hs2_32_eq]; exact neg_pos.mpr hs2_neg
      exact Or.inl ⟨(ev_det3_sign_of_neg hs2_neg).and (ev_det3_sign_of_neg hs2_neg),
        (ev_det3_sign_of_pos hs2_32_pos).and (ev_det3_sign_of_pos hs2_32_pos)⟩
    · have hs2_32_neg : det3 (x 2 - x 5) (x 0 - x 6) (x 2 - x 3) < 0 := by
        rw [hs2_32_eq]; exact neg_lt_zero.mpr hs2_pos
      exact Or.inr ⟨(ev_det3_sign_of_pos hs2_pos).and (ev_det3_sign_of_pos hs2_pos),
        (ev_det3_sign_of_neg hs2_32_neg).and (ev_det3_sign_of_neg hs2_32_neg)⟩

/-- **HT146 Part B (`σ₂ = 0`)**: `isRupert_mid_quad` with `hs2 = 0`, `hs1 ≠ 0`, and
matching nonzero first-order tilt determinants for `l = 1, 2` at views `23` and `32`. -/
theorem isRupert_mid_quad_s2_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE' : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hs1 : det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) ≠ 0)
    (hs2 : det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) = 0)
    (hs2_d :
      (det3 (x 3 - x 5) (x 0 - x 6) ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) < 0 ∧
       det3 (x 3 - x 5) (x 0 - x 6) ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) < 0 ∧
       0 < det3 (x 2 - x 5) (x 0 - x 6) ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) ∧
       0 < det3 (x 2 - x 5) (x 0 - x 6) ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) ∨
      (0 < det3 (x 3 - x 5) (x 0 - x 6) ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) ∧
       0 < det3 (x 3 - x 5) (x 0 - x 6) ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) ∧
       det3 (x 2 - x 5) (x 0 - x 6) ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) < 0 ∧
       det3 (x 2 - x 5) (x 0 - x 6) ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) < 0))
    (hpierce : ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • x 0 + a2 • x 2 + a3 • x 3 = m5 • x 5 + m6 • x 6)
    (hdist : ∀ i ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) →
      ⟪x i - x j, x 3 - x 2⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  have hs2_32 : det3 (x 2 - x 5) (x 0 - x 6) (x 2 - x 3) = 0 := by
    have heq : det3 (x 2 - x 5) (x 0 - x 6) (x 2 - x 3) =
        -det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [heq, hs2, neg_zero]
  have hs1_32_eq : det3 (x 5 - x 0) (x 2 - x 6) (x 2 - x 3) =
      det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  refine isRupert_mid_quad_ev F hB' (Or.inl hE') (Or.inl hs1) ?_ ?_ hpierce hdist
  · rcases lt_or_gt_of_ne hs1 with hs1_neg | hs1_pos
    · have hs1_32_neg : det3 (x 5 - x 0) (x 2 - x 6) (x 2 - x 3) < 0 := by
        rw [hs1_32_eq]; exact hs1_neg
      exact Or.inl ⟨(ev_det3_sign_of_neg hs1_neg).and (ev_det3_sign_of_neg hs1_neg),
        (ev_det3_sign_of_neg hs1_32_neg).and (ev_det3_sign_of_neg hs1_32_neg)⟩
    · have hs1_32_pos : 0 < det3 (x 5 - x 0) (x 2 - x 6) (x 2 - x 3) := by
        rw [hs1_32_eq]; exact hs1_pos
      exact Or.inr ⟨(ev_det3_sign_of_pos hs1_pos).and (ev_det3_sign_of_pos hs1_pos),
        (ev_det3_sign_of_pos hs1_32_pos).and (ev_det3_sign_of_pos hs1_32_pos)⟩
  · rcases hs2_d with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨(ev_det3_of_eq_zero_neg hs2 h1).and (ev_det3_of_eq_zero_neg hs2 h2),
        (ev_det3_of_eq_zero_pos hs2_32 h3).and (ev_det3_of_eq_zero_pos hs2_32 h4)⟩
    · exact Or.inr ⟨(ev_det3_of_eq_zero_pos hs2 h1).and (ev_det3_of_eq_zero_pos hs2 h2),
        (ev_det3_of_eq_zero_neg hs2_32 h3).and (ev_det3_of_eq_zero_neg hs2_32 h4)⟩

/-- **HT146 Part C (`g = 0`)**: `isRupert_mid_quad` with `⟪F.N 4, x 3 - x 2⟫ = 0` (`g = 0`),
with facet `E` strictly up along the `23` tilt and strictly down along the `32` tilt for `l = 1, 2`. -/
theorem isRupert_mid_quad_g0 {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (hE23_1 : 0 < ⟪F.N 4, (1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)⟫)
    (hE23_2 : 0 < ⟪F.N 4, (2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)⟫)
    (hE32_1 : ⟪F.N 4, (1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)⟫ < 0)
    (hE32_2 : ⟪F.N 4, (2 : ℝ) • (x 6 - x 3) + (x 5 - x 3)⟫ < 0)
    (hs1 : det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) ≠ 0)
    (hs2 : det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) ≠ 0)
    (hpierce : ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • x 0 + a2 • x 2 + a3 • x 3 = m5 • x 5 + m6 • x 6)
    (hdist : ∀ i ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) →
      ⟪x i - x j, x 3 - x 2⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  have hs1_32_eq : det3 (x 5 - x 0) (x 2 - x 6) (x 2 - x 3) =
      det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hs2_32_eq : det3 (x 2 - x 5) (x 0 - x 6) (x 2 - x 3) =
      -det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  refine isRupert_mid_quad_ev F hB' (Or.inr ⟨hE0, hE23_1, hE23_2, hE32_1, hE32_2⟩)
    (Or.inl hs1) ?_ ?_ hpierce hdist
  · rcases lt_or_gt_of_ne hs1 with hs1_neg | hs1_pos
    · have hs1_32_neg : det3 (x 5 - x 0) (x 2 - x 6) (x 2 - x 3) < 0 := by
        rw [hs1_32_eq]; exact hs1_neg
      exact Or.inl ⟨(ev_det3_sign_of_neg hs1_neg).and (ev_det3_sign_of_neg hs1_neg),
        (ev_det3_sign_of_neg hs1_32_neg).and (ev_det3_sign_of_neg hs1_32_neg)⟩
    · have hs1_32_pos : 0 < det3 (x 5 - x 0) (x 2 - x 6) (x 2 - x 3) := by
        rw [hs1_32_eq]; exact hs1_pos
      exact Or.inr ⟨(ev_det3_sign_of_pos hs1_pos).and (ev_det3_sign_of_pos hs1_pos),
        (ev_det3_sign_of_pos hs1_32_pos).and (ev_det3_sign_of_pos hs1_32_pos)⟩
  · rcases lt_or_gt_of_ne hs2 with hs2_neg | hs2_pos
    · have hs2_32_pos : 0 < det3 (x 2 - x 5) (x 0 - x 6) (x 2 - x 3) := by
        rw [hs2_32_eq]; exact neg_pos.mpr hs2_neg
      exact Or.inl ⟨(ev_det3_sign_of_neg hs2_neg).and (ev_det3_sign_of_neg hs2_neg),
        (ev_det3_sign_of_pos hs2_32_pos).and (ev_det3_sign_of_pos hs2_32_pos)⟩
    · have hs2_32_neg : det3 (x 2 - x 5) (x 0 - x 6) (x 2 - x 3) < 0 := by
        rw [hs2_32_eq]; exact neg_lt_zero.mpr hs2_pos
      exact Or.inr ⟨(ev_det3_sign_of_pos hs2_pos).and (ev_det3_sign_of_pos hs2_pos),
        (ev_det3_sign_of_neg hs2_32_neg).and (ev_det3_sign_of_neg hs2_32_neg)⟩

end Minimality.MidQuad2

#print axioms Minimality.MidQuad2.pierce_of_facts
#print axioms Minimality.MidQuad2.pierce_affine_of_det
#print axioms Minimality.MidQuad2.hpierce_of_facts
#print axioms Minimality.MidQuad2.isRupert_mid_quad_ev
#print axioms Minimality.MidQuad2.isRupert_mid_quad_s1_zero
#print axioms Minimality.MidQuad2.isRupert_mid_quad_s2_zero
#print axioms Minimality.MidQuad2.isRupert_mid_quad_g0
