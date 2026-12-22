module

public import Minimality.OpenSeven

@[expose] public section

/-!
# S522: band theorem with ties (hs1 = 0, hs2 = 0 allowed)
-/

namespace Minimality.TailBandTies

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.Frame Minimality.T24 Minimality.T24.TailCerts
  Minimality.T24.SAT Minimality.T24.ResidueRows Minimality.TailSplit Minimality.T24.Corner
  Minimality.TailLam2Split

private lemma not_pierce_sep_band {x : Fin 7 → ℝ³} {u : ℝ³}
    (hpierce : ∃ a0 a3 a6 m2 m4 : ℝ, 0 < a0 ∧ 0 < a3 ∧ 0 < a6 ∧ 0 < m2 ∧ 0 < m4 ∧
      a0 + a3 + a6 = 1 ∧ m2 + m4 = 1 ∧
      a0 • x 0 + a3 • x 3 + a6 • x 6 = m2 • x 2 + m4 • x 4) :
    ¬ ((⟪x 0, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 6, u⟫ < ⟪x 2, u⟫ ∧
        ⟪x 0, u⟫ < ⟪x 4, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 4, u⟫ ∧ ⟪x 6, u⟫ < ⟪x 4, u⟫) ∨
       (⟪x 2, u⟫ < ⟪x 0, u⟫ ∧ ⟪x 2, u⟫ < ⟪x 3, u⟫ ∧ ⟪x 2, u⟫ < ⟪x 6, u⟫ ∧
        ⟪x 4, u⟫ < ⟪x 0, u⟫ ∧ ⟪x 4, u⟫ < ⟪x 3, u⟫ ∧ ⟪x 4, u⟫ < ⟪x 6, u⟫)) := by
  let x' : Fin 7 → ℝ³ := fun i =>
    if i = 0 then x 0
    else if i = 2 then x 3
    else if i = 3 then x 6
    else if i = 5 then x 2
    else if i = 6 then x 4
    else 0
  have hp' : ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • x' 0 + a2 • x' 2 + a3 • x' 3 = m5 • x' 5 + m6 • x' 6 := by
    simpa [x'] using hpierce
  simpa [x'] using not_pierce_sep (u := u) hp'

private lemma band_tilt_Rupert {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD T24.SAT.s0x_S24 c U Dn) {p J v₁ v₂ : Fin 7} (hpJ : p ≠ J)
    (hp₁ : p ∈ T24.SAT.s0x_S24 7) (hp₂ : p ∈ T24.SAT.s0x_S24 8)
    (hJ₁ : J ∈ T24.SAT.s0x_S24 7) (hJ₂ : J ∈ T24.SAT.s0x_S24 8)
    (hv₁ : v₁ ∈ T24.SAT.s0x_S24 8) (hv₁' : v₁ ∉ T24.SAT.s0x_S24 7) (hv₂' : v₂ ∉ T24.SAT.s0x_S24 8)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, x J - x p⟫)
    (hD : ∀ t ∈ Dn, t ≠ 7 → t ≠ 8 → ⟪F.N t, x J - x p⟫ < 0)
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
  have hcell : ∀ l : ℝ, 0 < l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn ((x J - x p) + ε • (l • (x v₁ - x p) + (x v₂ - x p))) := by
    intro l hl
    refine ev_cellAt_tilt F (fun t ht => Or.inl (hU t ht)) (fun t ht => ?_)
    by_cases h7 : t = 7
    · subst h7
      refine Or.inr ⟨?_, evTilt_back₁ F hp₁ hv₁' v₂ hl⟩
      rw [F.inner_sub, F.zero _ _ hJ₁, F.zero _ _ hp₁, sub_zero]
    · by_cases h8 : t = 8
      · subst h8
        refine Or.inr ⟨?_, evTilt_back₂ F hp₂ v₁ hv₂' hl.le⟩
        rw [F.inner_sub, F.zero _ _ hJ₂, F.zero _ _ hp₂, sub_zero]
      · exact Or.inl (hD t ht h7 h8)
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
    exact mid_tilt_Rupert_aux F hc hcyc (hcell 1 zero_lt_one) hpp1_ev hz hW1
  · rw [hl2] at hW
    have hW2 : ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), x J - x p⟫ ≠ 0 ∨
        ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), (2 : ℝ) • (x v₁ - x p) + (x v₂ - x p)⟫ ≠ 0 := by
      simpa using hW
    exact mid_tilt_Rupert_aux F hc hcyc (hcell 2 (by norm_num)) hpp2_ev hz hW2

private lemma band_rim_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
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

/-! ### Band quantities and identities (S1) -/

/-- `hs1`. -/
noncomputable def b1 (x : Fin 7 → ℝ³) : ℝ := det3 (x 2 - x 0) (x 4 - x 6) (x 6 - x 3)
/-- `hs2`. -/
noncomputable def b2 (x : Fin 7 → ℝ³) : ℝ := det3 (x 6 - x 2) (x 0 - x 4) (x 6 - x 3)
/-- `o5x = det3 (x4-x2, x6-x2, x0-x2)`. -/
noncomputable def o5 (x : Fin 7 → ℝ³) : ℝ := det3 (x 4 - x 2) (x 6 - x 2) (x 0 - x 2)
/-- `o3x = det3 (x4-x2, x0-x2, x3-x2)`. -/
noncomputable def o3 (x : Fin 7 → ℝ³) : ℝ := det3 (x 4 - x 2) (x 0 - x 2) (x 3 - x 2)

section ident
variable (x : Fin 7 → ℝ³)

theorem I1 : det3 (x 2 - x 0) (x 4 - x 6) (x 2 - x 3) = o5 x + b1 x := by
  simp only [det3_expand, PiLp.sub_apply, o5, b1]; ring
theorem I2 : det3 (x 2 - x 0) (x 4 - x 6) (x 4 - x 3) = b1 x := by
  simp only [det3_expand, PiLp.sub_apply, b1]; ring
theorem I3 : det3 (x 2 - x 0) (x 4 - x 3) (x 4 - x 6) = -b1 x := by
  simp only [det3_expand, PiLp.sub_apply, b1]; ring
theorem I4 : det3 (x 2 - x 0) (x 4 - x 3) (x 2 - x 6) = -(o3 x + b1 x) := by
  simp only [det3_expand, PiLp.sub_apply, o3, b1]; ring
theorem J1 : det3 (x 6 - x 2) (x 0 - x 4) (x 4 - x 3) = o5 x + b2 x := by
  simp only [det3_expand, PiLp.sub_apply, o5, b2]; ring
theorem J2 : det3 (x 6 - x 2) (x 0 - x 4) (x 2 - x 3) = b2 x := by
  simp only [det3_expand, PiLp.sub_apply, b2]; ring
theorem J3 : det3 (x 3 - x 2) (x 0 - x 4) (x 4 - x 6) = -(b2 x + o3 x) := by
  simp only [det3_expand, PiLp.sub_apply, o3, b2]; ring
theorem J4 : det3 (x 3 - x 2) (x 0 - x 4) (x 2 - x 6) = -b2 x := by
  simp only [det3_expand, PiLp.sub_apply, b2]; ring

-- general rewriting rules (valid for every third argument)
end ident

/-! ### frame to coordinates: signs of `o5x`, `o3x` against `R36x` -/

theorem det_mulVec3 (E : Matrix (Fin 3) (Fin 3) ℝ) (p q r : Fin 3 → ℝ) :
    (Matrix.of ![E.mulVec p, E.mulVec q, E.mulVec r]).det = E.det * (Matrix.of ![p, q, r]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem det3_eq_matrix (a b c : ℝ³) :
    det3 a b c = (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det := by
  simp only [det3_expand, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem det3_frame {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b c d : Fin 7) :
    det3 (x a - x b) (x c - x b) (x d - x b) =
      (frameE x 1 0 2 6).det *
        (Matrix.of ![frameY x 1 0 2 6 a - frameY x 1 0 2 6 b,
          frameY x 1 0 2 6 c - frameY x 1 0 2 6 b,
          frameY x 1 0 2 6 d - frameY x 1 0 2 6 b]).det := by
  have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
  have hmul : ∀ i, (frameE x 1 0 2 6).mulVec (frameY x 1 0 2 6 i) = (x i - x 1).ofLp := by
    intro i
    unfold frameY
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hd : ∀ i j, (x i - x j).ofLp =
      (frameE x 1 0 2 6).mulVec (frameY x 1 0 2 6 i - frameY x 1 0 2 6 j) := by
    intro i j
    rw [Matrix.mulVec_sub, hmul, hmul]
    ext k; simp
  rw [det3_eq_matrix, hd a b, hd c b, hd d b, det_mulVec3]

/-! ### eventual signs (S3) -/

theorem ev_lin_neg {h m : ℝ} (H : h < 0 ∨ (h = 0 ∧ m < 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), h + ε * m < 0 := by
  rcases H with H | ⟨h0, H⟩
  · have hc : Continuous (fun ε : ℝ => h + ε * m) := by fun_prop
    have ht : Filter.Tendsto (fun ε : ℝ => h + ε * m) (𝓝[>] (0 : ℝ)) (𝓝 h) := by
      simpa using (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact ht.eventually (Iio_mem_nhds H)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [h0, zero_add]; exact mul_neg_of_pos_of_neg hε H

theorem ev_lin_pos {h m : ℝ} (H : 0 < h ∨ (h = 0 ∧ 0 < m)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < h + ε * m := by
  rcases H with H | ⟨h0, H⟩
  · have hc : Continuous (fun ε : ℝ => h + ε * m) := by fun_prop
    have ht : Filter.Tendsto (fun ε : ℝ => h + ε * m) (𝓝[>] (0 : ℝ)) (𝓝 h) := by
      simpa using (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact ht.eventually (Ioi_mem_nhds H)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [h0, zero_add]; exact mul_pos hε H

section facts
variable (x : Fin 7 → ℝ³)

end facts

end Minimality.TailBandTies
