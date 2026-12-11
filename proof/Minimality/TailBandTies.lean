module

public import Minimality.TailBand
public import Minimality.OpenSeven

@[expose] public section

/-!
# S522: band theorem with ties (hs1 = 0, hs2 = 0 allowed)
-/

namespace Minimality.TailBandTies

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.Frame Minimality.T24 Minimality.T24.TailCerts
  Minimality.T24.SAT Minimality.UnionQuad Minimality.T24.ResidueRows Minimality.TailSplit
  Minimality.TailBand Minimality.T24.Corner Minimality.TailLam2Split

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



def RimPos (x : Fin 7 → ℝ³) (c : ZMod 4 → Fin 7) (v : ℝ³) : Prop :=
  ∀ i q, q ≠ c i → q ≠ c (i + 1) → 0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) v
def RimNeg (x : Fin 7 → ℝ³) (c : ZMod 4 → Fin 7) (v : ℝ³) : Prop :=
  ∀ i q, q ≠ c i → q ≠ c (i + 1) → det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) v < 0
noncomputable def Phi36 (x : Fin 7 → ℝ³) (a b d : ZMod 4) (v : ℝ³) : ℝ :=
  det3 (x (cBand36 (a + 1)) - x (cBand36 a)) (x (cBand36 d) - x (cBand36 b)) v
noncomputable def Phi63 (x : Fin 7 → ℝ³) (a b d : ZMod 4) (v : ℝ³) : ℝ :=
  det3 (x (cBand63 (a + 1)) - x (cBand63 a)) (x (cBand63 d) - x (cBand63 b)) v
noncomputable def tilt36 (x : Fin 7 → ℝ³) (l ε : ℝ) : ℝ³ := (x 6 - x 3) + ε • (l • (x 4 - x 3) + (x 2 - x 3))
noncomputable def tilt63 (x : Fin 7 → ℝ³) (l ε : ℝ) : ℝ³ := (x 3 - x 6) + ε • (l • (x 4 - x 6) + (x 2 - x 6))


/-! ### Band quantities and identities (S1) -/

/-- `hs1`. -/
noncomputable def b1 (x : Fin 7 → ℝ³) : ℝ := det3 (x 2 - x 0) (x 4 - x 6) (x 6 - x 3)
/-- `hs2`. -/
noncomputable def b2 (x : Fin 7 → ℝ³) : ℝ := det3 (x 6 - x 2) (x 0 - x 4) (x 6 - x 3)
/-- `o5x = det3 (x4-x2, x6-x2, x0-x2)`. -/
noncomputable def o5 (x : Fin 7 → ℝ³) : ℝ := det3 (x 4 - x 2) (x 6 - x 2) (x 0 - x 2)
/-- `o3x = det3 (x4-x2, x0-x2, x3-x2)`. -/
noncomputable def o3 (x : Fin 7 → ℝ³) : ℝ := det3 (x 4 - x 2) (x 0 - x 2) (x 3 - x 2)
/-- `R36x = det3 (x2-x0, x6-x0, x6-x3)`. -/
noncomputable def R36 (x : Fin 7 → ℝ³) : ℝ := det3 (x 2 - x 0) (x 6 - x 0) (x 6 - x 3)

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
theorem Rid : det3 (x 2 - x 0) (x 6 - x 0) (x 6 - x 3) = det3 (x 3 - x 0) (x 6 - x 0) (x 2 - x 0) := by
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem tA36 (l ε : ℝ) :
    det3 (x 2 - x 0) (x 4 - x 6) ((x 6 - x 3) + ε • (l • (x 4 - x 3) + (x 2 - x 3))) =
      b1 x + ε * (l * b1 x + (o5 x + b1 x)) := by
  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, o5, b1]; ring
theorem tB36 (l ε : ℝ) :
    det3 (x 6 - x 2) (x 0 - x 4) ((x 6 - x 3) + ε • (l • (x 4 - x 3) + (x 2 - x 3))) =
      b2 x + ε * (l * (o5 x + b2 x) + b2 x) := by
  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, o5, b2]; ring
theorem tA63 (l ε : ℝ) :
    det3 (x 2 - x 0) (x 4 - x 3) ((x 3 - x 6) + ε • (l • (x 4 - x 6) + (x 2 - x 6))) =
      -b1 x - ε * (l * b1 x + (o3 x + b1 x)) := by
  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, o3, b1]; ring
theorem tB63 (l ε : ℝ) :
    det3 (x 3 - x 2) (x 0 - x 4) ((x 3 - x 6) + ε • (l • (x 4 - x 6) + (x 2 - x 6))) =
      -b2 x - ε * (l * (b2 x + o3 x) + b2 x) := by
  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, o3, b2]; ring

theorem R63 : det3 (x 2 - x 0) (x 3 - x 0) (x 3 - x 6) = -R36 x := by
  simp only [det3_expand, PiLp.sub_apply, R36]; ring

-- general rewriting rules (valid for every third argument)
theorem r36a (v : ℝ³) : det3 (x 4 - x 6) (x 0 - x 2) v = det3 (x 2 - x 0) (x 4 - x 6) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
theorem r36b (v : ℝ³) : det3 (x 2 - x 0) (x 6 - x 4) v = -det3 (x 2 - x 0) (x 4 - x 6) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
theorem r36c (v : ℝ³) : det3 (x 4 - x 6) (x 2 - x 0) v = -det3 (x 2 - x 0) (x 4 - x 6) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
theorem r36d (v : ℝ³) : det3 (x 0 - x 4) (x 2 - x 6) v = det3 (x 6 - x 2) (x 0 - x 4) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
theorem r36e (v : ℝ³) : det3 (x 6 - x 2) (x 4 - x 0) v = -det3 (x 6 - x 2) (x 0 - x 4) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
theorem r36f (v : ℝ³) : det3 (x 0 - x 4) (x 6 - x 2) v = -det3 (x 6 - x 2) (x 0 - x 4) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
theorem r63a (v : ℝ³) : det3 (x 2 - x 0) (x 3 - x 4) v = -det3 (x 2 - x 0) (x 4 - x 3) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
theorem r63b (v : ℝ³) : det3 (x 3 - x 2) (x 4 - x 0) v = -det3 (x 3 - x 2) (x 0 - x 4) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
theorem r63c (v : ℝ³) : det3 (x 4 - x 3) (x 0 - x 2) v = det3 (x 2 - x 0) (x 4 - x 3) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
theorem r63d (v : ℝ³) : det3 (x 4 - x 3) (x 2 - x 0) v = -det3 (x 2 - x 0) (x 4 - x 3) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
theorem r63e (v : ℝ³) : det3 (x 0 - x 4) (x 2 - x 3) v = det3 (x 3 - x 2) (x 0 - x 4) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
theorem r63f (v : ℝ³) : det3 (x 0 - x 4) (x 3 - x 2) v = -det3 (x 3 - x 2) (x 0 - x 4) v := by
  simp only [det3_expand, PiLp.sub_apply]; ring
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

theorem band_xsigns {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (ho1 : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0]).det < 0)
    (ho3 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det)
    (ho5 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2]).det) :
    R36 x * o5 x < 0 ∧ R36 x * o3 x < 0 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have e1 := det3_frame hE 3 0 6 2
  have e5 := det3_frame hE 4 2 6 0
  have e3 := det3_frame hE 4 2 0 3
  have h1 : R36 x = _ := (Rid x).trans e1
  have h5 : o5 x = _ := e5
  have h3 : o3 x = _ := e3
  have hD : 0 < (frameE x 1 0 2 6).det ^ 2 := by positivity
  rw [h1, h5, h3]
  constructor <;> nlinarith [mul_pos hD (mul_pos (neg_pos.2 ho1) ho5), mul_pos hD (mul_pos (neg_pos.2 ho1) ho3)]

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

theorem sign_split (h o : ℝ) (ho : o ≠ 0) :
    (h < 0 ∨ (h = 0 ∧ o < 0)) ∨ (0 < h ∨ (h = 0 ∧ 0 < o)) := by
  rcases lt_trichotomy h 0 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_or_gt_of_ne ho with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inr (Or.inl h1)

section facts
variable (x : Fin 7 → ℝ³)

theorem f36A_neg (h : b1 x < 0 ∨ (b1 x = 0 ∧ o5 x < 0)) (l : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      det3 (x 2 - x 0) (x 4 - x 6) ((x 6 - x 3) + ε • (l • (x 4 - x 3) + (x 2 - x 3))) < 0 := by
  have := ev_lin_neg (h := b1 x) (m := l * b1 x + (o5 x + b1 x)) (by
    rcases h with h | ⟨h0, h5⟩
    · exact Or.inl h
    · exact Or.inr ⟨h0, by rw [h0]; linarith⟩)
  exact this.mono fun ε hε => by rw [tA36]; exact hε

theorem f36A_pos (h : 0 < b1 x ∨ (b1 x = 0 ∧ 0 < o5 x)) (l : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < det3 (x 2 - x 0) (x 4 - x 6) ((x 6 - x 3) + ε • (l • (x 4 - x 3) + (x 2 - x 3))) := by
  have := ev_lin_pos (h := b1 x) (m := l * b1 x + (o5 x + b1 x)) (by
    rcases h with h | ⟨h0, h5⟩
    · exact Or.inl h
    · exact Or.inr ⟨h0, by rw [h0]; linarith⟩)
  exact this.mono fun ε hε => by rw [tA36]; exact hε

theorem f36B_neg (h : b2 x < 0 ∨ (b2 x = 0 ∧ o5 x < 0)) (l : ℝ) (hl : 0 < l) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      det3 (x 6 - x 2) (x 0 - x 4) ((x 6 - x 3) + ε • (l • (x 4 - x 3) + (x 2 - x 3))) < 0 := by
  have := ev_lin_neg (h := b2 x) (m := l * (o5 x + b2 x) + b2 x) (by
    rcases h with h | ⟨h0, h5⟩
    · exact Or.inl h
    · exact Or.inr ⟨h0, by rw [h0]; nlinarith⟩)
  exact this.mono fun ε hε => by rw [tB36]; exact hε

theorem f36B_pos (h : 0 < b2 x ∨ (b2 x = 0 ∧ 0 < o5 x)) (l : ℝ) (hl : 0 < l) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < det3 (x 6 - x 2) (x 0 - x 4) ((x 6 - x 3) + ε • (l • (x 4 - x 3) + (x 2 - x 3))) := by
  have := ev_lin_pos (h := b2 x) (m := l * (o5 x + b2 x) + b2 x) (by
    rcases h with h | ⟨h0, h5⟩
    · exact Or.inl h
    · exact Or.inr ⟨h0, by rw [h0]; nlinarith⟩)
  exact this.mono fun ε hε => by rw [tB36]; exact hε

theorem f63A_hn (hp : 0 < o5 x * o3 x) (h : b1 x < 0 ∨ (b1 x = 0 ∧ o5 x < 0)) (l : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < det3 (x 2 - x 0) (x 4 - x 3) ((x 3 - x 6) + ε • (l • (x 4 - x 6) + (x 2 - x 6))) := by
  have := ev_lin_neg (h := b1 x) (m := l * b1 x + (o3 x + b1 x)) (by
    rcases h with h | ⟨h0, h5⟩
    · exact Or.inl h
    · have h3 : o3 x < 0 := by
        by_contra hc; push Not at hc; nlinarith
      exact Or.inr ⟨h0, by rw [h0]; linarith⟩)
  exact this.mono fun ε hε => by rw [tA63]; linarith

theorem f63A_hp (hp : 0 < o5 x * o3 x) (h : 0 < b1 x ∨ (b1 x = 0 ∧ 0 < o5 x)) (l : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      det3 (x 2 - x 0) (x 4 - x 3) ((x 3 - x 6) + ε • (l • (x 4 - x 6) + (x 2 - x 6))) < 0 := by
  have := ev_lin_pos (h := b1 x) (m := l * b1 x + (o3 x + b1 x)) (by
    rcases h with h | ⟨h0, h5⟩
    · exact Or.inl h
    · have h3 : 0 < o3 x := by
        by_contra hc; push Not at hc; nlinarith
      exact Or.inr ⟨h0, by rw [h0]; linarith⟩)
  exact this.mono fun ε hε => by rw [tA63]; linarith

theorem f63B_hn (hp : 0 < o5 x * o3 x) (h : b2 x < 0 ∨ (b2 x = 0 ∧ o5 x < 0)) (l : ℝ) (hl : 0 < l) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < det3 (x 3 - x 2) (x 0 - x 4) ((x 3 - x 6) + ε • (l • (x 4 - x 6) + (x 2 - x 6))) := by
  have := ev_lin_neg (h := b2 x) (m := l * (b2 x + o3 x) + b2 x) (by
    rcases h with h | ⟨h0, h5⟩
    · exact Or.inl h
    · have h3 : o3 x < 0 := by
        by_contra hc; push Not at hc; nlinarith
      exact Or.inr ⟨h0, by rw [h0]; nlinarith⟩)
  exact this.mono fun ε hε => by rw [tB63]; linarith

theorem f63B_hp (hp : 0 < o5 x * o3 x) (h : 0 < b2 x ∨ (b2 x = 0 ∧ 0 < o5 x)) (l : ℝ) (hl : 0 < l) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      det3 (x 3 - x 2) (x 0 - x 4) ((x 3 - x 6) + ε • (l • (x 4 - x 6) + (x 2 - x 6))) < 0 := by
  have := ev_lin_pos (h := b2 x) (m := l * (b2 x + o3 x) + b2 x) (by
    rcases h with h | ⟨h0, h5⟩
    · exact Or.inl h
    · have h3 : 0 < o3 x := by
        by_contra hc; push Not at hc; nlinarith
      exact Or.inr ⟨h0, by rw [h0]; nlinarith⟩)
  exact this.mono fun ε hε => by rw [tB63]; linarith

end facts

set_option maxHeartbeats 1200000 in
/-- **HT147 (1) Band theorem (`isRupert_band`)**: in the band (`hA : 0 < ⟪F.N 0, x 6 - x 3⟫`
and `hC : ⟪F.N 2, x 6 - x 3⟫ < 0`), `hs1 ≠ 0`, `hs2 ≠ 0`, the 5 piercing determinant signs
`[x 2, x 4]` meeting `[x 0, x 3, x 6]`, and distinct depths at `u = x 6 - x 3` imply `IsRupert`. -/
theorem isRupert_band_hs' {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hA : 0 < ⟪F.N 0, x 6 - x 3⟫)
    (hC : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (ho1 : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0]).det < 0)
    (ho2 : 0 < (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det)
    (ho3 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det)
    (ho4 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2]).det)
    (ho5 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2]).det)
    (hdist : ∀ i ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)),
      ∀ j ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 3 ∧ j = 6)) → (¬ (i = 6 ∧ j = 3)) →
      ⟪x i - x j, x 6 - x 3⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  have hpierce := band_hpierce_of_det' F ho1 ho2 ho3 ho4 ho5
  let u : ℝ³ := x 6 - x 3
  obtain ⟨hRo5, hRo3⟩ := band_xsigns F ho1 ho3 ho5
  have hRne : R36 x ≠ 0 := by
    intro h0; rw [h0] at hRo5; simp at hRo5
  have hR : det3 (x 2 - x 0) (x 6 - x 0) u ≠ 0 := hRne
  have ho5ne : o5 x ≠ 0 := by
    intro h0; rw [h0] at hRo5; simp at hRo5
  have hp : 0 < o5 x * o3 x := by
    have hR2 : 0 < R36 x ^ 2 := by positivity
    by_contra hn; push Not at hn
    nlinarith [mul_pos_of_neg_of_neg hRo5 hRo3, mul_nonpos_of_nonneg_of_nonpos hR2.le hn]
  have hE1 := sign_split (b1 x) (o5 x) ho5ne
  have hE2 := sign_split (b2 x) (o5 x) ho5ne
  let z : Fin 7 → ℝ := fun i => ⟪x i, u⟫
  have hne : ∀ i ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)),
      ∀ j ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 3 ∧ j = 6)) → (¬ (i = 6 ∧ j = 3)) → z i ≠ z j := by
    intro i hi j hj hij h36 h63 heq
    apply hdist i hi j hj hij h36 h63
    rw [inner_sub_left]; exact sub_eq_zero.mpr heq
  have hz36 : z 3 < z 6 := by
    have h0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h =>
        absurd (EdgeViewLink.inj_of_fac24 F (a₁ := 6) (a₂ := 3) h) (by decide))))
    dsimp [z, u]; rw [inner_sub_left] at h0; linarith
  have hU36 : ∀ t ∈ UBand36, 0 < ⟪F.N t, x 6 - x 3⟫ := by
    intro t ht; fin_cases t <;> simp [UBand36] at ht <;> dsimp
    · exact hA
    · rw [F.inner_sub, F.zero 1 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 1 3 (by decide))
    · rw [F.inner_sub, F.zero 4 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 4 3 (by decide))
    · rw [F.inner_sub, F.zero 5 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 5 3 (by decide))
  have hD36 : ∀ t ∈ DnBand36, t ≠ 7 → t ≠ 8 → ⟪F.N t, x 6 - x 3⟫ < 0 := by
    intro t ht h7 h8; fin_cases t <;> simp [DnBand36] at ht <;> dsimp
    · exact hC
    · rw [F.inner_sub, F.zero 3 3 (by decide), sub_zero]; exact F.neg 3 6 (by decide)
    · rw [F.inner_sub, F.zero 6 3 (by decide), sub_zero]; exact F.neg 6 6 (by decide)
    · exact absurd rfl h7
    · exact absurd rfl h8
  have hU63 : ∀ t ∈ UBand63, 0 < ⟪F.N t, x 3 - x 6⟫ := by
    intro t ht; fin_cases t <;> simp [UBand63] at ht <;> dsimp
    · have heq : ⟪F.N 2, x 3 - x 6⟫ = -⟪F.N 2, x 6 - x 3⟫ := by rw [← inner_neg_right]; simp
      rw [heq]; exact neg_pos.mpr hC
    · rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 3 6 (by decide))
    · rw [F.inner_sub, F.zero 6 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 6 6 (by decide))
  have hD63 : ∀ t ∈ DnBand63, t ≠ 7 → t ≠ 8 → ⟪F.N t, x 3 - x 6⟫ < 0 := by
    intro t ht h7 h8; fin_cases t <;> simp [DnBand63] at ht <;> dsimp
    · have heq : ⟪F.N 0, x 3 - x 6⟫ = -⟪F.N 0, x 6 - x 3⟫ := by rw [← inner_neg_right]; simp
      rw [heq]; exact neg_lt_zero.mpr hA
    · rw [F.inner_sub, F.zero 1 6 (by decide), sub_zero]; exact F.neg 1 3 (by decide)
    · rw [F.inner_sub, F.zero 4 6 (by decide), sub_zero]; exact F.neg 4 3 (by decide)
    · rw [F.inner_sub, F.zero 5 6 (by decide), sub_zero]; exact F.neg 5 3 (by decide)
    · exact absurd rfl h7
    · exact absurd rfl h8
  have hcell36 : ∀ l : ℝ, 0 < l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F UBand36 DnBand36 ((x 6 - x 3) + ε • (l • (x 4 - x 3) + (x 2 - x 3))) := by
    intro l hl
    refine ev_cellAt_tilt F (fun t ht => Or.inl (hU36 t ht)) (fun t ht => ?_)
    by_cases h7 : t = 7
    · subst h7; refine Or.inr ⟨?_, evTilt_back₁ F (by decide) (by decide) 2 hl⟩
      rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
    · by_cases h8 : t = 8
      · subst h8; refine Or.inr ⟨?_, evTilt_back₂ F (by decide) 4 (by decide) hl.le⟩
        rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
      · exact Or.inl (hD36 t ht h7 h8)
  have hcell63 : ∀ l : ℝ, 0 < l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F UBand63 DnBand63 ((x 3 - x 6) + ε • (l • (x 4 - x 6) + (x 2 - x 6))) := by
    intro l hl
    refine ev_cellAt_tilt F (fun t ht => Or.inl (hU63 t ht)) (fun t ht => ?_)
    by_cases h7 : t = 7
    · subst h7; refine Or.inr ⟨?_, evTilt_back₁ F (by decide) (by decide) 2 hl⟩
      rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
    · by_cases h8 : t = 8
      · subst h8; refine Or.inr ⟨?_, evTilt_back₂ F (by decide) 4 (by decide) hl.le⟩
        rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
      · exact Or.inl (hD63 t ht h7 h8)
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
    rcases band_rim_signs F hc hcyc hc1 with hr1 | hr1 <;>
      rcases band_rim_signs F hc hcyc hc2 with hr2 | hr2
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
  have hnon36 : ∃ i q, q ≠ cBand36 i ∧ q ≠ cBand36 (i + 1) ∧
      det3 (x (cBand36 (i + 1)) - x (cBand36 i)) (x q - x (cBand36 i)) (x 6 - x 3) ≠ 0 :=
    ⟨0, 6, by decide, by decide, hR⟩
  have hnon63 : ∃ i q, q ≠ cBand63 i ∧ q ≠ cBand63 (i + 1) ∧
      det3 (x (cBand63 (i + 1)) - x (cBand63 i)) (x q - x (cBand63 i)) (x 3 - x 6) ≠ 0 := by
    refine ⟨0, 3, by decide, by decide, ?_⟩
    change det3 (x 2 - x 0) (x 3 - x 0) (x 3 - x 6) ≠ 0
    rw [R63]; exact neg_ne_zero.mpr hRne
  have hsign36 := same_two inj_cBand36 cyc_cBand36 (hcell36 1 zero_lt_one) (hcell36 2 (by norm_num)) hnon36
  have hsign63 := same_two inj_cBand63 cyc_cBand63 (hcell63 1 zero_lt_one) (hcell63 2 (by norm_num)) hnon63
  have h02 := hne 0 (by decide) 2 (by decide) (by decide) (by decide) (by decide)
  have h04 := hne 0 (by decide) 4 (by decide) (by decide) (by decide) (by decide)
  have h03 := hne 0 (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  have h06 := hne 0 (by decide) 6 (by decide) (by decide) (by decide) (by decide)
  have h24 := hne 2 (by decide) 4 (by decide) (by decide) (by decide) (by decide)
  have h23 := hne 2 (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  have h26 := hne 2 (by decide) 6 (by decide) (by decide) (by decide) (by decide)
  have h43 := hne 4 (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  have h46 := hne 4 (by decide) 6 (by decide) (by decide) (by decide) (by decide)
  have hnp : ¬ ((z 0 < z 2 ∧ z 3 < z 2 ∧ z 6 < z 2 ∧ z 0 < z 4 ∧ z 3 < z 4 ∧ z 6 < z 4) ∨
                (z 2 < z 0 ∧ z 2 < z 3 ∧ z 2 < z 6 ∧ z 4 < z 0 ∧ z 4 < z 3 ∧ z 4 < z 6)) :=
    not_pierce_sep_band hpierce
  let go36 : ∀ {a b d : ZMod 4}, b ≠ a → b ≠ a + 1 → d ≠ a → d ≠ a + 1 → d ≠ b →
      DepthSepZ (z4 (z 0) (z 2) (z 6) (z 4)) a b →
      (((∀ᶠ ε in 𝓝[>] (0 : ℝ), Phi36 x a b d (tilt36 x 1 ε) < 0) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Phi36 x a b d (tilt36 x 2 ε) < 0) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), RimPos x cBand36 (tilt36 x 1 ε)) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), RimPos x cBand36 (tilt36 x 2 ε))) ∨
       ((∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Phi36 x a b d (tilt36 x 1 ε)) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Phi36 x a b d (tilt36 x 2 ε)) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), RimNeg x cBand36 (tilt36 x 1 ε)) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), RimNeg x cBand36 (tilt36 x 2 ε)))) →
      IsRupert (univ.image x) := by
    intro a b d hba hba1 hda hda1 hdb hz36' hok
    have hz' : DepthSepZ (fun i => ⟪x (cBand36 i), x 6 - x 3⟫) a b := by
      have heq : (fun i => ⟪x (cBand36 i), x 6 - x 3⟫) = z4 (z 0) (z 2) (z 6) (z 4) := by
        ext i; fin_cases i <;> rfl
      rw [heq]; exact hz36'
    have hcb : cBand36 b ≠ cBand36 a := fun h => hba (inj_cBand36 h)
    have hcb1 : cBand36 b ≠ cBand36 (a + 1) := fun h => hba1 (inj_cBand36 h)
    rcases hok with ⟨hev1, hev2, hr1, hr2⟩ | ⟨hev1, hev2, hr1, hr2⟩
    · refine band_tilt_Rupert F inj_cBand36 cyc_cBand36 (p := 3) (J := 6) (v₁ := 4) (v₂ := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hU36 hD36 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and hev1).mono fun ε ⟨h1, h2⟩ =>
          Or.inl ⟨h1 a (cBand36 b) hcb hcb1, h2⟩
      · exact (hr2.and hev2).mono fun ε ⟨h1, h2⟩ =>
          Or.inl ⟨h1 a (cBand36 b) hcb hcb1, h2⟩
    · refine band_tilt_Rupert F inj_cBand36 cyc_cBand36 (p := 3) (J := 6) (v₁ := 4) (v₂ := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hU36 hD36 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and hev1).mono fun ε ⟨h1, h2⟩ =>
          Or.inr ⟨h1 a (cBand36 b) hcb hcb1, h2⟩
      · exact (hr2.and hev2).mono fun ε ⟨h1, h2⟩ =>
          Or.inr ⟨h1 a (cBand36 b) hcb hcb1, h2⟩
  let go63 : ∀ {a b d : ZMod 4}, b ≠ a → b ≠ a + 1 → d ≠ a → d ≠ a + 1 → d ≠ b →
      DepthSepZ (z4 (z 0) (z 2) (z 3) (z 4)) a b →
      (((∀ᶠ ε in 𝓝[>] (0 : ℝ), Phi63 x a b d (tilt63 x 1 ε) < 0) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Phi63 x a b d (tilt63 x 2 ε) < 0) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), RimPos x cBand63 (tilt63 x 1 ε)) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), RimPos x cBand63 (tilt63 x 2 ε))) ∨
       ((∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Phi63 x a b d (tilt63 x 1 ε)) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Phi63 x a b d (tilt63 x 2 ε)) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), RimNeg x cBand63 (tilt63 x 1 ε)) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), RimNeg x cBand63 (tilt63 x 2 ε)))) →
      IsRupert (univ.image x) := by
    intro a b d hba hba1 hda hda1 hdb hz63' hok
    have hz' : DepthSepZ (fun i => ⟪x (cBand63 i), x 3 - x 6⟫) a b := by
      have hpos : (fun i => ⟪x (cBand63 i), x 6 - x 3⟫) = z4 (z 0) (z 2) (z 3) (z 4) := by
        ext i; fin_cases i <;> rfl
      have h36 : x 3 - x 6 = -(x 6 - x 3) := by abel
      rw [h36]
      exact ds_neg_of (by rw [hpos]; exact hz63')
    have hcb : cBand63 b ≠ cBand63 a := fun h => hba (inj_cBand63 h)
    have hcb1 : cBand63 b ≠ cBand63 (a + 1) := fun h => hba1 (inj_cBand63 h)
    rcases hok with ⟨hev1, hev2, hr1, hr2⟩ | ⟨hev1, hev2, hr1, hr2⟩
    · refine band_tilt_Rupert F inj_cBand63 cyc_cBand63 (p := 6) (J := 3) (v₁ := 4) (v₂ := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hU63 hD63 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and hev1).mono fun ε ⟨h1, h2⟩ =>
          Or.inl ⟨h1 a (cBand63 b) hcb hcb1, h2⟩
      · exact (hr2.and hev2).mono fun ε ⟨h1, h2⟩ =>
          Or.inl ⟨h1 a (cBand63 b) hcb hcb1, h2⟩
    · refine band_tilt_Rupert F inj_cBand63 cyc_cBand63 (p := 6) (J := 3) (v₁ := 4) (v₂ := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hU63 hD63 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and hev1).mono fun ε ⟨h1, h2⟩ =>
          Or.inr ⟨h1 a (cBand63 b) hcb hcb1, h2⟩
      · exact (hr2.and hev2).mono fun ε ⟨h1, h2⟩ =>
          Or.inr ⟨h1 a (cBand63 b) hcb hcb1, h2⟩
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
  have hd_neg_u : x 3 - x 6 = -u := by dsimp [u]; abel
  have z01 : (0 + 1 : ZMod 4) = 1 := by decide
  have z11 : (1 + 1 : ZMod 4) = 2 := by decide
  have z21 : (2 + 1 : ZMod 4) = 3 := by decide
  have z31 : (3 + 1 : ZMod 4) = 0 := by decide
  rcases hsign36 with ⟨hr36_1, hr36_2⟩ | ⟨hr36_1, hr36_2⟩ <;>
    rcases hsign63 with ⟨hr63_1, hr63_2⟩ | ⟨hr63_1, hr63_2⟩
  · exfalso
    have h36_6 := htend_ge0 (hr36_1.mono fun _ h => h 0 6 (by decide) (by decide))
    have h63_3 := htend_ge0_neg (by
      rw [← hd_neg_u]; exact hr63_1.mono fun _ h => h 0 3 (by decide) (by decide))
    change 0 ≤ det3 (x 2 - x 0) (x 6 - x 0) u at h36_6
    change 0 ≤ det3 (x 2 - x 0) (x 3 - x 0) (-u) at h63_3
    have heq6 : det3 (x 2 - x 0) (x 6 - x 0) u = -det3 (x 2 - x 0) (x 3 - x 0) (-u) := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
    exact hR (le_antisymm (by linarith) h36_6)
  · -- `hsign36 > 0`, `hsign63 < 0`
    rcases hE1 with hs1_neg | hs1_pos <;>
      rcases hE2 with hs2_neg | hs2_pos
    · -- P4
      rcases quad_cover_P4 hz36 h02 h04 h03 h06 h24 h23 h26 h43 h46 hnp with
        h | h | h | h | h | h | h | h
      · exact go36 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 2 two_pos, hr36_1, hr36_2⟩)
      · exact go36 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 2 two_pos, hr36_1, hr36_2⟩)
      · exact go63 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 2 two_pos, hr63_1, hr63_2⟩)
      · exact go63 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 2 two_pos, hr63_1, hr63_2⟩)
    · -- P3
      rcases quad_cover_P3 hz36 h02 h04 h03 h06 h24 h23 h26 h43 h46 hnp with
        h | h | h | h | h | h | h | h
      · exact go36 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 2 two_pos, hr36_1, hr36_2⟩)
      · exact go36 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 2 two_pos, hr36_1, hr36_2⟩)
      · exact go63 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 2 two_pos, hr63_1, hr63_2⟩)
      · exact go63 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 2 two_pos, hr63_1, hr63_2⟩)
    · -- P1
      rcases quad_cover_P1 hz36 h02 h04 h03 h06 h24 h23 h26 h43 h46 hnp with
        h | h | h | h | h | h | h | h
      · exact go36 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 2 two_pos, hr36_1, hr36_2⟩)
      · exact go36 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 2 two_pos, hr36_1, hr36_2⟩)
      · exact go63 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 2 two_pos, hr63_1, hr63_2⟩)
      · exact go63 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 2 two_pos, hr63_1, hr63_2⟩)
    · -- P2
      rcases quad_cover_P2 hz36 h02 h04 h03 h06 h24 h23 h26 h43 h46 hnp with
        h | h | h | h | h | h | h | h
      · exact go36 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 2 two_pos, hr36_1, hr36_2⟩)
      · exact go36 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 2 two_pos, hr36_1, hr36_2⟩)
      · exact go63 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 2 two_pos, hr63_1, hr63_2⟩)
      · exact go63 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 2 two_pos, hr63_1, hr63_2⟩)
  · -- `hsign36 < 0`, `hsign63 > 0`
    rcases hE1 with hs1_neg | hs1_pos <;>
      rcases hE2 with hs2_neg | hs2_pos
    · -- P2
      rcases quad_cover_P2 hz36 h02 h04 h03 h06 h24 h23 h26 h43 h46 hnp with
        h | h | h | h | h | h | h | h
      · exact go36 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 2 two_pos, hr36_1, hr36_2⟩)
      · exact go36 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 2 two_pos, hr36_1, hr36_2⟩)
      · exact go63 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 2 two_pos, hr63_1, hr63_2⟩)
      · exact go63 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 2 two_pos, hr63_1, hr63_2⟩)
    · -- P1
      rcases quad_cover_P1 hz36 h02 h04 h03 h06 h24 h23 h26 h43 h46 hnp with
        h | h | h | h | h | h | h | h
      · exact go36 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 2 two_pos, hr36_1, hr36_2⟩)
      · exact go36 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_neg x hs1_neg 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 2 two_pos, hr36_1, hr36_2⟩)
      · exact go63 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 2 two_pos, hr63_1, hr63_2⟩)
      · exact go63 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hn x hp hs1_neg 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 2 two_pos, hr63_1, hr63_2⟩)
    · -- P3
      rcases quad_cover_P3 hz36 h02 h04 h03 h06 h24 h23 h26 h43 h46 hnp with
        h | h | h | h | h | h | h | h
      · exact go36 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 2 two_pos, hr36_1, hr36_2⟩)
      · exact go36 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_neg x hs2_neg 2 two_pos, hr36_1, hr36_2⟩)
      · exact go63 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 2 two_pos, hr63_1, hr63_2⟩)
      · exact go63 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hn x hp hs2_neg 2 two_pos, hr63_1, hr63_2⟩)
    · -- P4
      rcases quad_cover_P4 hz36 h02 h04 h03 h06 h24 h23 h26 h43 h46 hnp with
        h | h | h | h | h | h | h | h
      · exact go36 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 2 two_pos, hr36_1, hr36_2⟩)
      · exact go36 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 1, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36A_pos x hs1_pos 2, hr36_1, hr36_2⟩)
      · exact go36 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 1 one_pos, by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using f36B_pos x hs2_pos 2 two_pos, hr36_1, hr36_2⟩)
      · exact go63 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 2 two_pos, hr63_1, hr63_2⟩)
      · exact go63 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 1, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63A_hp x hp hs1_pos 2, hr63_1, hr63_2⟩)
      · exact go63 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 1 one_pos, by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using f63B_hp x hp hs2_pos 2 two_pos, hr63_1, hr63_2⟩)
  · exfalso
    have h36_6 := htend_le0 (hr36_1.mono fun _ h => h 0 6 (by decide) (by decide))
    have h63_3 := htend_le0_neg (by
      rw [← hd_neg_u]; exact hr63_1.mono fun _ h => h 0 3 (by decide) (by decide))
    change det3 (x 2 - x 0) (x 6 - x 0) u ≤ 0 at h36_6
    change det3 (x 2 - x 0) (x 3 - x 0) (-u) ≤ 0 at h63_3
    have heq6 : det3 (x 2 - x 0) (x 6 - x 0) u = -det3 (x 2 - x 0) (x 3 - x 0) (-u) := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
    exact hR (le_antisymm h36_6 (by linarith))

/-- **Band closer on the tail, ties allowed in `hs1`, `hs2`**: only the depth distinctness `hdist`
is assumed. -/
theorem isRupert_band_hs {x : Fin 7 → ℝ³} {F : S0xFac 9 T24.SAT.s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t)
    (hA : ⟪F.N 0, x 3 - x 6⟫ < 0)
    (hC : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (hdist : ∀ i ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)),
      ∀ j ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 3 ∧ j = 6)) → (¬ (i = 6 ∧ j = 3)) →
      ⟪x i - x j, x 6 - x 3⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := flipped_signs C.facts C.hq1
  refine isRupert_band_hs' F ?_ hC o1 o2 o3 o4 o5 hdist
  have : ⟪F.N 0, x 6 - x 3⟫ = -⟪F.N 0, x 3 - x 6⟫ := by
    rw [← inner_neg_right]; simp
  rw [this]; exact neg_pos.mpr hA

/-- Class B core, band, and a depth tie (`hs1 = 0` and `hs2 = 0` are closed by
`isRupert_band_hs`). -/
def TailBandDepthTieOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      ⟪F.N 2, x 6 - x 3⟫ < 0 →
      ¬ (∀ i ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)),
          ∀ j ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)), i ≠ j →
          (¬ (i = 3 ∧ j = 6)) → (¬ (i = 6 ∧ j = 3)) →
          ⟪x i - x j, x 6 - x 3⟫ ≠ 0) →
      IsRupert (univ.image x)

theorem tailClassBBand_of' (h : TailBandDepthTieOpen) : OpenSeven.TailClassBBandOpen := by
  intro x F s t hdom hT hr hL hC _
  by_cases hd : ∀ i ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)),
      ∀ j ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 3 ∧ j = 6)) → (¬ (i = 6 ∧ j = 3)) →
      ⟪x i - x j, x 6 - x 3⟫ ≠ 0
  · exact isRupert_band_hs (tailCtx_of hdom hT) hr hC hd
  · exact h x F s t hdom hT hr hL hC hd

end Minimality.TailBandTies
