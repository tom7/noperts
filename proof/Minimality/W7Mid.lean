module

public import Minimality.SweepIds
public import Minimality.G13ViewA2
public import Minimality.EdgeOrient24

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# W7Mid: the 5-rim `0-4-6-2-5` on the 236-circle (A355)

Scratch file (not in the tree).  Sections: 1 `[ID-W7-0/02/06]` and facings from `N7 . V012 > 0`;
2 lex view `(w7 t, eps (E1 - E2), E1 + E2)` and its rim bridge; 3 the main lemma on `I_mid`;
4 T04 / T05 (Lemma 1), outer regimes (Lemma 2); 5 `[ID-W7-04]`, `[ID-T04-RIGHT]`.
-/

namespace Minimality.W7Mid

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds

/-! ### 0. Copy of the private rim-facing bridge of `CircleViews2` -/

private theorem s24_edge_off : ∀ a b : Fin 9, a ≠ b →
    ∀ p q r : Fin 7, p ≠ q → r ≠ p → r ≠ q →
    p ∈ s0x_S24 a → q ∈ s0x_S24 a → p ∈ s0x_S24 b → q ∈ s0x_S24 b →
    r ∉ s0x_S24 a ∨ r ∉ s0x_S24 b := by
  decide +kernel

private theorem lexPos3_comb_nonneg {A₀ A₁ A₂ B₀ B₁ B₂ ca cb : ℝ}
    (hA : LexPos3 A₀ A₁ A₂) (hB : LexPos3 B₀ B₁ B₂)
    (hca : 0 ≤ ca) (hcb : 0 ≤ cb) (hpos : 0 < ca ∨ 0 < cb) :
    LexPos3 (ca * B₀ + cb * A₀) (ca * B₁ + cb * A₁) (ca * B₂ + cb * A₂) := by
  rcases hA with hA0 | ⟨hA0, hA1 | ⟨hA1, hA2⟩⟩
  · rcases hB with hB0 | ⟨hB0, hB1 | ⟨hB1, hB2⟩⟩
    · exact Or.inl (by rcases hpos with h | h <;> nlinarith)
    · by_cases hcb0 : 0 < cb
      · exact Or.inl (by nlinarith)
      · have hcb_eq : cb = 0 := le_antisymm (not_lt.mp hcb0) hcb
        have hca0 : 0 < ca := hpos.resolve_right hcb0
        exact Or.inr ⟨by simp [hB0, hcb_eq], Or.inl (by simp [hcb_eq]; exact mul_pos hca0 hB1)⟩
    · by_cases hcb0 : 0 < cb
      · exact Or.inl (by nlinarith)
      · have hcb_eq : cb = 0 := le_antisymm (not_lt.mp hcb0) hcb
        have hca0 : 0 < ca := hpos.resolve_right hcb0
        exact Or.inr ⟨by simp [hB0, hcb_eq], Or.inr ⟨by simp [hB1, hcb_eq],
          by simp [hcb_eq]; exact mul_pos hca0 hB2⟩⟩
  · rcases hB with hB0 | ⟨hB0, hB1 | ⟨hB1, hB2⟩⟩
    · by_cases hca0 : 0 < ca
      · exact Or.inl (by nlinarith)
      · have hca_eq : ca = 0 := le_antisymm (not_lt.mp hca0) hca
        have hcb0 : 0 < cb := hpos.resolve_left hca0
        exact Or.inr ⟨by simp [hA0, hca_eq], Or.inl (by simp [hca_eq]; exact mul_pos hcb0 hA1)⟩
    · exact Or.inr ⟨by simp [hA0, hB0], Or.inl (by rcases hpos with h | h <;> nlinarith)⟩
    · by_cases hcb0 : 0 < cb
      · exact Or.inr ⟨by simp [hA0, hB0], Or.inl (by nlinarith)⟩
      · have hcb_eq : cb = 0 := le_antisymm (not_lt.mp hcb0) hcb
        have hca0 : 0 < ca := hpos.resolve_right hcb0
        exact Or.inr ⟨by simp [hB0, hcb_eq], Or.inr ⟨by simp [hB1, hcb_eq],
          by simp [hcb_eq]; exact mul_pos hca0 hB2⟩⟩
  · rcases hB with hB0 | ⟨hB0, hB1 | ⟨hB1, hB2⟩⟩
    · by_cases hca0 : 0 < ca
      · exact Or.inl (by nlinarith)
      · have hca_eq : ca = 0 := le_antisymm (not_lt.mp hca0) hca
        have hcb0 : 0 < cb := hpos.resolve_left hca0
        exact Or.inr ⟨by simp [hA0, hca_eq], Or.inr ⟨by simp [hA1, hca_eq],
          by simp [hca_eq]; exact mul_pos hcb0 hA2⟩⟩
    · by_cases hca0 : 0 < ca
      · exact Or.inr ⟨by simp [hA0, hB0], Or.inl (by nlinarith)⟩
      · have hca_eq : ca = 0 := le_antisymm (not_lt.mp hca0) hca
        have hcb0 : 0 < cb := hpos.resolve_left hca0
        exact Or.inr ⟨by simp [hA0, hca_eq], Or.inr ⟨by simp [hA1, hca_eq],
          by simp [hca_eq]; exact mul_pos hcb0 hA2⟩⟩
    · exact Or.inr ⟨by simp [hA0, hB0], Or.inr ⟨by simp [hA1, hB1],
        by rcases hpos with h | h <;> nlinarith⟩⟩

private theorem det3_edge_lex3_of_facings {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {i j : Fin 7} {a b : Fin 9} (hia : i ∈ s0x_S24 a) (hib : i ∈ s0x_S24 b)
    {l : ℝ} (hl : x j - x i = l • Minimality.cross (F.N a) (F.N b)) (hl0 : l < 0)
    {q : Fin 7} (hq : q ∉ s0x_S24 a ∨ q ∉ s0x_S24 b) {u v₁ v₂ : ℝ³}
    (hA : LexPos3 (-⟪F.N a, u⟫) (-⟪F.N a, v₁⟫) (-⟪F.N a, v₂⟫))
    (hB : LexPos3 ⟪F.N b, u⟫ ⟪F.N b, v₁⟫ ⟪F.N b, v₂⟫) :
    LexPos3 (Minimality.det3 (x j - x i) (x q - x i) u)
            (Minimality.det3 (x j - x i) (x q - x i) v₁)
            (Minimality.det3 (x j - x i) (x q - x i) v₂) := by
  simp only [det3_edge F hia hib hl]
  have ha := F.le a q
  have hb := F.le b q
  have hca : 0 ≤ (-l) * (-F.f a (x q)) := mul_nonneg (by linarith) (by linarith)
  have hcb : 0 ≤ (-l) * (-F.f b (x q)) := mul_nonneg (by linarith) (by linarith)
  have hpos : 0 < (-l) * (-F.f a (x q)) ∨ 0 < (-l) * (-F.f b (x q)) := by
    rcases hq with h | h
    · exact Or.inl (mul_pos (by linarith) (neg_pos.mpr (F.neg a q h)))
    · exact Or.inr (mul_pos (by linarith) (neg_pos.mpr (F.neg b q h)))
  have hcomb := lexPos3_comb_nonneg hA hB hca hcb hpos
  convert hcomb using 1 <;> ring

private theorem det3_cross_eq_zero_of_cross_zero {d a b : ℝ³}
    (hcr : Minimality.cross a b = 0) : Minimality.det3 d a b = 0 := by
  have h : Minimality.det3 d a b = Minimality.det3 a b d := by
    simp only [Minimality.det3_expand]; ring
  rw [h, Minimality.det3, hcr, inner_zero_left]

private theorem isRupert_of_rimFacings {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (u₀ v₁ v₂ : ℝ³) (hu₀ : u₀ ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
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
      have hd := det3_cross_eq_zero_of_cross_zero (d := x (r (i + 1)) - x (r i)) h0
      linarith [hrim i]
    obtain ⟨l, hl⟩ := edge_smul_cross F (ha_mem i).1 (ha_mem i).2 (hb_mem i).1 (hb_mem i).2 hcr
    refine ⟨l, ?_, hl⟩
    have hdn := det3_edge_normals hl
    have hnn : 0 < ⟪Minimality.cross (F.N (a i)) (F.N (b i)),
                  Minimality.cross (F.N (a i)) (F.N (b i))⟫ := real_inner_self_pos.mpr hcr
    nlinarith [hrim i]
  have hab_ne : ∀ i : ZMod k, a i ≠ b i := by
    intro i heq
    have h0 : Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) = 0 := by
      rw [heq]; simp only [Minimality.det3_expand]; ring
    linarith [hrim i]
  have hr_ne : ∀ i : ZMod k, r (i + 1) ≠ r i := by
    intro i heq
    have h0 : Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) = 0 := by
      rw [heq, sub_self]; simp [Minimality.det3_expand]
    linarith [hrim i]
  refine isRupert_of_lex3_unimodal (univ.image x) u₀ v₁ v₂ hu₀ hk
    (fun i => x (r i)) (fun i => mem_image_of_mem x (mem_univ _)) ?_ ?_ huni
  · intro i j hji hji1
    obtain ⟨l, hl0, hl⟩ := hedge i
    have hq : r j ∉ s0x_S24 (a i) ∨ r j ∉ s0x_S24 (b i) :=
      s24_edge_off (a i) (b i) (hab_ne i) (r i) (r (i + 1)) (r j)
        (hr_ne i).symm (fun h => hji (hr_inj h)) (fun h => hji1 (hr_inj h))
        (ha_mem i).1 (ha_mem i).2 (hb_mem i).1 (hb_mem i).2
    exact det3_edge_lex3_of_facings F (ha_mem i).1 (hb_mem i).1 hl hl0 hq (hfaceA i) (hfaceB i)
  · intro y hy hy' i
    obtain ⟨q, _, rfl⟩ := mem_image.mp hy
    obtain ⟨l, hl0, hl⟩ := hedge i
    have hqi : q ≠ r i := fun h => hy' i (by rw [h])
    have hqi1 : q ≠ r (i + 1) := fun h => hy' (i + 1) (by rw [h])
    have hq : q ∉ s0x_S24 (a i) ∨ q ∉ s0x_S24 (b i) :=
      s24_edge_off (a i) (b i) (hab_ne i) (r i) (r (i + 1)) q
        (hr_ne i).symm hqi hqi1 (ha_mem i).1 (ha_mem i).2 (hb_mem i).1 (hb_mem i).2
    exact det3_edge_lex3_of_facings F (ha_mem i).1 (hb_mem i).1 hl hl0 hq (hfaceA i) (hfaceB i)


/-! ### 1. Orientation-free wrapper (rim reversed when the edge determinants are positive) -/

private theorem det3_neg_left (e u v : ℝ³) :
    Minimality.det3 (-e) u v = -Minimality.det3 e u v := by
  simp only [Minimality.det3_expand]
  simp only [PiLp.neg_apply]; ring

private theorem rimAny {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (u₀ v₁ v₂ : ℝ³) (hu₀ : u₀ ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (σ : ℝ) (hσ : σ ≠ 0)
    (hrim : ∀ i : ZMod k,
      σ * Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) < 0)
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
  rcases lt_or_gt_of_ne hσ with hneg | hpos
  · have e1 : ∀ i : ZMod k, -i - 1 + 1 = -i := fun i => by ring
    have e2 : ∀ i : ZMod k, -(i + 1) = -i - 1 := fun i => by ring
    have e3 : ∀ i : ZMod k, -(i - 1) = -i + 1 := fun i => by ring
    refine isRupert_of_rimFacings F u₀ v₁ v₂ hu₀ hk (fun i => r (-i))
      (hr_inj.comp neg_injective) (fun i => a (-i - 1)) (fun i => b (-i - 1)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      obtain ⟨h1, h2⟩ := ha_mem (-i - 1)
      rw [e1] at h2
      show r (-i) ∈ s0x_S24 (a (-i - 1)) ∧ r (-(i + 1)) ∈ s0x_S24 (a (-i - 1))
      rw [e2]; exact ⟨h2, h1⟩
    · intro i
      obtain ⟨h1, h2⟩ := hb_mem (-i - 1)
      rw [e1] at h2
      show r (-i) ∈ s0x_S24 (b (-i - 1)) ∧ r (-(i + 1)) ∈ s0x_S24 (b (-i - 1))
      rw [e2]; exact ⟨h2, h1⟩
    · intro i
      have h := hrim (-i - 1)
      rw [e1] at h
      show Minimality.det3 (x (r (-(i + 1))) - x (r (-i))) (F.N (a (-i - 1))) (F.N (b (-i - 1))) < 0
      rw [e2, show x (r (-i - 1)) - x (r (-i)) = -(x (r (-i)) - x (r (-i - 1))) by abel,
        det3_neg_left]
      nlinarith
    · intro i; exact hfaceA (-i - 1)
    · intro i; exact hfaceB (-i - 1)
    · obtain ⟨p, hp⟩ := huni
      refine ⟨-p, fun i hi => ?_⟩
      have h := hp (-i) (fun h => hi (neg_injective (by simpa using h)))
      show LexPos3 ⟪x (r (-(i - 1))) - x (r (-i)), u₀⟫ ⟪x (r (-(i - 1))) - x (r (-i)), v₁⟫
            ⟪x (r (-(i - 1))) - x (r (-i)), v₂⟫ ∨
          LexPos3 ⟪x (r (-(i + 1))) - x (r (-i)), u₀⟫ ⟪x (r (-(i + 1))) - x (r (-i)), v₁⟫
            ⟪x (r (-(i + 1))) - x (r (-i)), v₂⟫
      rw [e3, e2]
      exact h.symm
  · refine isRupert_of_rimFacings F u₀ v₁ v₂ hu₀ hk r hr_inj a b ha_mem hb_mem ?_ hfaceA hfaceB huni
    intro i
    have h := hrim i
    by_contra hge
    push Not at hge
    nlinarith [mul_nonneg hpos.le hge]

private theorem det3_perm23 (e u v : ℝ³) :
    Minimality.det3 e v u = -Minimality.det3 e u v := by
  simp only [Minimality.det3_expand]; ring


variable {x : Fin 7 → ℝ³}

/-! ### 1. `[ID-W7-0/02/06]` and facings from `N7 . V012 > 0` -/

/-- `BoxL2` from its `n_7` half (the `n_4` half is automatic under `OB1`, `CbarIn`). -/
theorem boxL2_of_n7 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (h : 0 < ⟪F.N 7, V012 x⟫) : BoxL2 x F := by
  refine (boxL2_iff_omega3 F hO hC).mpr ?_
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  rw [n7_v012_eq F] at h
  have := pos_of_mul_pos_right h hk7.le
  linarith

/-- Mirror: `BoxR2` from `0 < (sym24 F).N 7 . V012 (x ∘ pi24)`. -/
theorem boxR2_of_n7 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (h : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) : BoxR2 x F :=
  boxL2_of_n7 (sym24 F) ((Minimality.T24.A19.ob1_comp_pi24 x).2 hO)
    ((Minimality.T24.Sym.cbarIn_comp_pi24 x).2 hC) h

/-- `[ID-W7-0]` for all `t` in `[0, o3]` from `N7 . V012 > 0` and its mirror. -/
theorem w7_z0_pos_n7 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : 0 < ⟪F.N 7, V012 x⟫) (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) {t : ℝ}
    (ht0 : 0 ≤ t) (htk : t ≤ omega3 x) : 0 < ⟪x 0 - x 1, w7 x t⟫ :=
  w7_z0_pos F (boxL2_of_n7 F hO hC hL) (boxR2_of_n7 F hO hC hR) hO hC ht0 htk

/-- `[ID-W7-02]`. -/
theorem w7_z02_pos_n7 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : 0 < ⟪F.N 7, V012 x⟫) (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) {t : ℝ}
    (ht0 : 0 ≤ t) (htk : t ≤ omega3 x) : ⟪x 2 - x 1, w7 x t⟫ < ⟪x 0 - x 1, w7 x t⟫ :=
  w7_z02_pos F (boxL2_of_n7 F hO hC hL) (boxR2_of_n7 F hO hC hR) hO hC ht0 htk

/-- `[ID-W7-06]`. -/
theorem w7_z06_pos_n7 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : 0 < ⟪F.N 7, V012 x⟫) (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) {t : ℝ}
    (ht0 : 0 ≤ t) (htk : t ≤ omega3 x) : ⟪x 6 - x 1, w7 x t⟫ < ⟪x 0 - x 1, w7 x t⟫ :=
  w7_z06_pos F (boxL2_of_n7 F hO hC hL) (boxR2_of_n7 F hO hC hR) hO hC ht0 htk

private theorem p3_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem c4_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 4
  rw [show Yf x 4 2 = oblX6 x 4 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 4) (by decide)

theorem w7_sub (x : Fin 7 → ℝ³) (t s : ℝ) : w7 x t = w7 x s + (t - s) • (x 2 - x 6) := by
  unfold w7; module

theorem w7_inner_sub (x : Fin 7 → ℝ³) (k : Fin 9) (F : S0xFac 9 s0x_S24 x) (t s : ℝ) :
    ⟪F.N k, w7 x t⟫ = ⟪F.N k, w7 x s⟫ + (t - s) * (F.f k (x 2) - F.f k (x 6)) := by
  rw [w7_sub x t s, inner_add_right, real_inner_smul_right, F.inner_sub]

/-- `N6 . w7(t) = (-f_6(x6)) (t - t6)`: sign of `t - t6`. -/
theorem w7_f6 (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 6, w7 x t⟫ = (-F.f 6 (x 6)) * (t - t6 x) := by
  have hp := (p3_pos' F).ne'
  have h0 : ⟪F.N 6, w7 x (t6 x)⟫ = 0 := by
    have h := congrArg (fun v => ⟪F.N 6, v⟫) (x3_sub_x2 F)
    simp only [F.inner_sub, real_inner_smul_right] at h
    rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at h
    rcases mul_eq_zero.mp (show Yf x 3 0 * ⟪F.N 6, w7 x (t6 x)⟫ = 0 by linarith) with h1 | h1
    · exact absurd h1 hp
    · exact h1
  rw [w7_inner_sub x 6 F t (t6 x), h0, F.zero 6 2 (by decide)]
  ring

/-- `N8 . w7(t) = (-f_8(x2)) (t8 - t)`: sign of `t8 - t`. -/
theorem w7_f8 (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 8, w7 x t⟫ = (-F.f 8 (x 2)) * (t8 x - t) := by
  have hp := (p3_pos' F).ne'
  have h0 : ⟪F.N 8, w7 x (t8 x)⟫ = 0 := by
    have h := congrArg (fun v => ⟪F.N 8, v⟫) (x3_sub_x6 F)
    simp only [F.inner_sub, real_inner_smul_right] at h
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at h
    rcases mul_eq_zero.mp (show Yf x 3 0 * ⟪F.N 8, w7 x (t8 x)⟫ = 0 by linarith) with h1 | h1
    · exact absurd h1 hp
    · exact h1
  rw [w7_inner_sub x 8 F t (t8 x), h0, F.zero 8 6 (by decide)]
  ring

theorem w7_f6_pos (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : t6 x < t) : 0 < ⟪F.N 6, w7 x t⟫ := by
  rw [w7_f6]
  exact mul_pos (neg_pos.mpr (F.neg 6 6 (by decide))) (by linarith)

theorem w7_f8_pos (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : t < t8 x) : 0 < ⟪F.N 8, w7 x t⟫ := by
  rw [w7_f8]
  exact mul_pos (neg_pos.mpr (F.neg 8 2 (by decide))) (by linarith)

/-- `N3 . w7(t) > 0` on `[t6, t8]` (both ends included). -/
theorem w7_f3_pos (F : S0xFac 9 s0x_S24 x) {t : ℝ} (h1 : t6 x ≤ t) (h2 : t ≤ t8 x) :
    0 < ⟪F.N 3, w7 x t⟫ := by
  have hp := p3_pos' F
  have hd : Yf x 3 0 * (t8 x - t6 x) = 1 := by
    rw [t8_sub_t6 F]; field_simp
  have ha : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have hb : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have h0 : Yf x 3 0 * ⟪F.N 3, w7 x (t6 x)⟫ = -F.f 3 (x 2) := by
    have h := congrArg (fun v => ⟪F.N 3, v⟫) (x3_sub_x2 F)
    simp only [F.inner_sub, real_inner_smul_right] at h
    rw [F.zero 3 3 (by decide)] at h
    linarith
  have hm0 : 0 ≤ Yf x 3 0 * (t - t6 x) := mul_nonneg hp.le (by linarith)
  have hm1 : Yf x 3 0 * (t - t6 x) ≤ 1 := by nlinarith
  have key : 0 < Yf x 3 0 * ⟪F.N 3, w7 x t⟫ := by
    rw [w7_inner_sub x 3 F t (t6 x), mul_add, h0]
    set m := Yf x 3 0 * (t - t6 x) with hm
    have e : Yf x 3 0 * ((t - t6 x) * (F.f 3 (x 2) - F.f 3 (x 6))) =
        m * (F.f 3 (x 2) - F.f 3 (x 6)) := by rw [hm]; ring
    rw [e]
    rcases le_or_gt m (1 / 2) with hh | hh
    · nlinarith [mul_nonneg hm0 (neg_nonneg.mpr hb.le)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (neg_nonneg.mpr ha.le)]
  exact pos_of_mul_pos_right key hp.le

theorem w7_f4_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ} (ht : t < t4 x) :
    0 < ⟪F.N 4, w7 x t⟫ := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have hk : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  rw [w7_f4]
  refine mul_pos hk ?_
  unfold t4 at ht
  rw [lt_div_iff₀ h4] at ht
  linarith

theorem w7_f2_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ} (ht : t2 x < t) :
    0 < ⟪F.N 2, w7 x t⟫ := by
  have h5 : (0 : ℝ) < 1 + omega5 x := by linarith [hC.2.2.1]
  have hk : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  rw [w7_f2]
  refine mul_pos hk ?_
  unfold t2 at ht
  rw [div_lt_iff₀ h5] at ht
  linarith

/-! ### 2. The lex view `(w7 t, eps (x2 - x6), (x2 - x1) + (x6 - x1))` -/

/-- Level 1: `eps (E1 - E2)`; `N7 . v1 = 0`. -/
noncomputable def w7v1 (x : Fin 7 → ℝ³) (ε : ℝ) : ℝ³ := ε • (x 2 - x 6)

/-- Level 2: `E1 + E2`; `N7 . v2 > 0`. -/
noncomputable def w7v2 (x : Fin 7 → ℝ³) : ℝ³ := (x 2 - x 1) + (x 6 - x 1)

/-- Height key of vertex `i` at the lex view `(w7 t, eps, .)`. -/
noncomputable def zlw (x : Fin 7 → ℝ³) (ε t : ℝ) (i : Fin 7) : Lex (ℝ × Lex (ℝ × ℝ)) :=
  zl (w7 x t) (w7v1 x ε) (w7v2 x) (x i)

/-- Level-0 height `z_i(t) = <x i - x 1, w7 t>`. -/
noncomputable def zt (x : Fin 7 → ℝ³) (t : ℝ) (i : Fin 7) : ℝ := ⟪x i - x 1, w7 x t⟫

theorem w7v1_n7 (F : S0xFac 9 s0x_S24 x) (ε : ℝ) : ⟪F.N 7, w7v1 x ε⟫ = 0 := by
  rw [w7v1, real_inner_smul_right, F.inner_sub, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  ring

theorem w7v2_n7 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, w7v2 x⟫ := by
  rw [w7v2, inner_add_right, F.inner_sub, F.inner_sub, F.zero 7 2 (by decide),
    F.zero 7 6 (by decide)]
  have := F.neg 7 1 (by decide)
  linarith

theorem lexpos_n7 (F : S0xFac 9 s0x_S24 x) (ε t : ℝ) :
    LexPos3 ⟪F.N 7, w7 x t⟫ ⟪F.N 7, w7v1 x ε⟫ ⟪F.N 7, w7v2 x⟫ :=
  Or.inr ⟨w7_f7 F t, Or.inr ⟨w7v1_n7 F ε, w7v2_n7 F⟩⟩

theorem zl_lt_of_lt0 (u v1 v2 : ℝ³) {a b : ℝ³} (h : ⟪a, u⟫ < ⟪b, u⟫) :
    zl u v1 v2 a < zl u v1 v2 b := by
  unfold zl
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem zl_lt_of_eq0_lt1 (u v1 v2 : ℝ³) {a b : ℝ³} (h0 : ⟪a, u⟫ = ⟪b, u⟫)
    (h1 : ⟪a, v1⟫ < ⟪b, v1⟫) : zl u v1 v2 a < zl u v1 v2 b := by
  unfold zl
  rw [Prod.Lex.toLex_lt_toLex]
  refine Or.inr ⟨h0, ?_⟩
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl h1

theorem zlw_lt_of_zt_lt (ε t : ℝ) {i j : Fin 7} (h : zt x t i < zt x t j) :
    zlw x ε t i < zlw x ε t j := by
  apply zl_lt_of_lt0
  unfold zt at h
  rw [inner_sub_left, inner_sub_left] at h
  linarith

theorem zlw_ne (F : S0xFac 9 s0x_S24 x) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) {i j : Fin 7}
    (hij : i ≠ j) : zlw x ε t i ≠ zlw x ε t j := by
  intro h
  apply hij
  apply Minimality.H24.SAT.inj_of_fac F
  unfold zlw zl at h
  have h' := toLex_inj.mp h
  rw [Prod.mk.injEq] at h'
  have h'' := toLex_inj.mp h'.2
  rw [Prod.mk.injEq] at h''
  have e0 : ⟪x i - x j, w7 x t⟫ = 0 := by rw [inner_sub_left, h'.1]; ring
  have e1 : ⟪x i - x j, w7v1 x ε⟫ = 0 := by rw [inner_sub_left, h''.1]; ring
  have e2 : ⟪x i - x j, w7v2 x⟫ = 0 := by rw [inner_sub_left, h''.2]; ring
  set p := x i - x j with hpdef
  have eu : ⟪p, w7 x t⟫ = ⟪p, x 0 - x 1⟫ + t * ⟪p, x 2 - x 1⟫ + (omega3 x - t) * ⟪p, x 6 - x 1⟫ := by
    simp [w7, inner_add_right, real_inner_smul_right]
  have ev1 : ⟪p, w7v1 x ε⟫ = ε * (⟪p, x 2 - x 1⟫ - ⟪p, x 6 - x 1⟫) := by
    rw [w7v1, real_inner_smul_right, show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel,
      inner_sub_right]
  have ev2 : ⟪p, w7v2 x⟫ = ⟪p, x 2 - x 1⟫ + ⟪p, x 6 - x 1⟫ := by
    rw [w7v2, inner_add_right]
  rw [ev1] at e1
  rw [ev2] at e2
  rw [eu] at e0
  have hd : ⟪p, x 2 - x 1⟫ - ⟪p, x 6 - x 1⟫ = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact absurd h hε
    · exact h
  have P1 : ⟪p, x 2 - x 1⟫ = 0 := by linarith
  have P2 : ⟪p, x 6 - x 1⟫ = 0 := by linarith
  have P0 : ⟪p, x 0 - x 1⟫ = 0 := by rw [P1, P2] at e0; linarith
  have hp : p = (Yf x i 0 - Yf x j 0) • (x 0 - x 1) + (Yf x i 1 - Yf x j 1) • (x 2 - x 1) +
      (Yf x i 2 - Yf x j 2) • (x 6 - x 1) := by
    have e1 := frame_vec F i
    have e2 := frame_vec F j
    calc p = (x i - x 1) - (x j - x 1) := by rw [hpdef]; abel
      _ = _ := by rw [e1, e2]; module
  have hpp : ⟪p, p⟫ = 0 := by
    calc ⟪p, p⟫ = ⟪p, (Yf x i 0 - Yf x j 0) • (x 0 - x 1) + (Yf x i 1 - Yf x j 1) • (x 2 - x 1) +
        (Yf x i 2 - Yf x j 2) • (x 6 - x 1)⟫ := by rw [← hp]
      _ = 0 := by
        simp only [inner_add_right, real_inner_smul_right, P0, P1, P2]; ring
  have := inner_self_eq_zero.mp hpp
  rw [hpdef] at this
  exact sub_eq_zero.mp this

/-! ### 3. Cyclic order lemmas (any linear order) -/

theorem noTwoMax5 {α : Type*} [LinearOrder α] (f : ZMod 5 → α)
    (U1 : f 2 < f 1) (U2 : f 3 < f 4) (U3 : f 1 < f 0 ∨ f 4 < f 0) :
    ∀ i j : ZMod 5, (f (i - 1) < f i ∧ f (i + 1) < f i) → (f (j - 1) < f j ∧ f (j + 1) < f j) →
      j = i ∨ j = i + 1 ∨ j = i - 1 := by
  have t : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have e0 : (0 : ZMod 5) - 1 = 4 := by decide
  have e1 : (1 : ZMod 5) - 1 = 0 := by decide
  have e2 : (2 : ZMod 5) - 1 = 1 := by decide
  have e3 : (3 : ZMod 5) - 1 = 2 := by decide
  have e4 : (4 : ZMod 5) - 1 = 3 := by decide
  have f0 : (0 : ZMod 5) + 1 = 1 := by decide
  have f1 : (1 : ZMod 5) + 1 = 2 := by decide
  have f2 : (2 : ZMod 5) + 1 = 3 := by decide
  have f3 : (3 : ZMod 5) + 1 = 4 := by decide
  have f4 : (4 : ZMod 5) + 1 = 0 := by decide
  intro i j hi hj
  rcases t i with rfl | rfl | rfl | rfl | rfl <;> rcases t j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4] at hi hj ⊢ <;>
    first
    | decide
    | (exfalso; obtain ⟨a1, a2⟩ := hi; obtain ⟨b1, b2⟩ := hj; rcases U3 with u | u <;> order)

/-- 4-cycle `0 1 2 3`: `f 1 < f 0` and `f 2 < f 3` leave only the adjacent maxima `0, 3`. -/
theorem noTwoMax4L {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (A : f 1 < f 0) (B : f 2 < f 3) :
    ∀ i j : ZMod 4, (f (i - 1) < f i ∧ f (i + 1) < f i) → (f (j - 1) < f j ∧ f (j + 1) < f j) →
      j = i ∨ j = i + 1 ∨ j = i - 1 := by
  have t : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e1 : (1 : ZMod 4) - 1 = 0 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  have e3 : (3 : ZMod 4) - 1 = 2 := by decide
  have f0 : (0 : ZMod 4) + 1 = 1 := by decide
  have f1 : (1 : ZMod 4) + 1 = 2 := by decide
  have f2 : (2 : ZMod 4) + 1 = 3 := by decide
  have f3 : (3 : ZMod 4) + 1 = 0 := by decide
  intro i j hi hj
  rcases t i with rfl | rfl | rfl | rfl <;> rcases t j with rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3, f0, f1, f2, f3] at hi hj ⊢ <;>
    first
    | decide
    | (exfalso; obtain ⟨a1, a2⟩ := hi; obtain ⟨b1, b2⟩ := hj; order)

/-- 4-cycle `0 1 2 3`: `f 2 < f 1` and `f 3 < f 0` leave only the adjacent maxima `0, 1`. -/
theorem noTwoMax4R {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (A : f 2 < f 1) (B : f 3 < f 0) :
    ∀ i j : ZMod 4, (f (i - 1) < f i ∧ f (i + 1) < f i) → (f (j - 1) < f j ∧ f (j + 1) < f j) →
      j = i ∨ j = i + 1 ∨ j = i - 1 := by
  have t : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e1 : (1 : ZMod 4) - 1 = 0 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  have e3 : (3 : ZMod 4) - 1 = 2 := by decide
  have f0 : (0 : ZMod 4) + 1 = 1 := by decide
  have f1 : (1 : ZMod 4) + 1 = 2 := by decide
  have f2 : (2 : ZMod 4) + 1 = 3 := by decide
  have f3 : (3 : ZMod 4) + 1 = 0 := by decide
  intro i j hi hj
  rcases t i with rfl | rfl | rfl | rfl <;> rcases t j with rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3, f0, f1, f2, f3] at hi hj ⊢ <;>
    first
    | decide
    | (exfalso; obtain ⟨a1, a2⟩ := hi; obtain ⟨b1, b2⟩ := hj; order)

/-! ### 4. Rim data -/

private theorem r04625_inj : Function.Injective (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) := by decide
private theorem r04625_a_mem : ∀ i : ZMod 5,
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![4, 4, 5, 2, 2] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![4, 4, 5, 2, 2] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem r04625_b_mem : ∀ i : ZMod 5,
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![3, 8, 7, 6, 3] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![3, 8, 7, 6, 3] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0625_inj : Function.Injective (![0, 6, 2, 5] : ZMod 4 → Fin 7) := by decide
private theorem r0625_a_mem : ∀ i : ZMod 4,
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![1, 5, 2, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![1, 5, 2, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem r0625_b_mem : ∀ i : ZMod 4,
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 7, 6, 3] : ZMod 4 → Fin 9) i) ∧
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![4, 7, 6, 3] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0462_inj : Function.Injective (![0, 4, 6, 2] : ZMod 4 → Fin 7) := by decide
private theorem r0462_a_mem : ∀ i : ZMod 4,
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 4, 5, 0] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![4, 4, 5, 0] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem r0462_b_mem : ∀ i : ZMod 4,
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![3, 8, 7, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![3, 8, 7, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

/-- Facings of the lex view at `t`: facet `7` is the edge-on one, lex-positive via levels 1, 2. -/
theorem lex_facing_dn (F : S0xFac 9 s0x_S24 x) (ε t : ℝ) {k : Fin 9}
    (h : ⟪F.N k, w7 x t⟫ < 0) :
    LexPos3 (-⟪F.N k, w7 x t⟫) (-⟪F.N k, w7v1 x ε⟫) (-⟪F.N k, w7v2 x⟫) :=
  Or.inl (neg_pos.mpr h)

theorem lex_facing_up (F : S0xFac 9 s0x_S24 x) (ε t : ℝ) {k : Fin 9}
    (h : 0 < ⟪F.N k, w7 x t⟫) :
    LexPos3 ⟪F.N k, w7 x t⟫ ⟪F.N k, w7v1 x ε⟫ ⟪F.N k, w7v2 x⟫ :=
  Or.inl h

theorem w7_ne_zero (F : S0xFac 9 s0x_S24 x) {t : ℝ} (h : 0 < ⟪F.N 3, w7 x t⟫) : w7 x t ≠ 0 := by
  intro h0; rw [h0, inner_zero_right] at h; exact lt_irrefl _ h

/-- Rim bridge for `0-4-6-2-5` at the lex view; unimodality of the lex heights as a hypothesis. -/
theorem isRupert_rim04625 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (ht4 : t4 x < t) (ht6 : t6 x < t) (ht2 : t < t2 x) (ht8 : t < t8 x)
    (huni : ∃ p : ZMod 5, ∀ i : ZMod 5, i ≠ p →
      zlw x ε t ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i) <
        zlw x ε t ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i - 1 : ZMod 5)) ∨
      zlw x ε t ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i) <
        zlw x ε t ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i + 1 : ZMod 5))) :
    IsRupert (univ.image x) := by
  have hN3 : 0 < ⟪F.N 3, w7 x t⟫ := w7_f3_pos F (by linarith) (by linarith)
  have hN4 : ⟪F.N 4, w7 x t⟫ < 0 := w7_f4_neg F hC ht4
  have hN2 : ⟪F.N 2, w7 x t⟫ < 0 := w7_f2_neg F hC ht2
  have hN5 : ⟪F.N 5, w7 x t⟫ < 0 := w7_f5_neg F t
  have hN6 : 0 < ⟪F.N 6, w7 x t⟫ := w7_f6_pos F ht6
  have hN8 : 0 < ⟪F.N 8, w7 x t⟫ := w7_f8_pos F ht8
  refine rimAny F (w7 x t) (w7v1 x ε) (w7v2 x) (w7_ne_zero F hN3) (by decide : 3 ≤ 5)
    ![0, 4, 6, 2, 5] r04625_inj ![4, 4, 5, 2, 2] ![3, 8, 7, 6, 3] r04625_a_mem r04625_b_mem
    (-orientSign x) (neg_ne_zero.mpr (orientSign_ne_zero x)) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show -orientSign x * Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge04_34 F]
    · show -orientSign x * Minimality.det3 (x 6 - x 4) (F.N 4) (F.N 8) < 0
      linarith [edge46_48 F]
    · show -orientSign x * Minimality.det3 (x 2 - x 6) (F.N 5) (F.N 7) < 0
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, det3_neg_left]; linarith [edge26_57 F]
    · show -orientSign x * Minimality.det3 (x 5 - x 2) (F.N 2) (F.N 6) < 0
      linarith [edge25_26 F]
    · show -orientSign x * Minimality.det3 (x 0 - x 5) (F.N 2) (F.N 3) < 0
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, det3_neg_left]; linarith [edge05_23 F]
  · intro i
    fin_cases i
    · exact lex_facing_dn F ε t hN4
    · exact lex_facing_dn F ε t hN4
    · exact lex_facing_dn F ε t hN5
    · exact lex_facing_dn F ε t hN2
    · exact lex_facing_dn F ε t hN2
  · intro i
    fin_cases i
    · exact lex_facing_up F ε t hN3
    · exact lex_facing_up F ε t hN8
    · exact lexpos_n7 F ε t
    · exact lex_facing_up F ε t hN6
    · exact lex_facing_up F ε t hN3
  · obtain ⟨p, hp⟩ := huni
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

theorem zt_ids (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : 0 < ⟪F.N 7, V012 x⟫) (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) {t : ℝ}
    (ht0 : 0 ≤ t) (htk : t ≤ omega3 x) : zt x t 2 < zt x t 0 ∧ zt x t 6 < zt x t 0 :=
  ⟨w7_z02_pos_n7 F hO hC hL hR ht0 htk, w7_z06_pos_n7 F hO hC hL hR ht0 htk⟩

/-! ### 5. THE MAIN LEMMA on `I_mid` -/

/-- **Main lemma (lex form).**  `t` in `I_mid = (max t4 t6, min t2 t8)`: the rim `0-4-6-2-5` at the lex view
`(w7 t, eps (E1 - E2), E1 + E2)` is Rupert as soon as `z6 < z4`, `z2 < z5`, `z4 < z0 or z5 < z0` hold in the
lex order.  No `OB1` and no `N7 . V012` hypothesis is needed here (they only supply `z2, z6 < z0` for the callers). -/
theorem isRupert_of_w7_mid_lex (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (hε : ε ≠ 0) (ht4 : t4 x < t) (ht6 : t6 x < t) (ht2 : t < t2 x) (ht8 : t < t8 x)
    (U1 : zlw x ε t 6 < zlw x ε t 4) (U2 : zlw x ε t 2 < zlw x ε t 5)
    (U3 : zlw x ε t 4 < zlw x ε t 0 ∨ zlw x ε t 5 < zlw x ε t 0) :
    IsRupert (univ.image x) := by
  set f : ZMod 5 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw x ε t ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw_ne F hε t (fun h => hne (r04625_inj h)) hij
  obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj (noTwoMax5 f U1 U2 U3)
  exact isRupert_rim04625 F hC ht4 ht6 ht2 ht8 ⟨p, hp⟩

/-- **Main lemma (level-0 form).** -/
theorem isRupert_of_w7_mid (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ}
    (ht4 : t4 x < t) (ht6 : t6 x < t) (ht2 : t < t2 x) (ht8 : t < t8 x)
    (U1 : zt x t 6 < zt x t 4) (U2 : zt x t 2 < zt x t 5)
    (U3 : zt x t 4 < zt x t 0 ∨ zt x t 5 < zt x t 0) :
    IsRupert (univ.image x) :=
  isRupert_of_w7_mid_lex F hC (ε := 1) one_ne_zero ht4 ht6 ht2 ht8
    (zlw_lt_of_zt_lt 1 t U1) (zlw_lt_of_zt_lt 1 t U2)
    (U3.imp (zlw_lt_of_zt_lt 1 t) (zlw_lt_of_zt_lt 1 t))

/-! ### 6. T04 / T05 on `I_mid` (Lemma 1) -/

theorem zlw_eq0_lt1 {ε t : ℝ} {i j : Fin 7} (h0 : zt x t i = zt x t j)
    (h1 : ε * ⟪x i - x j, x 2 - x 6⟫ < 0) : zlw x ε t i < zlw x ε t j := by
  unfold zlw
  apply zl_lt_of_eq0_lt1
  · unfold zt at h0; rw [inner_sub_left, inner_sub_left] at h0; linarith
  · have e : ⟪x i - x j, w7v1 x ε⟫ = ε * ⟪x i - x j, x 2 - x 6⟫ := by
      rw [w7v1, real_inner_smul_right]
    rw [inner_sub_left] at e
    linarith

theorem exists_sign_eps {D : ℝ} (hD : D ≠ 0) : ∃ ε : ℝ, ε ≠ 0 ∧ ε * D < 0 := by
  rcases lt_or_gt_of_ne hD with h | h
  · exact ⟨1, one_ne_zero, by linarith⟩
  · exact ⟨-1, by norm_num, by linarith⟩

/-- **Lemma 1 (T04).**  `t` in `I_mid`, `z4(t) = z0(t)`, slope `<x4 - x0, E1 - E2> ≠ 0`, `z2 < z5`
at `t`: Rupert (level-1 tilt puts `z4` below `z0`). -/
theorem isRupert_of_T04_mid (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : 0 < ⟪F.N 7, V012 x⟫) (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) {t : ℝ}
    (ht4 : t4 x < t) (ht6 : t6 x < t) (ht2 : t < t2 x) (ht8 : t < t8 x)
    (h04 : zt x t 4 = zt x t 0) (hD : ⟪x 4 - x 0, x 2 - x 6⟫ ≠ 0)
    (U2 : zt x t 2 < zt x t 5) : IsRupert (univ.image x) := by
  have ht0 : 0 ≤ t := by linarith [t4_pos hC]
  have htk : t ≤ omega3 x := by linarith [t2_lt_o3 hC]
  obtain ⟨_, h06⟩ := zt_ids F hO hC hL hR ht0 htk
  obtain ⟨ε, hε, hεD⟩ := exists_sign_eps hD
  exact isRupert_of_w7_mid_lex F hC hε ht4 ht6 ht2 ht8
    (zlw_lt_of_zt_lt ε t (by rw [h04]; exact h06)) (zlw_lt_of_zt_lt ε t U2)
    (Or.inl (zlw_eq0_lt1 h04 hεD))

/-- **Lemma 1' (T05, mirror).**  `z5(t) = z0(t)`, slope `<x5 - x0, E1 - E2> ≠ 0`, `z6 < z4` at `t`. -/
theorem isRupert_of_T05_mid (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : 0 < ⟪F.N 7, V012 x⟫) (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) {t : ℝ}
    (ht4 : t4 x < t) (ht6 : t6 x < t) (ht2 : t < t2 x) (ht8 : t < t8 x)
    (h05 : zt x t 5 = zt x t 0) (hD : ⟪x 5 - x 0, x 2 - x 6⟫ ≠ 0)
    (U1 : zt x t 6 < zt x t 4) : IsRupert (univ.image x) := by
  have ht0 : 0 ≤ t := by linarith [t4_pos hC]
  have htk : t ≤ omega3 x := by linarith [t2_lt_o3 hC]
  obtain ⟨h02, _⟩ := zt_ids F hO hC hL hR ht0 htk
  obtain ⟨ε, hε, hεD⟩ := exists_sign_eps hD
  exact isRupert_of_w7_mid_lex F hC hε ht4 ht6 ht2 ht8
    (zlw_lt_of_zt_lt ε t U1) (zlw_lt_of_zt_lt ε t (by rw [h05]; exact h02))
    (Or.inr (zlw_eq0_lt1 h05 hεD))

/-! ### 7. Outer regimes (Lemma 2): 4-rims -/

/-- Left outer regime rim `0-6-2-5`. -/
theorem isRupert_rim0625 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (ht0 : 0 < t) (ht6 : t6 x < t) (ht4 : t < t4 x) (ht8 : t < t8 x)
    (huni : ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
      zlw x ε t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i) <
        zlw x ε t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) ∨
      zlw x ε t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i) <
        zlw x ε t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) (i + 1 : ZMod 4))) :
    IsRupert (univ.image x) := by
  have ht2 : t < t2 x := by linarith [t4_le_t2 hC]
  have hN3 : 0 < ⟪F.N 3, w7 x t⟫ := w7_f3_pos F (by linarith) (by linarith)
  have hN4 : 0 < ⟪F.N 4, w7 x t⟫ := w7_f4_pos F hC ht4
  have hN1 : ⟪F.N 1, w7 x t⟫ < 0 := w7_f1_neg F ht0
  have hN2 : ⟪F.N 2, w7 x t⟫ < 0 := w7_f2_neg F hC ht2
  have hN5 : ⟪F.N 5, w7 x t⟫ < 0 := w7_f5_neg F t
  have hN6 : 0 < ⟪F.N 6, w7 x t⟫ := w7_f6_pos F ht6
  refine rimAny F (w7 x t) (w7v1 x ε) (w7v2 x) (w7_ne_zero F hN3) (by decide : 3 ≤ 4)
    ![0, 6, 2, 5] r0625_inj ![1, 5, 2, 2] ![4, 7, 6, 3] r0625_a_mem r0625_b_mem
    (-orientSign x) (neg_ne_zero.mpr (orientSign_ne_zero x)) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show -orientSign x * Minimality.det3 (x 6 - x 0) (F.N 1) (F.N 4) < 0
      linarith [edge06_14 F]
    · show -orientSign x * Minimality.det3 (x 2 - x 6) (F.N 5) (F.N 7) < 0
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, det3_neg_left]; linarith [edge26_57 F]
    · show -orientSign x * Minimality.det3 (x 5 - x 2) (F.N 2) (F.N 6) < 0
      linarith [edge25_26 F]
    · show -orientSign x * Minimality.det3 (x 0 - x 5) (F.N 2) (F.N 3) < 0
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, det3_neg_left]; linarith [edge05_23 F]
  · intro i
    fin_cases i
    · exact lex_facing_dn F ε t hN1
    · exact lex_facing_dn F ε t hN5
    · exact lex_facing_dn F ε t hN2
    · exact lex_facing_dn F ε t hN2
  · intro i
    fin_cases i
    · exact lex_facing_up F ε t hN4
    · exact lexpos_n7 F ε t
    · exact lex_facing_up F ε t hN6
    · exact lex_facing_up F ε t hN3
  · obtain ⟨p, hp⟩ := huni
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-- **Lemma 2 (left outer regime, no depth hypothesis besides `z2 < z5`).**  `t` in
`(max(0, t6), min(t4, t8))`: rim `0-6-2-5` at the lex view; `z2(t) < z5(t)` holds in particular
at `t = t05` (`z5 = z0`, `[ID-W7-02]`). -/
theorem isRupert_of_w7_left (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : 0 < ⟪F.N 7, V012 x⟫) (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) {t : ℝ}
    (ht0 : 0 < t) (ht6 : t6 x < t) (ht4 : t < t4 x) (ht8 : t < t8 x)
    (U : zt x t 2 < zt x t 5) : IsRupert (univ.image x) := by
  have htk : t ≤ omega3 x := by linarith [t4_le_t2 hC, t2_lt_o3 hC]
  obtain ⟨_, h06⟩ := zt_ids F hO hC hL hR ht0.le htk
  set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw x 1 t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw_ne F one_ne_zero t (fun h => hne (r0625_inj h)) hij
  obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj
    (noTwoMax4L f (zlw_lt_of_zt_lt 1 t h06) (zlw_lt_of_zt_lt 1 t U))
  exact isRupert_rim0625 F hC ht0 ht6 ht4 ht8 ⟨p, hp⟩

/-- Corollary: T05 in the left outer regime, unconditionally Rupert. -/
theorem isRupert_of_T05_left (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : 0 < ⟪F.N 7, V012 x⟫) (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) {t : ℝ}
    (ht0 : 0 < t) (ht6 : t6 x < t) (ht4 : t < t4 x) (ht8 : t < t8 x)
    (h05 : zt x t 5 = zt x t 0) : IsRupert (univ.image x) := by
  have htk : t ≤ omega3 x := by linarith [t4_le_t2 hC, t2_lt_o3 hC]
  obtain ⟨h02, _⟩ := zt_ids F hO hC hL hR ht0.le htk
  exact isRupert_of_w7_left F hO hC hL hR ht0 ht6 ht4 ht8 (by rw [h05]; exact h02)

/-- Right outer regime rim `0-4-6-2`. -/
theorem isRupert_rim0462 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (ht2 : t2 x < t) (ht6 : t6 x < t) (hto : t < omega3 x) (ht8 : t < t8 x)
    (huni : ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
      zlw x ε t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) i) <
        zlw x ε t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) ∨
      zlw x ε t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) i) <
        zlw x ε t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4))) :
    IsRupert (univ.image x) := by
  have ht4 : t4 x < t := by linarith [t4_le_t2 hC]
  have hN3 : 0 < ⟪F.N 3, w7 x t⟫ := w7_f3_pos F (by linarith) (by linarith)
  have hN4 : ⟪F.N 4, w7 x t⟫ < 0 := w7_f4_neg F hC ht4
  have hN0 : ⟪F.N 0, w7 x t⟫ < 0 := w7_f0_neg F hto
  have hN5 : ⟪F.N 5, w7 x t⟫ < 0 := w7_f5_neg F t
  have hN2 : 0 < ⟪F.N 2, w7 x t⟫ := w7_f2_pos F hC ht2
  have hN8 : 0 < ⟪F.N 8, w7 x t⟫ := w7_f8_pos F ht8
  refine rimAny F (w7 x t) (w7v1 x ε) (w7v2 x) (w7_ne_zero F hN3) (by decide : 3 ≤ 4)
    ![0, 4, 6, 2] r0462_inj ![4, 4, 5, 0] ![3, 8, 7, 2] r0462_a_mem r0462_b_mem
    (-orientSign x) (neg_ne_zero.mpr (orientSign_ne_zero x)) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show -orientSign x * Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge04_34 F]
    · show -orientSign x * Minimality.det3 (x 6 - x 4) (F.N 4) (F.N 8) < 0
      linarith [edge46_48 F]
    · show -orientSign x * Minimality.det3 (x 2 - x 6) (F.N 5) (F.N 7) < 0
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, det3_neg_left]; linarith [edge26_57 F]
    · show -orientSign x * Minimality.det3 (x 0 - x 2) (F.N 0) (F.N 2) < 0
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, det3_neg_left]; linarith [edge02_02 F]
  · intro i
    fin_cases i
    · exact lex_facing_dn F ε t hN4
    · exact lex_facing_dn F ε t hN4
    · exact lex_facing_dn F ε t hN5
    · exact lex_facing_dn F ε t hN0
  · intro i
    fin_cases i
    · exact lex_facing_up F ε t hN3
    · exact lex_facing_up F ε t hN8
    · exact lexpos_n7 F ε t
    · exact lex_facing_up F ε t hN2
  · obtain ⟨p, hp⟩ := huni
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-- **Lemma 2 mirror (right outer regime).**  `t` in `(max(t2, t6), min(o3, t8))`, `z6(t) < z4(t)`
(holds at `t = t04`, `z4 = z0`). -/
theorem isRupert_of_w7_right (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : 0 < ⟪F.N 7, V012 x⟫) (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) {t : ℝ}
    (ht2 : t2 x < t) (ht6 : t6 x < t) (hto : t < omega3 x) (ht8 : t < t8 x)
    (U : zt x t 6 < zt x t 4) : IsRupert (univ.image x) := by
  have ht0 : 0 ≤ t := by linarith [t4_pos hC, t4_le_t2 hC]
  obtain ⟨h02, _⟩ := zt_ids F hO hC hL hR ht0 hto.le
  set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw x 1 t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw_ne F one_ne_zero t (fun h => hne (r0462_inj h)) hij
  obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj
    (noTwoMax4R f (zlw_lt_of_zt_lt 1 t U) (zlw_lt_of_zt_lt 1 t h02))
  exact isRupert_rim0462 F hC ht2 ht6 hto ht8 ⟨p, hp⟩

/-- Corollary: T04 in the right outer regime, unconditionally Rupert. -/
theorem isRupert_of_T04_right (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : 0 < ⟪F.N 7, V012 x⟫) (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) {t : ℝ}
    (ht2 : t2 x < t) (ht6 : t6 x < t) (hto : t < omega3 x) (ht8 : t < t8 x)
    (h04 : zt x t 4 = zt x t 0) : IsRupert (univ.image x) := by
  have ht0 : 0 ≤ t := by linarith [t4_pos hC, t4_le_t2 hC]
  obtain ⟨_, h06⟩ := zt_ids F hO hC hL hR ht0 hto.le
  exact isRupert_of_w7_right F hO hC hL hR ht2 ht6 hto ht8 (by rw [h04]; exact h06)

/-! ### 8. `[ID-W7-04]`, `[ID-T04-RIGHT]` -/

private theorem w7_inner_g (u : ℝ³) (t : ℝ) :
    ⟪u, w7 x t⟫ = ⟪u, x 0 - x 1⟫ + t * ⟪u, x 2 - x 1⟫ + (omega3 x - t) * ⟪u, x 6 - x 1⟫ := by
  simp [w7, inner_add_right, real_inner_smul_right]

private theorem z0_g (t : ℝ) :
    ⟪x 0 - x 1, w7 x t⟫ = Gm x 0 0 + t * Gm x 0 1 + (omega3 x - t) * Gm x 0 2 := by
  rw [w7_inner_g]
  simp only [Gm, frameGram, Matrix.of_apply, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem z2_g (t : ℝ) :
    ⟪x 2 - x 1, w7 x t⟫ = Gm x 0 1 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 := by
  have hs01 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 1) 0).symm
  rw [w7_inner_g]
  change Gm x 1 0 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 = _
  rw [hs01]

private theorem z6_g (t : ℝ) :
    ⟪x 6 - x 1, w7 x t⟫ = Gm x 0 2 + t * Gm x 1 2 + (omega3 x - t) * Gm x 2 2 := by
  have hs02 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 0).symm
  have hs12 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 1).symm
  rw [w7_inner_g]
  change Gm x 2 0 + t * Gm x 2 1 + (omega3 x - t) * Gm x 2 2 = _
  rw [hs02, hs12]

/-- `[ID-W7-04]`: `z4 - z0 = b (o4 z0 + z2) - c (z0 - z6)`, `x4 = (a, b, c)` in the frame. -/
theorem id_w7_04 (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    zt x t 4 - zt x t 0 =
      Yf x 4 1 * (omega4 x * zt x t 0 + zt x t 2) - Yf x 4 2 * (zt x t 0 - zt x t 6) := by
  have ho : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  unfold zt
  rw [frame_vec F 4]
  simp only [inner_add_left, real_inner_smul_left]
  linear_combination (-⟪x 0 - x 1, w7 x t⟫) * ho

/-- `[ID-T04-RIGHT]`: at `t = o3`,
`z4 - z0 = (a + b - 1) z0 - b s1 + c (g02 + o3 g12)`, `s1 = (g00 - g01) - o3 (g11 - g01)`. -/
theorem id_t04_right (F : S0xFac 9 s0x_S24 x) :
    zt x (omega3 x) 4 - zt x (omega3 x) 0 =
      (Yf x 4 0 + Yf x 4 1 - 1) * zt x (omega3 x) 0 -
        Yf x 4 1 * ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) +
        Yf x 4 2 * (Gm x 0 2 + omega3 x * Gm x 1 2) := by
  have ho : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  have h := id_w7_04 F (omega3 x)
  have e0 : zt x (omega3 x) 0 = Gm x 0 0 + omega3 x * Gm x 0 1 := by
    unfold zt; rw [z0_g]; ring
  have e2 : zt x (omega3 x) 2 = Gm x 0 1 + omega3 x * Gm x 1 1 := by
    unfold zt; rw [z2_g]; ring
  have e6 : zt x (omega3 x) 6 = Gm x 0 2 + omega3 x * Gm x 1 2 := by
    unfold zt; rw [z6_g]; ring
  rw [e0, e2, e6] at h
  rw [e0]
  linear_combination h + (Gm x 0 0 + omega3 x * Gm x 0 1) * ho

/-- **Consequence (i).**  `a + b <= 1` gives `z4(o3) < z0(o3)` (needs `N7 . V012 > 0`, `OB1`, `CbarIn`). -/
theorem z4_lt_z0_at_o3 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : 0 < ⟪F.N 7, V012 x⟫) (hab : Yf x 4 0 + Yf x 4 1 ≤ 1) :
    zt x (omega3 x) 4 < zt x (omega3 x) 0 := by
  have hZ : 0 < Gm x 0 0 + omega3 x * Gm x 0 1 :=
    ChainTails13.a342_box_pd_L F (boxL2_of_n7 F hO hC hL) hO hC
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hs1 : 0 < (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) := by
    have h := hL
    rw [n7_v012_eq F] at h
    exact pos_of_mul_pos_right h hk7.le
  have hb : 0 < Yf x 4 1 := ViewA.b4_pos F
  have hc : 0 < Yf x 4 2 := c4_pos' F
  have hk := hC.1
  have hg02 : Gm x 0 2 ≤ 0 := hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := hO.2.2
  have e0 : zt x (omega3 x) 0 = Gm x 0 0 + omega3 x * Gm x 0 1 := by
    unfold zt; rw [z0_g]; ring
  have h := id_t04_right F
  rw [e0] at h ⊢
  have t1 : (Yf x 4 0 + Yf x 4 1 - 1) * (Gm x 0 0 + omega3 x * Gm x 0 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hZ.le
  have t2 : 0 < Yf x 4 1 * ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) :=
    mul_pos hb hs1
  have t3 : Yf x 4 2 * (Gm x 0 2 + omega3 x * Gm x 1 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc.le (by nlinarith)
  linarith

end Minimality.W7Mid
