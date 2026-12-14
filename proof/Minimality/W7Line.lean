module

public import Minimality.W7Mid

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# W7Line: views on the whole line `w7(t)` of the 236-circle (A357, A359)

Scratch file.  A facing identities for all `t`; B `[ID-W7-2-POS]`, `[ID-W7-6-POS]`; C refinements of the outer
rims (endpoints `t = 0`, `t = o3`, 4-rim `0-4-6-2` with `z4 < z0 < z2`); D `-N7` tilt (level 2 = `-(E1 + E2)`):
rims `R3 = 0-4-3-2`, `R1 = 0-4-3-2-1`, `R2 = 0-4-6-3-2-1` (the reversed cycles of the spec).
-/

namespace Minimality.W7Line

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid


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

private theorem p3_pos2 (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem b3_pos2 (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 1 = oblX2 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 3) (by decide)

private theorem c3_pos2 (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 2 = oblX6 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)

theorem t6_lt_t8 (F : S0xFac 9 s0x_S24 x) : t6 x < t8 x := by
  have h := t8_sub_t6 F
  have : 0 < 1 / Yf x 3 0 := one_div_pos.mpr (p3_pos2 F)
  linarith

theorem t8_pos (F : S0xFac 9 s0x_S24 x) : 0 < t8 x := div_pos (b3_pos2 F) (p3_pos2 F)

theorem t6_lt_o3 (F : S0xFac 9 s0x_S24 x) : t6 x < omega3 x := by
  have h := omega3_mul_p' F
  have hp := p3_pos2 F
  have hc := c3_pos2 F
  unfold t6
  rw [div_lt_iff₀ hp]
  linarith

/-! ### A. Facing identities on `w7(t)`, all `t` -/

theorem w7_f0_eq (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 0, w7 x t⟫ = (-F.f 0 (x 6)) * (t - omega3 x) := by
  rw [w7_f0]; ring

theorem w7_f1_eq (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 1, w7 x t⟫ = (-F.f 1 (x 2)) * (-t) := by
  rw [w7_f1]; ring

theorem w7_f4_eq (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (t : ℝ) :
    ⟪F.N 4, w7 x t⟫ = (-F.f 4 (x 1)) * (1 + omega4 x) * (t4 x - t) := by
  have h4 : (1 + omega4 x) ≠ 0 := by linarith [hC.2.1]
  rw [w7_f4]; unfold t4; field_simp

theorem w7_f2_eq (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (t : ℝ) :
    ⟪F.N 2, w7 x t⟫ = (-F.f 2 (x 1)) * (1 + omega5 x) * (t - t2 x) := by
  have h5 : (1 + omega5 x) ≠ 0 := by linarith [hC.2.2.1]
  rw [w7_f2]; unfold t2; field_simp; ring

theorem w7_f0_pos (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : omega3 x < t) :
    0 < ⟪F.N 0, w7 x t⟫ := by
  rw [w7_f0_eq]
  exact mul_pos (neg_pos.mpr (F.neg 0 6 (by decide))) (by linarith)

theorem w7_f1_pos (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : t < 0) :
    0 < ⟪F.N 1, w7 x t⟫ := by
  rw [w7_f1_eq]
  exact mul_pos (neg_pos.mpr (F.neg 1 2 (by decide))) (by linarith)

theorem w7_f6_neg (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : t < t6 x) :
    ⟪F.N 6, w7 x t⟫ < 0 := by
  rw [w7_f6]
  exact mul_neg_of_pos_of_neg (neg_pos.mpr (F.neg 6 6 (by decide))) (by linarith)

theorem w7_f8_neg (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : t8 x < t) :
    ⟪F.N 8, w7 x t⟫ < 0 := by
  rw [w7_f8]
  exact mul_neg_of_pos_of_neg (neg_pos.mpr (F.neg 8 2 (by decide))) (by linarith)

/-! ### B. `[ID-W7-2-POS]`, `[ID-W7-6-POS]` -/

private theorem w7_inner_g2 (u : ℝ³) (t : ℝ) :
    ⟪u, w7 x t⟫ = ⟪u, x 0 - x 1⟫ + t * ⟪u, x 2 - x 1⟫ + (omega3 x - t) * ⟪u, x 6 - x 1⟫ := by
  simp [w7, inner_add_right, real_inner_smul_right]

private theorem z0_gm (t : ℝ) :
    ⟪x 0 - x 1, w7 x t⟫ = Gm x 0 0 + t * Gm x 0 1 + (omega3 x - t) * Gm x 0 2 := by
  rw [w7_inner_g2]
  simp only [Gm, frameGram, Matrix.of_apply, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem z2_gm (t : ℝ) :
    ⟪x 2 - x 1, w7 x t⟫ = Gm x 0 1 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 := by
  have hs01 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 1) 0).symm
  rw [w7_inner_g2]
  change Gm x 1 0 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 = _
  rw [hs01]

private theorem z6_gm (t : ℝ) :
    ⟪x 6 - x 1, w7 x t⟫ = Gm x 0 2 + t * Gm x 1 2 + (omega3 x - t) * Gm x 2 2 := by
  have hs02 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 0).symm
  have hs12 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 1).symm
  rw [w7_inner_g2]
  change Gm x 2 0 + t * Gm x 2 1 + (omega3 x - t) * Gm x 2 2 = _
  rw [hs02, hs12]

private theorem gm11_pos (F : S0xFac 9 s0x_S24 x) : 0 < Gm x 1 1 := by
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide))
  simpa [Gm, frameGram] using real_inner_self_pos.mpr h21

private theorem gm22_pos (F : S0xFac 9 s0x_S24 x) : 0 < Gm x 2 2 := by
  have h61 : x 6 - x 1 ≠ 0 := sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide))
  simpa [Gm, frameGram] using real_inner_self_pos.mpr h61

theorem zt_one (t : ℝ) : zt x t 1 = 0 := by simp [zt]

/-- Mirror form of `n7_v012_eq`: `N7' . V016 = (-f7'(x1)) s1'`, `s1' = (g00 - g02) - o3 (g22 - g02)`. -/
theorem n7R_v012_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ =
      (-(sym24 F).f 7 ((x ∘ pi24) 1)) *
        ((Gm x 0 0 - Gm x 0 2) - omega3 x * (Gm x 2 2 - Gm x 0 2)) := by
  rw [n7_v012_eq (sym24 F)]
  have e : (Gm (x ∘ pi24) 0 0 - Gm (x ∘ pi24) 0 1) -
      omega3 (x ∘ pi24) * (Gm (x ∘ pi24) 1 1 - Gm (x ∘ pi24) 0 1) =
      (Gm x 0 0 - Gm x 0 2) - omega3 x * (Gm x 2 2 - Gm x 0 2) := by
    rw [omega3_comp_pi24]; rfl
  rw [e]

/-- `[ID-W7-2-POS]`: `BoxL1`-type `N7 . V012 <= 0` (+ `OB1`, `CbarIn`): `z6(t) < 0 = z1(t) < z2(t)` for all `t > o3`. -/
theorem id_w7_2_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : ⟪F.N 7, V012 x⟫ ≤ 0) {t : ℝ} (ht : omega3 x < t) :
    zt x t 6 < 0 ∧ 0 < zt x t 2 := by
  obtain ⟨hA, _, hM, _⟩ := v012_pos_of_ob1 F hO
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  obtain ⟨hA', _, _, _⟩ := v012_pos_of_ob1 (sym24 F) hO'
  have hA'' : 0 < Gm x 2 2 - Gm x 0 2 := hA'
  have hg01 : Gm x 0 1 ≤ 0 := hO.1
  have hg02 : Gm x 0 2 ≤ 0 := hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := hO.2.2
  have ho3 : 0 < omega3 x := hC.1
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hs1 : (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ 0 := by
    rw [n7_v012_eq F] at hL
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hk7 hc]
  have hg11 : 0 < Gm x 1 1 := gm11_pos F
  have hg22 : 0 < Gm x 2 2 := gm22_pos F
  have key : 0 < Gm x 0 1 + omega3 x * Gm x 1 1 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hg11.le (neg_nonneg.mpr hs1), mul_nonpos_of_nonneg_of_nonpos hA.le hc]
  have e2 : zt x t 2 = (Gm x 0 1 + omega3 x * Gm x 1 1) + (t - omega3 x) * (Gm x 1 1 - Gm x 1 2) := by
    unfold zt; rw [z2_gm]; ring
  have e6 : zt x t 6 = (Gm x 0 2 + omega3 x * Gm x 1 2) + (t - omega3 x) * (Gm x 1 2 - Gm x 2 2) := by
    unfold zt; rw [z6_gm]; ring
  have hp1 : 0 < (t - omega3 x) * (Gm x 1 1 - Gm x 1 2) := mul_pos (by linarith) (by linarith)
  have hp2 : (t - omega3 x) * (Gm x 1 2 - Gm x 2 2) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hq : Gm x 0 2 + omega3 x * Gm x 1 2 ≤ 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ho3.le hg12]
  exact ⟨by rw [e6]; linarith, by rw [e2]; linarith⟩

/-- `[ID-W7-6-POS]` (pi24 mirror): `N7' . V016 <= 0`: `z2(t) < 0 = z1(t) < z6(t)` for all `t < 0`. -/
theorem id_w7_6_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hR : ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ ≤ 0) {t : ℝ} (ht : t < 0) :
    zt x t 2 < 0 ∧ 0 < zt x t 6 := by
  obtain ⟨hA, _, _, _⟩ := v012_pos_of_ob1 F hO
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  obtain ⟨hA', _, hM', _⟩ := v012_pos_of_ob1 (sym24 F) hO'
  have hA'' : 0 < Gm x 2 2 - Gm x 0 2 := hA'
  have hM'' : 0 < Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := hM'
  have hg01 : Gm x 0 1 ≤ 0 := hO.1
  have hg02 : Gm x 0 2 ≤ 0 := hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := hO.2.2
  have ho3 : 0 < omega3 x := hC.1
  have hk7 : 0 < -(sym24 F).f 7 ((x ∘ pi24) 1) := neg_pos.mpr ((sym24 F).neg 7 1 (by decide))
  have hs1 : (Gm x 0 0 - Gm x 0 2) - omega3 x * (Gm x 2 2 - Gm x 0 2) ≤ 0 := by
    rw [n7R_v012_eq F] at hR
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hk7 hc]
  have hg11 : 0 < Gm x 1 1 := gm11_pos F
  have hg22 : 0 < Gm x 2 2 := gm22_pos F
  have key : 0 < Gm x 0 2 + omega3 x * Gm x 2 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hg22.le (neg_nonneg.mpr hs1), mul_nonpos_of_nonneg_of_nonpos hA''.le hc]
  have e2 : zt x t 2 = (Gm x 0 1 + omega3 x * Gm x 1 2) + t * (Gm x 1 1 - Gm x 1 2) := by
    unfold zt; rw [z2_gm]; ring
  have e6 : zt x t 6 = (Gm x 0 2 + omega3 x * Gm x 2 2) + t * (Gm x 1 2 - Gm x 2 2) := by
    unfold zt; rw [z6_gm]; ring
  have hp1 : t * (Gm x 1 1 - Gm x 1 2) < 0 := mul_neg_of_neg_of_pos ht (by linarith)
  have hp2 : 0 < t * (Gm x 1 2 - Gm x 2 2) := mul_pos_of_neg_of_neg ht (by linarith)
  have hq : Gm x 0 1 + omega3 x * Gm x 1 2 ≤ 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ho3.le hg12]
  exact ⟨by rw [e2]; linarith, by rw [e6]; linarith⟩

/-- `z0(0) - z6(0) = s1'`: `N7' . V016 > 0` gives `z6(0) < z0(0)` (BoxR2 half only). -/
theorem z6_lt_z0_zero (F : S0xFac 9 s0x_S24 x)
    (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) : zt x 0 6 < zt x 0 0 := by
  have hk7 : 0 < -(sym24 F).f 7 ((x ∘ pi24) 1) := neg_pos.mpr ((sym24 F).neg 7 1 (by decide))
  rw [n7R_v012_eq F] at hR
  have hs := pos_of_mul_pos_right hR hk7.le
  have e0 : zt x 0 0 = Gm x 0 0 + omega3 x * Gm x 0 2 := by unfold zt; rw [z0_gm]; ring
  have e6 : zt x 0 6 = Gm x 0 2 + omega3 x * Gm x 2 2 := by unfold zt; rw [z6_gm]; ring
  rw [e0, e6]; linarith

/-- `z0(o3) - z2(o3) = s1`: `N7 . V012 < 0` gives `z0(o3) < z2(o3)`. -/
theorem z0_lt_z2_o3 (F : S0xFac 9 s0x_S24 x)
    (hL : ⟪F.N 7, V012 x⟫ < 0) : zt x (omega3 x) 0 < zt x (omega3 x) 2 := by
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  rw [n7_v012_eq F] at hL
  have hs : (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hk7.le hc]
  have e0 : zt x (omega3 x) 0 = Gm x 0 0 + omega3 x * Gm x 0 1 := by unfold zt; rw [z0_gm]; ring
  have e2 : zt x (omega3 x) 2 = Gm x 0 1 + omega3 x * Gm x 1 1 := by unfold zt; rw [z2_gm]; ring
  rw [e0, e2]; linarith

/-! ### C. Lex helpers, `-N7` tilt heights, cyclic order lemmas -/

/-- Heights at the lex view `(w7 t, eps (E1 - E2), -(E1 + E2))` (level 2 tilts `236` DOWN). -/
noncomputable def zlw2 (x : Fin 7 → ℝ³) (ε t : ℝ) (i : Fin 7) : Lex (ℝ × Lex (ℝ × ℝ)) :=
  zl (w7 x t) (w7v1 x ε) (-(w7v2 x)) (x i)

def UniAt {α : Type*} [LinearOrder α] {k : ℕ} (f : ZMod k → α) : Prop :=
  ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p → f i < f (i - 1) ∨ f i < f (i + 1)

theorem zlw2_lt_of_zt_lt (ε t : ℝ) {i j : Fin 7} (h : zt x t i < zt x t j) :
    zlw2 x ε t i < zlw2 x ε t j := by
  apply zl_lt_of_lt0
  unfold zt at h
  rw [inner_sub_left, inner_sub_left] at h
  linarith

theorem zlw2_eq0_lt1 {ε t : ℝ} {i j : Fin 7} (h0 : zt x t i = zt x t j)
    (h1 : ε * ⟪x i - x j, x 2 - x 6⟫ < 0) : zlw2 x ε t i < zlw2 x ε t j := by
  unfold zlw2
  apply zl_lt_of_eq0_lt1
  · unfold zt at h0; rw [inner_sub_left, inner_sub_left] at h0; linarith
  · have e : ⟪x i - x j, w7v1 x ε⟫ = ε * ⟪x i - x j, x 2 - x 6⟫ := by
      rw [w7v1, real_inner_smul_right]
    rw [inner_sub_left] at e
    linarith

theorem zlw2_ne (F : S0xFac 9 s0x_S24 x) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) {i j : Fin 7}
    (hij : i ≠ j) : zlw2 x ε t i ≠ zlw2 x ε t j := by
  intro h
  apply zlw_ne F hε t hij
  unfold zlw2 zl at h
  have h' := toLex_inj.mp h
  rw [Prod.mk.injEq] at h'
  have h'' := toLex_inj.mp h'.2
  rw [Prod.mk.injEq] at h''
  unfold zlw zl
  rw [h'.1, h''.1]
  have := neg_inj.mp (by simpa [inner_neg_right] using h''.2)
  rw [this]

theorem lexdn_gen (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) {k : Fin 9} (h : ⟪F.N k, u⟫ < 0) :
    LexPos3 (-⟪F.N k, u⟫) (-⟪F.N k, v1⟫) (-⟪F.N k, v2⟫) := Or.inl (neg_pos.mpr h)

theorem lexup_gen (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) {k : Fin 9} (h : 0 < ⟪F.N k, u⟫) :
    LexPos3 ⟪F.N k, u⟫ ⟪F.N k, v1⟫ ⟪F.N k, v2⟫ := Or.inl h

/-- `236` is DOWN at level 2 of the `-N7` view. -/
theorem lexdn_n7n (F : S0xFac 9 s0x_S24 x) (ε t : ℝ) :
    LexPos3 (-⟪F.N 7, w7 x t⟫) (-⟪F.N 7, w7v1 x ε⟫) (-⟪F.N 7, -(w7v2 x)⟫) :=
  Or.inr ⟨by rw [w7_f7 F t]; ring, Or.inr ⟨by rw [w7v1_n7 F ε]; ring,
    by rw [inner_neg_right, neg_neg]; exact w7v2_n7 F⟩⟩

theorem n1_v1 (F : S0xFac 9 s0x_S24 x) (ε : ℝ) : ⟪F.N 1, w7v1 x ε⟫ = ε * F.f 1 (x 2) := by
  rw [w7v1, real_inner_smul_right, F.inner_sub, F.zero 1 6 (by decide)]; ring

theorem n0_v1 (F : S0xFac 9 s0x_S24 x) (ε : ℝ) : ⟪F.N 0, w7v1 x ε⟫ = ε * (-F.f 0 (x 6)) := by
  rw [w7v1, real_inner_smul_right, F.inner_sub, F.zero 0 2 (by decide)]; ring

/-- At `t = 0` facet `016` is edge-on; level 1 (`eps > 0`) puts it DOWN. -/
theorem lexN1_zero (F : S0xFac 9 s0x_S24 x) {ε : ℝ} (hε : 0 < ε) :
    LexPos3 (-⟪F.N 1, w7 x 0⟫) (-⟪F.N 1, w7v1 x ε⟫) (-⟪F.N 1, w7v2 x⟫) :=
  Or.inr ⟨by rw [w7_f1 F 0]; ring,
    Or.inl (by rw [n1_v1]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hε (F.neg 1 2 (by decide))))⟩

/-- At `t = o3` facet `012` is edge-on; level 1 (`eps < 0`) puts it DOWN. -/
theorem lexN0_o3 (F : S0xFac 9 s0x_S24 x) {ε : ℝ} (hε : ε < 0) :
    LexPos3 (-⟪F.N 0, w7 x (omega3 x)⟫) (-⟪F.N 0, w7v1 x ε⟫) (-⟪F.N 0, w7v2 x⟫) :=
  Or.inr ⟨by rw [w7_f0 F]; ring,
    Or.inl (by
      rw [n0_v1]
      have := mul_pos_of_neg_of_neg hε (F.neg 0 6 (by decide))
      linarith)⟩

/-- 4-cycle `0 1 2 3`: `f 1 < f 0 < f 3` leaves only the adjacent maxima `2, 3`. -/
theorem noTwoMax4C {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (A : f 1 < f 0) (B : f 0 < f 3) :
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

/-- 5-cycle: `f 1 < f 0 < f 4 < f 3` leaves only the adjacent maxima `2, 3`. -/
theorem noTwoMax5A {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (A : f 1 < f 0) (B : f 0 < f 4)
    (C : f 4 < f 3) :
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
    | (exfalso; obtain ⟨a1, a2⟩ := hi; obtain ⟨b1, b2⟩ := hj; order)

/-- 5-cycle: `f 0 < f 1`, `f 4 < f 0`, and `f 3 < f 2 or f 1 < f 2`. -/
theorem noTwoMax5B {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (A : f 0 < f 1) (B : f 4 < f 0)
    (D : f 3 < f 2 ∨ f 1 < f 2) :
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
    | (exfalso; obtain ⟨a1, a2⟩ := hi; obtain ⟨b1, b2⟩ := hj; rcases D with d | d <;> order)

/-- 6-cycle: `f 2 < f 1 < f 0 < f 5 < f 4` leaves only the adjacent maxima `3, 4`. -/
theorem noTwoMax6 {α : Type*} [LinearOrder α] (f : ZMod 6 → α) (A : f 2 < f 1) (B : f 1 < f 0)
    (C : f 0 < f 5) (D : f 5 < f 4) :
    ∀ i j : ZMod 6, (f (i - 1) < f i ∧ f (i + 1) < f i) → (f (j - 1) < f j ∧ f (j + 1) < f j) →
      j = i ∨ j = i + 1 ∨ j = i - 1 := by
  have t : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  have e0 : (0 : ZMod 6) - 1 = 5 := by decide
  have e1 : (1 : ZMod 6) - 1 = 0 := by decide
  have e2 : (2 : ZMod 6) - 1 = 1 := by decide
  have e3 : (3 : ZMod 6) - 1 = 2 := by decide
  have e4 : (4 : ZMod 6) - 1 = 3 := by decide
  have e5 : (5 : ZMod 6) - 1 = 4 := by decide
  have f0 : (0 : ZMod 6) + 1 = 1 := by decide
  have f1 : (1 : ZMod 6) + 1 = 2 := by decide
  have f2 : (2 : ZMod 6) + 1 = 3 := by decide
  have f3 : (3 : ZMod 6) + 1 = 4 := by decide
  have f4 : (4 : ZMod 6) + 1 = 5 := by decide
  have f5 : (5 : ZMod 6) + 1 = 0 := by decide
  intro i j hi hj
  rcases t i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases t j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3, e4, e5, f0, f1, f2, f3, f4, f5] at hi hj ⊢ <;>
    first
    | decide
    | (exfalso; obtain ⟨a1, a2⟩ := hi; obtain ⟨b1, b2⟩ := hj; order)

/-! ### D. Rim data and rim bridges -/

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

private theorem rR3_inj : Function.Injective (![0, 4, 3, 2] : ZMod 4 → Fin 7) := by decide
private theorem rR3_a_mem : ∀ i : ZMod 4,
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem rR3_b_mem : ∀ i : ZMod 4,
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem rR1_inj : Function.Injective (![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) := by decide
private theorem rR1_a_mem : ∀ i : ZMod 5,
    (![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![4, 8, 7, 5, 1] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![4, 8, 7, 5, 1] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem rR1_b_mem : ∀ i : ZMod 5,
    (![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![3, 3, 6, 0, 0] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![3, 3, 6, 0, 0] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem rR2_inj : Function.Injective (![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) := by decide
private theorem rR2_a_mem : ∀ i : ZMod 6,
    (![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) i ∈
      s0x_S24 ((![4, 4, 7, 7, 5, 1] : ZMod 6 → Fin 9) i) ∧
    (![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) (i + 1 : ZMod 6) ∈
      s0x_S24 ((![4, 4, 7, 7, 5, 1] : ZMod 6 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem rR2_b_mem : ∀ i : ZMod 6,
    (![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) i ∈
      s0x_S24 ((![3, 8, 8, 6, 0, 0] : ZMod 6 → Fin 9) i) ∧
    (![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) (i + 1 : ZMod 6) ∈
      s0x_S24 ((![3, 8, 8, 6, 0, 0] : ZMod 6 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

/-- Left outer rim `0-6-2-5` with the facing of `016` as a hypothesis (so `t = 0` is allowed). -/
theorem isRupert_rim0625' (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (ht6 : t6 x < t) (ht4 : t < t4 x) (ht8 : t < t8 x)
    (hN1 : LexPos3 (-⟪F.N 1, w7 x t⟫) (-⟪F.N 1, w7v1 x ε⟫) (-⟪F.N 1, w7v2 x⟫))
    (huni : UniAt (fun i : ZMod 4 => zlw x ε t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i))) :
    IsRupert (univ.image x) := by
  have ht2 : t < t2 x := by linarith [t4_le_t2 hC]
  have hN3 : 0 < ⟪F.N 3, w7 x t⟫ := w7_f3_pos F (by linarith) (by linarith)
  have hN4 : 0 < ⟪F.N 4, w7 x t⟫ := w7_f4_pos F hC ht4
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
    · exact hN1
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

/-- Right outer rim `0-4-6-2` with the facing of `012` as a hypothesis (so `t = o3` is allowed). -/
theorem isRupert_rim0462' (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (ht2 : t2 x < t) (ht6 : t6 x < t) (ht8 : t < t8 x)
    (hN0 : LexPos3 (-⟪F.N 0, w7 x t⟫) (-⟪F.N 0, w7v1 x ε⟫) (-⟪F.N 0, w7v2 x⟫))
    (huni : UniAt (fun i : ZMod 4 => zlw x ε t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) i))) :
    IsRupert (univ.image x) := by
  have ht4 : t4 x < t := by linarith [t4_le_t2 hC]
  have hN3 : 0 < ⟪F.N 3, w7 x t⟫ := w7_f3_pos F (by linarith) (by linarith)
  have hN4 : ⟪F.N 4, w7 x t⟫ < 0 := w7_f4_neg F hC ht4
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
    · exact hN0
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

/-- Rim `R3 = 0-4-3-2` at the `-N7` view, `max(t2, t8) < t < o3`. -/
theorem isRupert_rimR3 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (ht2 : t2 x < t) (ht8 : t8 x < t) (hto : t < omega3 x) (hN3 : 0 < ⟪F.N 3, w7 x t⟫)
    (huni : UniAt (fun i : ZMod 4 => zlw2 x ε t ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i))) :
    IsRupert (univ.image x) := by
  have ht4 : t4 x < t := by linarith [t4_le_t2 hC]
  have ht6 : t6 x < t := by linarith [t6_lt_t8 F]
  have hN4 : ⟪F.N 4, w7 x t⟫ < 0 := w7_f4_neg F hC ht4
  have hN8 : ⟪F.N 8, w7 x t⟫ < 0 := w7_f8_neg F ht8
  have hN0 : ⟪F.N 0, w7 x t⟫ < 0 := w7_f0_neg F hto
  have hN6 : 0 < ⟪F.N 6, w7 x t⟫ := w7_f6_pos F ht6
  have hN2 : 0 < ⟪F.N 2, w7 x t⟫ := w7_f2_pos F hC ht2
  refine rimAny F (w7 x t) (w7v1 x ε) (-(w7v2 x)) (w7_ne_zero F hN3) (by decide : 3 ≤ 4)
    ![0, 4, 3, 2] rR3_inj ![4, 8, 7, 0] ![3, 3, 6, 2] rR3_a_mem rR3_b_mem
    (-orientSign x) (neg_ne_zero.mpr (orientSign_ne_zero x)) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show -orientSign x * Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge04_34 F]
    · show -orientSign x * Minimality.det3 (x 3 - x 4) (F.N 8) (F.N 3) < 0
      rw [show x 3 - x 4 = -(x 4 - x 3) by abel, det3_neg_left, det3_perm23]
      linarith [edge34_38 F]
    · show -orientSign x * Minimality.det3 (x 2 - x 3) (F.N 7) (F.N 6) < 0
      rw [show x 2 - x 3 = -(x 3 - x 2) by abel, det3_neg_left, det3_perm23]
      linarith [edge23_67 F]
    · show -orientSign x * Minimality.det3 (x 0 - x 2) (F.N 0) (F.N 2) < 0
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, det3_neg_left]; linarith [edge02_02 F]
  · intro i
    fin_cases i
    · exact lexdn_gen F _ _ _ hN4
    · exact lexdn_gen F _ _ _ hN8
    · exact lexdn_n7n F ε t
    · exact lexdn_gen F _ _ _ hN0
  · intro i
    fin_cases i
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN6
    · exact lexup_gen F _ _ _ hN2
  · obtain ⟨p, hp⟩ := huni
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-- Rim `R1 = 0-4-3-2-1` at the `-N7` view, `t > max(o3, t8)`. -/
theorem isRupert_rimR1 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (ht3 : omega3 x < t) (ht8 : t8 x < t) (hN3 : 0 < ⟪F.N 3, w7 x t⟫)
    (huni : UniAt (fun i : ZMod 5 => zlw2 x ε t ((![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) i))) :
    IsRupert (univ.image x) := by
  have ht4 : t4 x < t := by linarith [t4_le_t2 hC, t2_lt_o3 hC]
  have ht6 : t6 x < t := by linarith [t6_lt_t8 F]
  have ht0 : 0 < t := by linarith [hC.1]
  have hN4 : ⟪F.N 4, w7 x t⟫ < 0 := w7_f4_neg F hC ht4
  have hN8 : ⟪F.N 8, w7 x t⟫ < 0 := w7_f8_neg F ht8
  have hN5 : ⟪F.N 5, w7 x t⟫ < 0 := w7_f5_neg F t
  have hN1 : ⟪F.N 1, w7 x t⟫ < 0 := w7_f1_neg F ht0
  have hN0 : 0 < ⟪F.N 0, w7 x t⟫ := w7_f0_pos F ht3
  have hN6 : 0 < ⟪F.N 6, w7 x t⟫ := w7_f6_pos F ht6
  refine rimAny F (w7 x t) (w7v1 x ε) (-(w7v2 x)) (w7_ne_zero F hN3) (by decide : 3 ≤ 5)
    ![0, 4, 3, 2, 1] rR1_inj ![4, 8, 7, 5, 1] ![3, 3, 6, 0, 0] rR1_a_mem rR1_b_mem
    (-orientSign x) (neg_ne_zero.mpr (orientSign_ne_zero x)) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show -orientSign x * Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge04_34 F]
    · show -orientSign x * Minimality.det3 (x 3 - x 4) (F.N 8) (F.N 3) < 0
      rw [show x 3 - x 4 = -(x 4 - x 3) by abel, det3_neg_left, det3_perm23]
      linarith [edge34_38 F]
    · show -orientSign x * Minimality.det3 (x 2 - x 3) (F.N 7) (F.N 6) < 0
      rw [show x 2 - x 3 = -(x 3 - x 2) by abel, det3_neg_left, det3_perm23]
      linarith [edge23_67 F]
    · show -orientSign x * Minimality.det3 (x 1 - x 2) (F.N 5) (F.N 0) < 0
      rw [show x 1 - x 2 = -(x 2 - x 1) by abel, det3_neg_left, det3_perm23]
      linarith [edge12_05 F]
    · show -orientSign x * Minimality.det3 (x 0 - x 1) (F.N 1) (F.N 0) < 0
      rw [show x 0 - x 1 = -(x 1 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge01_01 F]
  · intro i
    fin_cases i
    · exact lexdn_gen F _ _ _ hN4
    · exact lexdn_gen F _ _ _ hN8
    · exact lexdn_n7n F ε t
    · exact lexdn_gen F _ _ _ hN5
    · exact lexdn_gen F _ _ _ hN1
  · intro i
    fin_cases i
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN6
    · exact lexup_gen F _ _ _ hN0
    · exact lexup_gen F _ _ _ hN0
  · obtain ⟨p, hp⟩ := huni
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-- Rim `R2 = 0-4-6-3-2-1` at the `-N7` view, `o3 < t < t8`. -/
theorem isRupert_rimR2 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (ht3 : omega3 x < t) (ht8 : t < t8 x)
    (huni : UniAt (fun i : ZMod 6 => zlw2 x ε t ((![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) i))) :
    IsRupert (univ.image x) := by
  have ht4 : t4 x < t := by linarith [t4_le_t2 hC, t2_lt_o3 hC]
  have ht6 : t6 x < t := by linarith [t6_lt_o3 F]
  have ht0 : 0 < t := by linarith [hC.1]
  have hN3 : 0 < ⟪F.N 3, w7 x t⟫ := w7_f3_pos F ht6.le ht8.le
  have hN4 : ⟪F.N 4, w7 x t⟫ < 0 := w7_f4_neg F hC ht4
  have hN8 : 0 < ⟪F.N 8, w7 x t⟫ := w7_f8_pos F ht8
  have hN5 : ⟪F.N 5, w7 x t⟫ < 0 := w7_f5_neg F t
  have hN1 : ⟪F.N 1, w7 x t⟫ < 0 := w7_f1_neg F ht0
  have hN0 : 0 < ⟪F.N 0, w7 x t⟫ := w7_f0_pos F ht3
  have hN6 : 0 < ⟪F.N 6, w7 x t⟫ := w7_f6_pos F ht6
  refine rimAny F (w7 x t) (w7v1 x ε) (-(w7v2 x)) (w7_ne_zero F hN3) (by decide : 3 ≤ 6)
    ![0, 4, 6, 3, 2, 1] rR2_inj ![4, 4, 7, 7, 5, 1] ![3, 8, 8, 6, 0, 0] rR2_a_mem rR2_b_mem
    (-orientSign x) (neg_ne_zero.mpr (orientSign_ne_zero x)) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show -orientSign x * Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge04_34 F]
    · show -orientSign x * Minimality.det3 (x 6 - x 4) (F.N 4) (F.N 8) < 0
      linarith [edge46_48 F]
    · show -orientSign x * Minimality.det3 (x 3 - x 6) (F.N 7) (F.N 8) < 0
      rw [show x 3 - x 6 = -(x 6 - x 3) by abel, det3_neg_left]; linarith [edge36_78 F]
    · show -orientSign x * Minimality.det3 (x 2 - x 3) (F.N 7) (F.N 6) < 0
      rw [show x 2 - x 3 = -(x 3 - x 2) by abel, det3_neg_left, det3_perm23]
      linarith [edge23_67 F]
    · show -orientSign x * Minimality.det3 (x 1 - x 2) (F.N 5) (F.N 0) < 0
      rw [show x 1 - x 2 = -(x 2 - x 1) by abel, det3_neg_left, det3_perm23]
      linarith [edge12_05 F]
    · show -orientSign x * Minimality.det3 (x 0 - x 1) (F.N 1) (F.N 0) < 0
      rw [show x 0 - x 1 = -(x 1 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge01_01 F]
  · intro i
    fin_cases i
    · exact lexdn_gen F _ _ _ hN4
    · exact lexdn_gen F _ _ _ hN4
    · exact lexdn_n7n F ε t
    · exact lexdn_n7n F ε t
    · exact lexdn_gen F _ _ _ hN5
    · exact lexdn_gen F _ _ _ hN1
  · intro i
    fin_cases i
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN8
    · exact lexup_gen F _ _ _ hN8
    · exact lexup_gen F _ _ _ hN6
    · exact lexup_gen F _ _ _ hN0
    · exact lexup_gen F _ _ _ hN0
  · obtain ⟨p, hp⟩ := huni
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-! ### E. Outer regimes (A357 1(c)) -/

/-- Left outer rim `0-6-2-5` at the lex view: only `z6 < z0` and `z2 < z5` are needed
(no box hypothesis, no `OB1`). -/
theorem isRupert_of_w7_left_lex (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (hε : ε ≠ 0) (ht0 : 0 < t) (ht6 : t6 x < t) (ht4 : t < t4 x) (ht8 : t < t8 x)
    (U6 : zlw x ε t 6 < zlw x ε t 0) (U2 : zlw x ε t 2 < zlw x ε t 5) :
    IsRupert (univ.image x) := by
  set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw x ε t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw_ne F hε t (fun h => hne (r0625_inj h)) hij
  exact isRupert_rim0625' F hC ht6 ht4 ht8 (lex_facing_dn F ε t (w7_f1_neg F ht0))
    (uni_of_noTwoMax (by decide) f hinj (noTwoMax4L f U6 U2))

/-- Level-0 form: `0 < t`, `z6 < z0`, `z2 < z5`. -/
theorem isRupert_of_w7_left_gen (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ}
    (ht0 : 0 < t) (ht6 : t6 x < t) (ht4 : t < t4 x) (ht8 : t < t8 x)
    (U6 : zt x t 6 < zt x t 0) (U2 : zt x t 2 < zt x t 5) : IsRupert (univ.image x) :=
  isRupert_of_w7_left_lex F hC (ε := 1) one_ne_zero ht0 ht6 ht4 ht8
    (zlw_lt_of_zt_lt 1 t U6) (zlw_lt_of_zt_lt 1 t U2)

/-- `t = 0` (valid when `t6 < 0`, i.e. `q < 1`): lex view `(w7 0, eps (E1 - E2), E1 + E2)`, `eps > 0`.
`z6(0) < z0(0)` comes from `N7' . V016 > 0`; only `z2 < z5` (lex) remains. -/
theorem isRupert_of_w7_zero_left (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) {ε : ℝ} (hε : 0 < ε) (ht6 : t6 x < 0)
    (U2 : zlw x ε 0 2 < zlw x ε 0 5) : IsRupert (univ.image x) := by
  have ht4 : (0 : ℝ) < t4 x := t4_pos hC
  have ht8 : (0 : ℝ) < t8 x := t8_pos F
  have U6 : zlw x ε 0 6 < zlw x ε 0 0 := zlw_lt_of_zt_lt ε 0 (z6_lt_z0_zero F hR)
  set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw x ε 0 ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw_ne F hε.ne' 0 (fun h => hne (r0625_inj h)) hij
  exact isRupert_rim0625' F hC ht6 ht4 ht8 (lexN1_zero F hε)
    (uni_of_noTwoMax (by decide) f hinj (noTwoMax4L f U6 U2))

/-- Level-0 form of the `t = 0` lemma. -/
theorem isRupert_of_w7_zero_left_zt (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hR : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) (ht6 : t6 x < 0)
    (U2 : zt x 0 2 < zt x 0 5) : IsRupert (univ.image x) :=
  isRupert_of_w7_zero_left F hC hR (ε := 1) one_pos ht6 (zlw_lt_of_zt_lt 1 0 U2)

/-- Right outer rim `0-4-6-2`: `z4 < z0 < z2` suffices (no other hypothesis). -/
theorem isRupert_of_w7_right_lex (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (hε : ε ≠ 0) (ht2 : t2 x < t) (ht6 : t6 x < t) (hto : t < omega3 x) (ht8 : t < t8 x)
    (U4 : zlw x ε t 4 < zlw x ε t 0) (U0 : zlw x ε t 0 < zlw x ε t 2) :
    IsRupert (univ.image x) := by
  set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw x ε t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw_ne F hε t (fun h => hne (r0462_inj h)) hij
  exact isRupert_rim0462' F hC ht2 ht6 ht8 (lex_facing_dn F ε t (w7_f0_neg F hto))
    (uni_of_noTwoMax (by decide) f hinj (noTwoMax4C f U4 U0))

/-- Tie form: `z4 = z0 < z2` at `t` in the right outer regime, slope `<x4 - x0, E1 - E2> != 0`. -/
theorem isRupert_of_T04_right_alt (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ}
    (ht2 : t2 x < t) (ht6 : t6 x < t) (hto : t < omega3 x) (ht8 : t < t8 x)
    (h04 : zt x t 4 = zt x t 0) (hD : ⟪x 4 - x 0, x 2 - x 6⟫ ≠ 0)
    (h02 : zt x t 0 < zt x t 2) : IsRupert (univ.image x) := by
  obtain ⟨ε, hε, hεD⟩ := exists_sign_eps hD
  exact isRupert_of_w7_right_lex F hC hε ht2 ht6 hto ht8 (zlw_eq0_lt1 h04 hεD)
    (zlw_lt_of_zt_lt ε t h02)

/-- `t = o3` (valid when `o3 < t8`, i.e. `r < 1`), lex level 1 `eps (E1 - E2)` with `eps < 0`
(`t` slightly below `o3`); `z0(o3) < z2(o3)` is the hypothesis `hs` (it follows from `N7 . V012 < 0`,
see `z0_lt_z2_o3`). -/
theorem isRupert_of_w7_omega3_right (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε : ℝ}
    (hε : ε < 0) (ht8 : omega3 x < t8 x)
    (hs : zt x (omega3 x) 0 < zt x (omega3 x) 2)
    (U4 : zlw x ε (omega3 x) 4 < zlw x ε (omega3 x) 0) : IsRupert (univ.image x) := by
  set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw x ε (omega3 x) ((![0, 4, 6, 2] : ZMod 4 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw_ne F hε.ne (omega3 x) (fun h => hne (r0462_inj h)) hij
  exact isRupert_rim0462' F hC (t2_lt_o3 hC) (t6_lt_o3 F) ht8 (lexN0_o3 F hε)
    (uni_of_noTwoMax (by decide) f hinj
      (noTwoMax4C f U4 (zlw_lt_of_zt_lt ε (omega3 x) hs)))

/-- `t = o3`, strict `N7 . V012 < 0` form: only `z4(o3) < z0(o3)` and `o3 < t8` are needed. -/
theorem isRupert_of_w7_omega3_right_N7 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hL : ⟪F.N 7, V012 x⟫ < 0) (ht8 : omega3 x < t8 x)
    (U4 : zt x (omega3 x) 4 < zt x (omega3 x) 0) : IsRupert (univ.image x) :=
  isRupert_of_w7_omega3_right F hC (ε := -1) (by norm_num) ht8 (z0_lt_z2_o3 F hL)
    (zlw_lt_of_zt_lt (-1) (omega3 x) U4)

/-! ### F. The `-N7` tilt: `R3`, `R1`, `R2` (A359 3) -/

theorem isRupert_of_R3_lex (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ} (hε : ε ≠ 0)
    (ht2 : t2 x < t) (ht8 : t8 x < t) (hto : t < omega3 x) (hN3 : 0 < ⟪F.N 3, w7 x t⟫)
    (U4 : zlw2 x ε t 4 < zlw2 x ε t 0) (U0 : zlw2 x ε t 0 < zlw2 x ε t 2) :
    IsRupert (univ.image x) := by
  set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw2 x ε t ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw2_ne F hε t (fun h => hne (rR3_inj h)) hij
  exact isRupert_rimR3 F hC ht2 ht8 hto hN3
    (uni_of_noTwoMax (by decide) f hinj (noTwoMax4C f U4 U0))

/-- **Lemma T04_R3.**  `max(t2, t8) < t < o3`, `N3 . w7 > 0`, tie `z4 = z0`, slope `<x4 - x0, E1 - E2> != 0`,
`z0 < z2`: Rupert (rim `0-4-3-2`; no `z3` hypothesis, no `OB1`, no box). -/
theorem isRupert_of_T04_R3 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ}
    (ht2 : t2 x < t) (ht8 : t8 x < t) (hto : t < omega3 x) (hN3 : 0 < ⟪F.N 3, w7 x t⟫)
    (h04 : zt x t 4 = zt x t 0) (hD : ⟪x 4 - x 0, x 2 - x 6⟫ ≠ 0)
    (h02 : zt x t 0 < zt x t 2) : IsRupert (univ.image x) := by
  obtain ⟨ε, hε, hεD⟩ := exists_sign_eps hD
  exact isRupert_of_R3_lex F hC hε ht2 ht8 hto hN3 (zlw2_eq0_lt1 h04 hεD)
    (zlw2_lt_of_zt_lt ε t h02)

theorem isRupert_of_R1a_lex (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ} (hε : ε ≠ 0)
    (ht3 : omega3 x < t) (ht8 : t8 x < t) (hN3 : 0 < ⟪F.N 3, w7 x t⟫)
    (U4 : zlw2 x ε t 4 < zlw2 x ε t 0) (U01 : zlw2 x ε t 0 < zlw2 x ε t 1)
    (U12 : zlw2 x ε t 1 < zlw2 x ε t 2) : IsRupert (univ.image x) := by
  set f : ZMod 5 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw2 x ε t ((![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw2_ne F hε t (fun h => hne (rR1_inj h)) hij
  exact isRupert_rimR1 F hC ht3 ht8 hN3
    (uni_of_noTwoMax (by decide) f hinj (noTwoMax5A f U4 U01 U12))

theorem isRupert_of_R1b_lex (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ} (hε : ε ≠ 0)
    (ht3 : omega3 x < t) (ht8 : t8 x < t) (hN3 : 0 < ⟪F.N 3, w7 x t⟫)
    (U04 : zlw2 x ε t 0 < zlw2 x ε t 4) (U10 : zlw2 x ε t 1 < zlw2 x ε t 0)
    (D : zlw2 x ε t 2 < zlw2 x ε t 3 ∨ zlw2 x ε t 4 < zlw2 x ε t 3) :
    IsRupert (univ.image x) := by
  set f : ZMod 5 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw2 x ε t ((![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw2_ne F hε t (fun h => hne (rR1_inj h)) hij
  exact isRupert_rimR1 F hC ht3 ht8 hN3
    (uni_of_noTwoMax (by decide) f hinj (noTwoMax5B f U04 U10 D))

/-- **Lemma T04_R1.**  `t > max(o3, t8)`, `N3 . w7 > 0`, `N7 . V012 <= 0` (BoxL1, `n_7` half), tie `z4 = z0`,
slope `<x4 - x0, E1 - E2> != 0`, and `z0 < 0`, or `0 < z0` with `z0 < z3` or `z2 < z3`.
(`z0 = 0` is not covered by the spec's trichotomy; it is excluded here.) -/
theorem isRupert_of_T04_R1 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : ⟪F.N 7, V012 x⟫ ≤ 0) {t : ℝ} (ht3 : omega3 x < t) (ht8 : t8 x < t)
    (hN3 : 0 < ⟪F.N 3, w7 x t⟫) (h04 : zt x t 4 = zt x t 0)
    (hD : ⟪x 4 - x 0, x 2 - x 6⟫ ≠ 0)
    (hc : zt x t 0 < 0 ∨ (0 < zt x t 0 ∧ (zt x t 0 < zt x t 3 ∨ zt x t 2 < zt x t 3))) :
    IsRupert (univ.image x) := by
  obtain ⟨_, h12⟩ := id_w7_2_pos F hO hC hL ht3
  have hz1 : zt x t 1 = 0 := zt_one t
  obtain ⟨ε, hε, hεD⟩ := exists_sign_eps hD
  rcases hc with h | ⟨h, h'⟩
  · exact isRupert_of_R1a_lex F hC hε ht3 ht8 hN3 (zlw2_eq0_lt1 h04 hεD)
      (zlw2_lt_of_zt_lt ε t (by rw [hz1]; exact h))
      (zlw2_lt_of_zt_lt ε t (by rw [hz1]; exact h12))
  · have e : ⟪x 0 - x 4, x 2 - x 6⟫ = -⟪x 4 - x 0, x 2 - x 6⟫ := by
      rw [inner_sub_left, inner_sub_left]; ring
    have hεD' : (-ε) * ⟪x 0 - x 4, x 2 - x 6⟫ < 0 := by rw [e]; nlinarith
    refine isRupert_of_R1b_lex F hC (neg_ne_zero.mpr hε) ht3 ht8 hN3
      (zlw2_eq0_lt1 h04.symm hεD')
      (zlw2_lt_of_zt_lt (-ε) t (by rw [hz1]; exact h)) ?_
    rcases h' with h' | h'
    · exact Or.inr (zlw2_lt_of_zt_lt (-ε) t (by rw [h04]; exact h'))
    · exact Or.inl (zlw2_lt_of_zt_lt (-ε) t h')

theorem isRupert_of_R2_lex (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ} (hε : ε ≠ 0)
    (ht3 : omega3 x < t) (ht8 : t < t8 x)
    (U64 : zlw2 x ε t 6 < zlw2 x ε t 4) (U40 : zlw2 x ε t 4 < zlw2 x ε t 0)
    (U01 : zlw2 x ε t 0 < zlw2 x ε t 1) (U12 : zlw2 x ε t 1 < zlw2 x ε t 2) :
    IsRupert (univ.image x) := by
  set f : ZMod 6 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw2 x ε t ((![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw2_ne F hε t (fun h => hne (rR2_inj h)) hij
  exact isRupert_rimR2 F hC ht3 ht8
    (uni_of_noTwoMax (by decide) f hinj (noTwoMax6 f U64 U40 U01 U12))

/-- **Lemma T04_R2.**  `o3 < t < t8` (so `N3 > 0` is automatic), `N7 . V012 <= 0`, tie `z4 = z0`,
slope `!= 0`, `z6 < z0 < 0`. -/
theorem isRupert_of_T04_R2 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL : ⟪F.N 7, V012 x⟫ ≤ 0) {t : ℝ} (ht3 : omega3 x < t) (ht8 : t < t8 x)
    (h04 : zt x t 4 = zt x t 0) (hD : ⟪x 4 - x 0, x 2 - x 6⟫ ≠ 0)
    (h60 : zt x t 6 < zt x t 0) (h0 : zt x t 0 < 0) : IsRupert (univ.image x) := by
  obtain ⟨_, h12⟩ := id_w7_2_pos F hO hC hL ht3
  have hz1 : zt x t 1 = 0 := zt_one t
  obtain ⟨ε, hε, hεD⟩ := exists_sign_eps hD
  exact isRupert_of_R2_lex F hC hε ht3 ht8 (zlw2_lt_of_zt_lt ε t (by rw [h04]; exact h60))
    (zlw2_eq0_lt1 h04 hεD) (zlw2_lt_of_zt_lt ε t (by rw [hz1]; exact h0))
    (zlw2_lt_of_zt_lt ε t (by rw [hz1]; exact h12))

end Minimality.W7Line
