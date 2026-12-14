module

public import Minimality.W7Line

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# W6Circle: the facet-235 circle `w6(u) = (x3 - x2) - u (x5 - x2)` (A362)

Scratch file.  1 facing identities; 2 `z5 - z2 = <b,b> (alpha - u)`; 3 rim bridges and the main lemma on
`u in (0, 1)`; 4 the view `u = 0` (= `w7 (t6)`, both 235 and 236 edge-on).
-/

namespace Minimality.W6Circle

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line

/-! ### 0. Copies of the private rim-facing bridge of `W7Mid` (private there) -/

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

private theorem det3_perm23 (e u v : ℝ³) :
    Minimality.det3 e v u = -Minimality.det3 e u v := by
  simp only [Minimality.det3_expand]; ring

variable {x : Fin 7 → ℝ³}

private theorem w6_p3_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

/-! ### 1. The line `w6(u)` and the facing identities -/

/-- The 235-circle line: `w6(u) = (x3 - x2) - u (x5 - x2)`. -/
noncomputable def w6 (x : Fin 7 → ℝ³) (u : ℝ) : ℝ³ := (x 3 - x 2) - u • (x 5 - x 2)

theorem w6_inner (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (u : ℝ) :
    ⟪F.N k, w6 x u⟫ = (F.f k (x 3) - F.f k (x 2)) - u * (F.f k (x 5) - F.f k (x 2)) := by
  rw [w6, inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

/-- `235` is edge-on along the whole line. -/
theorem w6_f6 (F : S0xFac 9 s0x_S24 x) (u : ℝ) : ⟪F.N 6, w6 x u⟫ = 0 := by
  rw [w6_inner, F.zero 6 3 (by decide), F.zero 6 2 (by decide), F.zero 6 5 (by decide)]; ring

/-- `025`: constant. -/
theorem w6_f2 (F : S0xFac 9 s0x_S24 x) (u : ℝ) : ⟪F.N 2, w6 x u⟫ = F.f 2 (x 3) := by
  rw [w6_inner, F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring

/-- `025` is always DOWN. -/
theorem w6_f2_neg (F : S0xFac 9 s0x_S24 x) (u : ℝ) : ⟪F.N 2, w6 x u⟫ < 0 := by
  rw [w6_f2]; exact F.neg 2 3 (by decide)

/-- `0345`. -/
theorem w6_f3 (F : S0xFac 9 s0x_S24 x) (u : ℝ) :
    ⟪F.N 3, w6 x u⟫ = (1 - u) * (-F.f 3 (x 2)) := by
  rw [w6_inner, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; ring

theorem w6_f3_pos (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hu : u < 1) : 0 < ⟪F.N 3, w6 x u⟫ := by
  rw [w6_f3]; exact mul_pos (by linarith) (neg_pos.mpr (F.neg 3 2 (by decide)))

theorem w6_f3_neg (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hu : 1 < u) : ⟪F.N 3, w6 x u⟫ < 0 := by
  rw [w6_f3]; exact mul_neg_of_neg_of_pos (by linarith) (neg_pos.mpr (F.neg 3 2 (by decide)))

/-- `236`. -/
theorem w6_f7 (F : S0xFac 9 s0x_S24 x) (u : ℝ) : ⟪F.N 7, w6 x u⟫ = u * (-F.f 7 (x 5)) := by
  rw [w6_inner, F.zero 7 3 (by decide), F.zero 7 2 (by decide)]; ring

theorem w6_f7_pos (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hu : 0 < u) : 0 < ⟪F.N 7, w6 x u⟫ := by
  rw [w6_f7]; exact mul_pos hu (neg_pos.mpr (F.neg 7 5 (by decide)))

theorem w6_f7_neg (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hu : u < 0) : ⟪F.N 7, w6 x u⟫ < 0 := by
  rw [w6_f7]; exact mul_neg_of_neg_of_pos hu (neg_pos.mpr (F.neg 7 5 (by decide)))

/-- `346`. -/
theorem w6_f8 (F : S0xFac 9 s0x_S24 x) (u : ℝ) :
    ⟪F.N 8, w6 x u⟫ = (1 - u) * (-F.f 8 (x 2)) + u * (-F.f 8 (x 5)) := by
  rw [w6_inner, F.zero 8 3 (by decide)]; ring

/-- `346` is UP on `[0, 1]`. -/
theorem w6_f8_pos (F : S0xFac 9 s0x_S24 x) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 < ⟪F.N 8, w6 x u⟫ := by
  rw [w6_f8]
  have a := neg_pos.mpr (F.neg 8 2 (by decide))
  have b := neg_pos.mpr (F.neg 8 5 (by decide))
  rcases eq_or_lt_of_le h1 with h | h
  · subst h; nlinarith
  · nlinarith [mul_pos (sub_pos.mpr h) a, mul_nonneg h0 b.le]

/-- Vertex coordinates of facet values: `f_t(x_i) - f_t(x_1)` in the frame `E0, E1, E2`. -/
theorem w6_fexp (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) + Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have h := congrArg (fun v => ⟪F.N t, v⟫) (frame_vec F i)
  simp only [F.inner_sub, inner_add_right, real_inner_smul_right] at h
  linarith

/-- `012` in frame coordinates: `f_0(x6) (r - u f)` (DOWN iff `r > u f`, as `f_0(x6) < 0`). -/
theorem w6_f0_frame (F : S0xFac 9 s0x_S24 x) (u : ℝ) :
    ⟪F.N 0, w6 x u⟫ = F.f 0 (x 6) * (Yf x 3 2 - u * Yf x 5 2) := by
  have h3 := w6_fexp F 0 3
  have h5 := w6_fexp F 0 5
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at h3 h5
  rw [w6_inner, F.zero 0 2 (by decide)]
  linear_combination h3 - u * h5

/-- `126` in frame coordinates: `f_5(x0) (p - u d)`. -/
theorem w6_f5_frame (F : S0xFac 9 s0x_S24 x) (u : ℝ) :
    ⟪F.N 5, w6 x u⟫ = F.f 5 (x 0) * (Yf x 3 0 - u * Yf x 5 0) := by
  have h3 := w6_fexp F 5 3
  have h5 := w6_fexp F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h3 h5
  rw [w6_inner, F.zero 5 2 (by decide)]
  linear_combination h3 - u * h5

/-- `016` in frame coordinates: `f_1(x2) ((q - 1) - u (e - 1))`. -/
theorem w6_f1_frame (F : S0xFac 9 s0x_S24 x) (u : ℝ) :
    ⟪F.N 1, w6 x u⟫ = F.f 1 (x 2) * ((Yf x 3 1 - 1) - u * (Yf x 5 1 - 1)) := by
  have h3 := w6_fexp F 1 3
  have h5 := w6_fexp F 1 5
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at h3 h5
  rw [w6_inner]
  linear_combination h3 - u * h5

private theorem w6_f4_21 (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
  have h4 := w6_fexp F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4
  have hb := (ViewA.b4_pos F).ne'
  have ho4 := ViewA.omega4_mul_b F
  change omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 at ho4
  apply mul_left_cancel₀ hb
  linear_combination -h4 + (-F.f 4 (x 1)) * ho4

/-- `046`: `N4 . w6(u) = (-f_4(x1)) (1 + o4) p (t4 - t6) + u (-f_4(x5) - (1 + o4)(-f_4(x1)))`
(DOWN at `u = 0` iff `t4 < t6`). -/
theorem w6_f4_t (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (u : ℝ) :
    ⟪F.N 4, w6 x u⟫ = (-F.f 4 (x 1)) * ((1 + omega4 x) * Yf x 3 0 * (t4 x - t6 x)) +
      u * (-F.f 4 (x 5) - (1 + omega4 x) * (-F.f 4 (x 1))) := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have hp := (w6_p3_pos F).ne'
  have ho3 := omega3_mul_p' F
  have hT : (1 + omega4 x) * Yf x 3 0 * (t4 x - t6 x) =
      (1 + omega3 x) * Yf x 3 0 - (1 + omega4 x) * (Yf x 3 1 - 1) := by
    unfold t4 t6; field_simp
  have h3 := w6_fexp F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h3
  have h21 := w6_f4_21 F
  rw [w6_inner, hT]
  linear_combination h3 + (Yf x 3 1 - 1 + u) * h21 - (-F.f 4 (x 1)) * ho3

/-! ### 2. `[ID-W6-25]`: `z5 - z2 = <b,b> (alpha - u)` -/

/-- Height `z_i(u) = <x i - x 1, w6(u)>`. -/
noncomputable def zt6 (x : Fin 7 → ℝ³) (u : ℝ) (i : Fin 7) : ℝ := ⟪x i - x 1, w6 x u⟫

/-- `alpha = <x3 - x2, x5 - x2> / <x5 - x2, x5 - x2>`. -/
noncomputable def alpha6 (x : Fin 7 → ℝ³) : ℝ :=
  ⟪x 3 - x 2, x 5 - x 2⟫ / ⟪x 5 - x 2, x 5 - x 2⟫

theorem x5_sub_x2_ne (F : S0xFac 9 s0x_S24 x) : x 5 - x 2 ≠ 0 := by
  intro h
  have := Minimality.H24.SAT.inj_of_fac F (sub_eq_zero.mp h)
  exact absurd this (by decide)

theorem zt6_5_sub_2 (F : S0xFac 9 s0x_S24 x) (u : ℝ) :
    zt6 x u 5 - zt6 x u 2 = ⟪x 5 - x 2, x 5 - x 2⟫ * (alpha6 x - u) := by
  have hb : ⟪x 5 - x 2, x 5 - x 2⟫ ≠ 0 := (real_inner_self_pos.mpr (x5_sub_x2_ne F)).ne'
  have e : zt6 x u 5 - zt6 x u 2 = ⟪x 5 - x 2, w6 x u⟫ := by
    unfold zt6
    rw [← inner_sub_left, show x 5 - x 1 - (x 2 - x 1) = x 5 - x 2 by abel]
  rw [e, w6, inner_sub_right, real_inner_smul_right, real_inner_comm (x 3 - x 2) (x 5 - x 2),
    alpha6]
  field_simp

/-- `U2` for free: `z2 < z5` whenever `u < alpha`. -/
theorem zt6_2_lt_5 (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hu : u < alpha6 x) :
    zt6 x u 2 < zt6 x u 5 := by
  have h := zt6_5_sub_2 F u
  have hb : 0 < ⟪x 5 - x 2, x 5 - x 2⟫ := real_inner_self_pos.mpr (x5_sub_x2_ne F)
  nlinarith [mul_pos hb (sub_pos.mpr hu)]

/-! ### 3. Lex view `(w6 u, x2 - x1, x6 - x1)` and the rim bridges -/

/-- Lex heights at `(w6 u, E1, E2)` (`E1 = x2 - x1` tilts `235` UP: `N6 . E1 = -f_6(x1) > 0`). -/
noncomputable def zl6 (x : Fin 7 → ℝ³) (u : ℝ) (i : Fin 7) : Lex (ℝ × Lex (ℝ × ℝ)) :=
  zl (w6 x u) (x 2 - x 1) (x 6 - x 1) (x i)

theorem zl6_lt_of_zt6_lt {u : ℝ} {i j : Fin 7} (h : zt6 x u i < zt6 x u j) :
    zl6 x u i < zl6 x u j := by
  apply zl_lt_of_lt0
  unfold zt6 at h
  rw [inner_sub_left, inner_sub_left] at h
  linarith

theorem w6_frame (F : S0xFac 9 s0x_S24 x) (u : ℝ) :
    w6 x u = (Yf x 3 0 - u * Yf x 5 0) • (x 0 - x 1) +
      ((Yf x 3 1 - 1) - u * (Yf x 5 1 - 1)) • (x 2 - x 1) +
      (Yf x 3 2 - u * Yf x 5 2) • (x 6 - x 1) := by
  have h3 := frame_vec F 3
  have h5 := frame_vec F 5
  have e : w6 x u = (x 3 - x 1) - (x 2 - x 1) - u • ((x 5 - x 1) - (x 2 - x 1)) := by
    unfold w6; module
  rw [e, h3, h5]; module

theorem w6_ne_zero (F : S0xFac 9 s0x_S24 x) (u : ℝ) : w6 x u ≠ 0 := by
  intro h0
  have := w6_f2_neg F u
  rw [h0, inner_zero_right] at this
  exact lt_irrefl _ this

/-- The lex heights are injective as soon as `N5 . w6(u) < 0` (i.e. `u < p / d`). -/
theorem zl6_ne (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hN5 : ⟪F.N 5, w6 x u⟫ < 0) {i j : Fin 7}
    (hij : i ≠ j) : zl6 x u i ≠ zl6 x u j := by
  intro h
  apply hij
  apply Minimality.H24.SAT.inj_of_fac F
  unfold zl6 zl at h
  have h' := toLex_inj.mp h
  rw [Prod.mk.injEq] at h'
  have h'' := toLex_inj.mp h'.2
  rw [Prod.mk.injEq] at h''
  have e0 : ⟪x i - x j, w6 x u⟫ = 0 := by rw [inner_sub_left, h'.1]; ring
  have e1 : ⟪x i - x j, x 2 - x 1⟫ = 0 := by rw [inner_sub_left, h''.1]; ring
  have e2 : ⟪x i - x j, x 6 - x 1⟫ = 0 := by rw [inner_sub_left, h''.2]; ring
  set p := x i - x j with hpdef
  have hc0 : Yf x 3 0 - u * Yf x 5 0 ≠ 0 := by
    intro h0
    have := w6_f5_frame F u
    rw [h0, mul_zero] at this
    linarith
  have ew : ⟪p, w6 x u⟫ = (Yf x 3 0 - u * Yf x 5 0) * ⟪p, x 0 - x 1⟫ +
      ((Yf x 3 1 - 1) - u * (Yf x 5 1 - 1)) * ⟪p, x 2 - x 1⟫ +
      (Yf x 3 2 - u * Yf x 5 2) * ⟪p, x 6 - x 1⟫ := by
    rw [w6_frame F u]
    simp only [inner_add_right, real_inner_smul_right]
  rw [ew, e1, e2] at e0
  have P0 : ⟪p, x 0 - x 1⟫ = 0 := by
    rcases mul_eq_zero.mp (show (Yf x 3 0 - u * Yf x 5 0) * ⟪p, x 0 - x 1⟫ = 0 by linarith) with h0 | h0
    · exact absurd h0 hc0
    · exact h0
  have hp : p = (Yf x i 0 - Yf x j 0) • (x 0 - x 1) + (Yf x i 1 - Yf x j 1) • (x 2 - x 1) +
      (Yf x i 2 - Yf x j 2) • (x 6 - x 1) := by
    have e1' := frame_vec F i
    have e2' := frame_vec F j
    calc p = (x i - x 1) - (x j - x 1) := by rw [hpdef]; abel
      _ = _ := by rw [e1', e2']; module
  have hpp : ⟪p, p⟫ = 0 := by
    calc ⟪p, p⟫ = ⟪p, (Yf x i 0 - Yf x j 0) • (x 0 - x 1) + (Yf x i 1 - Yf x j 1) • (x 2 - x 1) +
        (Yf x i 2 - Yf x j 2) • (x 6 - x 1)⟫ := by rw [← hp]
      _ = 0 := by
        simp only [inner_add_right, real_inner_smul_right, P0, e1, e2]; ring
  have := inner_self_eq_zero.mp hpp
  rw [hpdef] at this
  exact sub_eq_zero.mp this

/-- Facing lex data: `235` UP at level 1. -/
theorem w6_lexup6 (F : S0xFac 9 s0x_S24 x) (u : ℝ) :
    LexPos3 ⟪F.N 6, w6 x u⟫ ⟪F.N 6, x 2 - x 1⟫ ⟪F.N 6, x 6 - x 1⟫ := by
  refine Or.inr ⟨w6_f6 F u, Or.inl ?_⟩
  rw [F.inner_sub, F.zero 6 2 (by decide)]
  have := F.neg 6 1 (by decide)
  linarith

/-- Generic 5-rim `0-4-6-2-5` bridge (facings as lex hypotheses). -/
theorem w6_bridge5 (F : S0xFac 9 s0x_S24 x) (u₀ v₁ v₂ : ℝ³) (hu₀ : u₀ ≠ 0)
    (h4 : LexPos3 (-⟪F.N 4, u₀⟫) (-⟪F.N 4, v₁⟫) (-⟪F.N 4, v₂⟫))
    (h5 : LexPos3 (-⟪F.N 5, u₀⟫) (-⟪F.N 5, v₁⟫) (-⟪F.N 5, v₂⟫))
    (h2 : LexPos3 (-⟪F.N 2, u₀⟫) (-⟪F.N 2, v₁⟫) (-⟪F.N 2, v₂⟫))
    (h3 : LexPos3 ⟪F.N 3, u₀⟫ ⟪F.N 3, v₁⟫ ⟪F.N 3, v₂⟫)
    (h8 : LexPos3 ⟪F.N 8, u₀⟫ ⟪F.N 8, v₁⟫ ⟪F.N 8, v₂⟫)
    (h7 : LexPos3 ⟪F.N 7, u₀⟫ ⟪F.N 7, v₁⟫ ⟪F.N 7, v₂⟫)
    (h6 : LexPos3 ⟪F.N 6, u₀⟫ ⟪F.N 6, v₁⟫ ⟪F.N 6, v₂⟫)
    (huni : ∃ p : ZMod 5, ∀ i : ZMod 5, i ≠ p →
      zl u₀ v₁ v₂ (x ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i)) <
        zl u₀ v₁ v₂ (x ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i - 1 : ZMod 5))) ∨
      zl u₀ v₁ v₂ (x ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i)) <
        zl u₀ v₁ v₂ (x ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i + 1 : ZMod 5)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u₀ v₁ v₂ hu₀ (by decide : 3 ≤ 5)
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
    · exact h4
    · exact h4
    · exact h5
    · exact h2
    · exact h2
  · intro i
    fin_cases i
    · exact h3
    · exact h8
    · exact h7
    · exact h6
    · exact h3
  · obtain ⟨p, hp⟩ := huni
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-- Generic 4-rim `0-6-2-5` bridge (facings as lex hypotheses). -/
theorem w6_bridge4 (F : S0xFac 9 s0x_S24 x) (u₀ v₁ v₂ : ℝ³) (hu₀ : u₀ ≠ 0)
    (h1 : LexPos3 (-⟪F.N 1, u₀⟫) (-⟪F.N 1, v₁⟫) (-⟪F.N 1, v₂⟫))
    (h5 : LexPos3 (-⟪F.N 5, u₀⟫) (-⟪F.N 5, v₁⟫) (-⟪F.N 5, v₂⟫))
    (h2 : LexPos3 (-⟪F.N 2, u₀⟫) (-⟪F.N 2, v₁⟫) (-⟪F.N 2, v₂⟫))
    (h4 : LexPos3 ⟪F.N 4, u₀⟫ ⟪F.N 4, v₁⟫ ⟪F.N 4, v₂⟫)
    (h7 : LexPos3 ⟪F.N 7, u₀⟫ ⟪F.N 7, v₁⟫ ⟪F.N 7, v₂⟫)
    (h6 : LexPos3 ⟪F.N 6, u₀⟫ ⟪F.N 6, v₁⟫ ⟪F.N 6, v₂⟫)
    (h3 : LexPos3 ⟪F.N 3, u₀⟫ ⟪F.N 3, v₁⟫ ⟪F.N 3, v₂⟫)
    (huni : ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
      zl u₀ v₁ v₂ (x ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i)) <
        zl u₀ v₁ v₂ (x ((![0, 6, 2, 5] : ZMod 4 → Fin 7) (i - 1 : ZMod 4))) ∨
      zl u₀ v₁ v₂ (x ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i)) <
        zl u₀ v₁ v₂ (x ((![0, 6, 2, 5] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u₀ v₁ v₂ hu₀ (by decide : 3 ≤ 4)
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
    · exact h1
    · exact h5
    · exact h2
    · exact h2
  · intro i
    fin_cases i
    · exact h4
    · exact h7
    · exact h6
    · exact h3
  · obtain ⟨p, hp⟩ := huni
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-! ### 3b. The main lemma on `u in (0, 1)` -/

/-- **Main lemma (a), lex form.**  `u in (0,1)`, `N5 . w6 < 0`, `N4 . w6 < 0`: the 5-rim `0-4-6-2-5` at the lex
view `(w6 u, x2 - x1, x6 - x1)` (tilt `+N6`) is Rupert as soon as `z6 < z4`, `z2 < z5`, `z4 < z0 or z5 < z0`.
(`N1` is not used by this rim.) -/
theorem isRupert_of_w6_mid_a_lex (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hN5 : ⟪F.N 5, w6 x u⟫ < 0) (hN4 : ⟪F.N 4, w6 x u⟫ < 0)
    (U1 : zl6 x u 6 < zl6 x u 4) (U2 : zl6 x u 2 < zl6 x u 5)
    (U3 : zl6 x u 4 < zl6 x u 0 ∨ zl6 x u 5 < zl6 x u 0) :
    IsRupert (univ.image x) := by
  set f : ZMod 5 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zl6 x u ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zl6_ne F hN5 (fun h => hne (r04625_inj h)) hij
  obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj (noTwoMax5 f U1 U2 U3)
  exact w6_bridge5 F (w6 x u) (x 2 - x 1) (x 6 - x 1) (w6_ne_zero F u)
    (lexdn_gen F _ _ _ hN4) (lexdn_gen F _ _ _ hN5) (lexdn_gen F _ _ _ (w6_f2_neg F u))
    (lexup_gen F _ _ _ (w6_f3_pos F hu1)) (lexup_gen F _ _ _ (w6_f8_pos F hu0.le hu1.le))
    (lexup_gen F _ _ _ (w6_f7_pos F hu0)) (w6_lexup6 F u) ⟨p, hp⟩

/-- **Main lemma (b), lex form.**  `N4 . w6 > 0`: the 4-rim `0-6-2-5` (x4 ejected), `z6 < z0`, `z2 < z5`. -/
theorem isRupert_of_w6_mid_b_lex (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hN1 : ⟪F.N 1, w6 x u⟫ < 0) (hN5 : ⟪F.N 5, w6 x u⟫ < 0) (hN4 : 0 < ⟪F.N 4, w6 x u⟫)
    (U6 : zl6 x u 6 < zl6 x u 0) (U2 : zl6 x u 2 < zl6 x u 5) :
    IsRupert (univ.image x) := by
  set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zl6 x u ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zl6_ne F hN5 (fun h => hne (r0625_inj h)) hij
  obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj (noTwoMax4L f U6 U2)
  exact w6_bridge4 F (w6 x u) (x 2 - x 1) (x 6 - x 1) (w6_ne_zero F u)
    (lexdn_gen F _ _ _ hN1) (lexdn_gen F _ _ _ hN5) (lexdn_gen F _ _ _ (w6_f2_neg F u))
    (lexup_gen F _ _ _ hN4) (lexup_gen F _ _ _ (w6_f7_pos F hu0)) (w6_lexup6 F u)
    (lexup_gen F _ _ _ (w6_f3_pos F hu1)) ⟨p, hp⟩

/-- **Main lemma (a), level-0 form** (`A362` sec. 3 (a)): `u < alpha` replaces `U2`. -/
theorem isRupert_of_w6_mid_a (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hN5 : ⟪F.N 5, w6 x u⟫ < 0) (hN4 : ⟪F.N 4, w6 x u⟫ < 0) (hα : u < alpha6 x)
    (U1 : zt6 x u 6 < zt6 x u 4) (U3 : zt6 x u 4 < zt6 x u 0 ∨ zt6 x u 5 < zt6 x u 0) :
    IsRupert (univ.image x) :=
  isRupert_of_w6_mid_a_lex F hu0 hu1 hN5 hN4 (zl6_lt_of_zt6_lt U1)
    (zl6_lt_of_zt6_lt (zt6_2_lt_5 F hα)) (U3.imp zl6_lt_of_zt6_lt zl6_lt_of_zt6_lt)

/-- **Main lemma (b), level-0 form**: `u < alpha`, `z6 < z0`. -/
theorem isRupert_of_w6_mid_b (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hN1 : ⟪F.N 1, w6 x u⟫ < 0) (hN5 : ⟪F.N 5, w6 x u⟫ < 0) (hN4 : 0 < ⟪F.N 4, w6 x u⟫)
    (hα : u < alpha6 x) (U6 : zt6 x u 6 < zt6 x u 0) : IsRupert (univ.image x) :=
  isRupert_of_w6_mid_b_lex F hu0 hu1 hN1 hN5 hN4 (zl6_lt_of_zt6_lt U6)
    (zl6_lt_of_zt6_lt (zt6_2_lt_5 F hα))

/-- **`isRupert_of_w6_mid`** (A362 sec. 3), both cases in one statement. -/
theorem isRupert_of_w6_mid (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hN1 : ⟪F.N 1, w6 x u⟫ < 0) (hN5 : ⟪F.N 5, w6 x u⟫ < 0) (hα : u < alpha6 x)
    (h : (⟪F.N 4, w6 x u⟫ < 0 ∧ zt6 x u 6 < zt6 x u 4 ∧
            (zt6 x u 4 < zt6 x u 0 ∨ zt6 x u 5 < zt6 x u 0)) ∨
         (0 < ⟪F.N 4, w6 x u⟫ ∧ zt6 x u 6 < zt6 x u 0)) :
    IsRupert (univ.image x) := by
  rcases h with ⟨h4, U1, U3⟩ | ⟨h4, U6⟩
  · exact isRupert_of_w6_mid_a F hu0 hu1 hN5 h4 hα U1 U3
  · exact isRupert_of_w6_mid_b F hu0 hu1 hN1 hN5 h4 hα U6

/-! ### 4. The view `u = 0`: `w6 0 = x3 - x2 = p w7(t6)`, quadrant `(+N6, +N7)` -/

theorem w6_zero_eq (F : S0xFac 9 s0x_S24 x) : w6 x 0 = Yf x 3 0 • w7 x (t6 x) := by
  rw [← x3_sub_x2 F]; simp [w6]

theorem n6_w7v1 (F : S0xFac 9 s0x_S24 x) (ε : ℝ) :
    ⟪F.N 6, w7v1 x ε⟫ = ε * (-F.f 6 (x 6)) := by
  rw [w7v1, real_inner_smul_right, F.inner_sub, F.zero 6 2 (by decide)]; ring

/-- `235` and `236` both edge-on at `w7 (t6)`; level 1 `eps (x2 - x6)` puts `235` UP, level 2 puts `236` UP. -/
theorem w7_lexup6_t6 (F : S0xFac 9 s0x_S24 x) {ε : ℝ} (hε : 0 < ε) :
    LexPos3 ⟪F.N 6, w7 x (t6 x)⟫ ⟪F.N 6, w7v1 x ε⟫ ⟪F.N 6, w7v2 x⟫ := by
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · rw [w7_f6]; ring
  · rw [n6_w7v1]; exact mul_pos hε (neg_pos.mpr (F.neg 6 6 (by decide)))

/-- Case `t4 < t6` (046 DOWN at `u = 0`): the 5-rim `0-4-6-2-5` at `(w7 t6, eps (E1 - E2), E1 + E2)`. -/
theorem isRupert_of_w6_zero_a_lex (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε : ℝ} (hε : 0 < ε)
    (h46 : t4 x < t6 x) (h62 : t6 x < t2 x)
    (U1 : zlw x ε (t6 x) 6 < zlw x ε (t6 x) 4) (U2 : zlw x ε (t6 x) 2 < zlw x ε (t6 x) 5)
    (U3 : zlw x ε (t6 x) 4 < zlw x ε (t6 x) 0 ∨ zlw x ε (t6 x) 5 < zlw x ε (t6 x) 0) :
    IsRupert (univ.image x) := by
  have h68 := t6_lt_t8 F
  set f : ZMod 5 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw x ε (t6 x) ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw_ne F hε.ne' (t6 x) (fun h => hne (r04625_inj h)) hij
  obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj (noTwoMax5 f U1 U2 U3)
  have hN3 : 0 < ⟪F.N 3, w7 x (t6 x)⟫ := w7_f3_pos F le_rfl h68.le
  exact w6_bridge5 F (w7 x (t6 x)) (w7v1 x ε) (w7v2 x) (w7_ne_zero F hN3)
    (lexdn_gen F _ _ _ (w7_f4_neg F hC h46)) (lexdn_gen F _ _ _ (w7_f5_neg F _))
    (lexdn_gen F _ _ _ (w7_f2_neg F hC h62)) (lexup_gen F _ _ _ hN3)
    (lexup_gen F _ _ _ (w7_f8_pos F h68)) (lexpos_n7 F ε _) (w7_lexup6_t6 F hε) ⟨p, hp⟩

/-- Level-0 form of the previous lemma. -/
theorem isRupert_of_w6_zero_a (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h46 : t4 x < t6 x) (h62 : t6 x < t2 x)
    (U1 : zt x (t6 x) 6 < zt x (t6 x) 4) (U2 : zt x (t6 x) 2 < zt x (t6 x) 5)
    (U3 : zt x (t6 x) 4 < zt x (t6 x) 0 ∨ zt x (t6 x) 5 < zt x (t6 x) 0) :
    IsRupert (univ.image x) :=
  isRupert_of_w6_zero_a_lex F hC (ε := 1) one_pos h46 h62 (zlw_lt_of_zt_lt 1 _ U1)
    (zlw_lt_of_zt_lt 1 _ U2) (U3.imp (zlw_lt_of_zt_lt 1 _) (zlw_lt_of_zt_lt 1 _))

/-- 4-cycle `0 1 2 3` with `f 1 < f 0` (so `1` is no maximum): unimodal as soon as `f 2 < f 3`, or
`f 2 < f 1`, or `f 0 < f 3` (only `0, 2` both maxima fails). -/
theorem noTwoMax4S {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (A : f 1 < f 0)
    (B : f 2 < f 3 ∨ f 2 < f 1 ∨ f 0 < f 3) :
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
    | (exfalso; obtain ⟨a1, a2⟩ := hi; obtain ⟨b1, b2⟩ := hj; rcases B with b | b | b <;> order)

/-- Case `0 < t6 < t4` (046 UP at `u = 0`, `q > 1`): the 4-rim `0-6-2-5` at `(w7 t6, eps (E1 - E2), E1 + E2)`.
Given `z6 < z0`, unimodal iff NOT (`0` and `2` both maxima), i.e. `z2 < z5` or `z2 < z6` or `z0 < z5`. -/
theorem isRupert_of_w6_zero_b_lex (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε : ℝ} (hε : 0 < ε)
    (h0 : 0 < t6 x) (h64 : t6 x < t4 x)
    (U6 : zlw x ε (t6 x) 6 < zlw x ε (t6 x) 0)
    (U : zlw x ε (t6 x) 2 < zlw x ε (t6 x) 5 ∨ zlw x ε (t6 x) 2 < zlw x ε (t6 x) 6 ∨
         zlw x ε (t6 x) 0 < zlw x ε (t6 x) 5) :
    IsRupert (univ.image x) := by
  have h68 := t6_lt_t8 F
  have h62 : t6 x < t2 x := by linarith [t4_le_t2 hC]
  set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zlw x ε (t6 x) ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zlw_ne F hε.ne' (t6 x) (fun h => hne (r0625_inj h)) hij
  obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj (noTwoMax4S f U6 U)
  have hN3 : 0 < ⟪F.N 3, w7 x (t6 x)⟫ := w7_f3_pos F le_rfl h68.le
  exact w6_bridge4 F (w7 x (t6 x)) (w7v1 x ε) (w7v2 x) (w7_ne_zero F hN3)
    (lexdn_gen F _ _ _ (w7_f1_neg F h0)) (lexdn_gen F _ _ _ (w7_f5_neg F _))
    (lexdn_gen F _ _ _ (w7_f2_neg F hC h62)) (lexup_gen F _ _ _ (w7_f4_pos F hC h64))
    (lexpos_n7 F ε _) (w7_lexup6_t6 F hε) (lexup_gen F _ _ _ hN3) ⟨p, hp⟩

end Minimality.W6Circle
