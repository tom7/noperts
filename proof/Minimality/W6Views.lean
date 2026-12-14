module

public import Minimality.W6Circle

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# W6Views: the named views F7(-,-), F3(-,-), F8(-,-) on the facet-235 circle (A364 sec. 1)

Scratch file.  View `(w6 x u, x 1 - x 3, x 6 - x 1)`: level 1 `x1 - x3` puts every facet of `{235, 236, 346, 0345}`
(all contain `x3`, none contains `x1`) strictly DOWN, so the two facets that are edge-on at `w6 x u` can both be
tilted down.
-/

namespace Minimality.W6Views

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle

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
private theorem det3_perm23 (e u v : ℝ³) :
    Minimality.det3 e v u = -Minimality.det3 e u v := by
  simp only [Minimality.det3_expand]; ring


variable {x : Fin 7 → ℝ³}

private theorem yf3_0_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem yf3_2_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 2 = oblX6 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)

private theorem det3_rev (p q : ℝ³) (u v : ℝ³) :
    Minimality.det3 (p - q) u v = -Minimality.det3 (q - p) u v := by
  rw [← neg_sub q p, det3_neg_left]

macro "edgeTac " E:term : tactic => `(tactic|
  first
  | linarith [$E]
  | (rw [det3_perm23]; linarith [$E])
  | (rw [det3_rev]; linarith [$E])
  | (rw [det3_rev, det3_perm23]; linarith [$E]))

/-- Lex height of vertex `i` at the view `(w6 x u, x 1 - x 3, x 6 - x 1)`. -/
noncomputable abbrev zv (x : Fin 7 → ℝ³) (u : ℝ) (i : Fin 7) : Lex (ℝ × Lex (ℝ × ℝ)) :=
  zl (w6 x u) (x 1 - x 3) (x 6 - x 1) (x i)

/-- No two non-adjacent strict local maxima on a cycle (the hypothesis of `uni_of_noTwoMax`). -/
def NoTwoMaxC {α : Type*} [LinearOrder α] {n : ℕ} (f : ZMod n → α) : Prop :=
  ∀ i j : ZMod n, (f (i - 1) < f i ∧ f (i + 1) < f i) → (f (j - 1) < f j ∧ f (j + 1) < f j) →
    j = i ∨ j = i + 1 ∨ j = i - 1

/-- A 4-cycle with no alternation (`AltQuad`) has no two non-adjacent maxima. -/
theorem noTwoMaxC4 {α : Type*} [LinearOrder α] (f : ZMod 4 → α)
    (h : ¬ ((f 3 < f 0 ∧ f 1 < f 0 ∧ f 3 < f 2 ∧ f 1 < f 2) ∨
            (f 0 < f 1 ∧ f 2 < f 1 ∧ f 0 < f 3 ∧ f 2 < f 3))) : NoTwoMaxC f := by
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
    | (exfalso; apply h; obtain ⟨a1, a2⟩ := hi; obtain ⟨b1, b2⟩ := hj; tauto)

/-- A 5-cycle in which no `i` and `i + 2` are both strict local maxima has no two non-adjacent maxima. -/
theorem noTwoMaxC5 {α : Type*} [LinearOrder α] (f : ZMod 5 → α)
    (h : ∀ i : ZMod 5, ¬ ((f (i - 1) < f i ∧ f (i + 1) < f i) ∧
      (f (i + 2 - 1) < f (i + 2) ∧ f (i + 2 + 1) < f (i + 2)))) : NoTwoMaxC f := by
  have key : ∀ i j : ZMod 5, j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ i = j + 2 := by decide
  intro i j hi hj
  rcases key i j with h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)
  · subst h1; exact absurd ⟨hi, hj⟩ (h i)
  · subst h1; exact absurd ⟨hj, hi⟩ (h j)

/-- Tilt: a facet through `x3`, not through `x1`, that is edge-on at `u0` is DOWN at level 1 (`x1 - x3`). -/
theorem tilt_dn (F : S0xFac 9 s0x_S24 x) (u : ℝ) {k : Fin 9} (hk3 : 3 ∈ s0x_S24 k)
    (hk1 : 1 ∉ s0x_S24 k) (h0 : ⟪F.N k, w6 x u⟫ = 0) (v₂ : ℝ³) :
    LexPos3 (-⟪F.N k, w6 x u⟫) (-⟪F.N k, x 1 - x 3⟫) (-⟪F.N k, v₂⟫) := by
  refine Or.inr ⟨by rw [h0]; simp, Or.inl ?_⟩
  rw [F.inner_sub, F.zero k 3 hk3]
  have := F.neg k 1 hk1
  linarith

theorem n7_zero (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, w6 x 0⟫ = 0 := by rw [w6_f7]; ring

theorem n3_one (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, w6 x 1⟫ = 0 := by rw [w6_f3]; ring

theorem n0_w6_neg0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, w6 x 0⟫ < 0 := by
  rw [w6_f0_frame]
  have := yf3_2_pos F
  exact mul_neg_of_neg_of_pos (F.neg 0 6 (by decide)) (by simpa using this)

theorem n5_w6_neg0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, w6 x 0⟫ < 0 := by
  rw [w6_f5_frame]
  have := yf3_0_pos F
  exact mul_neg_of_neg_of_pos (F.neg 5 0 (by decide)) (by simpa using this)

theorem w6_zero_eq' : w6 x 0 = x 3 - x 2 := by simp [w6]

theorem w6_one_eq : w6 x 1 = x 3 - x 5 := by simp [w6]

/-- Rim bridge at the view `(w6 x u, x 1 - x 3, x 6 - x 1)`, unimodality in the form the bridge takes. -/
theorem rim_of_zv (F : S0xFac 9 s0x_S24 x) (u : ℝ) (hu₀ : w6 x u ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (σ : ℝ) (hσ : σ ≠ 0)
    (hrim : ∀ i : ZMod k,
      σ * Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) < 0)
    (hfaceA : ∀ i : ZMod k, LexPos3 (-⟪F.N (a i), w6 x u⟫) (-⟪F.N (a i), x 1 - x 3⟫)
      (-⟪F.N (a i), x 6 - x 1⟫))
    (hfaceB : ∀ i : ZMod k, LexPos3 ⟪F.N (b i), w6 x u⟫ ⟪F.N (b i), x 1 - x 3⟫
      ⟪F.N (b i), x 6 - x 1⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      zv x u (r i) < zv x u (r (i - 1)) ∨ zv x u (r i) < zv x u (r (i + 1))) :
    IsRupert (univ.image x) := by
  refine rimAny F (w6 x u) (x 1 - x 3) (x 6 - x 1) hu₀ hk r hr_inj a b ha_mem hb_mem σ hσ hrim
    hfaceA hfaceB ?_
  obtain ⟨p, hp⟩ := huni
  refine ⟨p, fun i hi => ?_⟩
  rcases hp i hi with h | h
  · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
  · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

private theorem isRupert_F7_rimA_inj : Function.Injective (![0, 5, 3, 6] : ZMod 4 → Fin 7) := by decide

theorem isRupert_F7_rimA (F : S0xFac 9 s0x_S24 x) (hN1 : ⟪F.N 1, w6 x 0⟫ < 0) (hN4 : 0 < ⟪F.N 4, w6 x 0⟫) 
    (huni : ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
      zv x 0 ((![0, 5, 3, 6] : ZMod 4 → Fin 7) i) < zv x 0 ((![0, 5, 3, 6] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) ∨
      zv x 0 ((![0, 5, 3, 6] : ZMod 4 → Fin 7) i) < zv x 0 ((![0, 5, 3, 6] : ZMod 4 → Fin 7) (i + 1 : ZMod 4))) :
    IsRupert (univ.image x) := by
  refine rim_of_zv F 0 (w6_ne_zero F 0) (by decide : 3 ≤ 4) (![0, 5, 3, 6] : ZMod 4 → Fin 7) isRupert_F7_rimA_inj
    (![2, 6, 7, 1] : ZMod 4 → Fin 9) (![3, 3, 8, 4] : ZMod 4 → Fin 9)
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ huni
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 5 - x 0) (F.N 2) (F.N 3) < 0
      edgeTac (edge05_23 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      edgeTac (edge35_36 F)
    · show (orientSign x) * Minimality.det3 (x 6 - x 3) (F.N 7) (F.N 8) < 0
      edgeTac (edge36_78 F)
    · show (orientSign x) * Minimality.det3 (x 0 - x 6) (F.N 1) (F.N 4) < 0
      edgeTac (edge06_14 F)
  · intro i; fin_cases i
    · exact lexdn_gen F _ _ _ (w6_f2_neg F 0)
    · exact tilt_dn F 0 (by decide) (by decide) (w6_f6 F 0) _
    · exact tilt_dn F 0 (by decide) (by decide) (n7_zero F) _
    · exact lexdn_gen F _ _ _ hN1
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ (w6_f3_pos F (by norm_num))
    · exact lexup_gen F _ _ _ (w6_f3_pos F (by norm_num))
    · exact lexup_gen F _ _ _ (w6_f8_pos F le_rfl zero_le_one)
    · exact lexup_gen F _ _ _ hN4

theorem isRupert_F7_rimA_ntm (F : S0xFac 9 s0x_S24 x) (hN1 : ⟪F.N 1, w6 x 0⟫ < 0) (hN4 : 0 < ⟪F.N 4, w6 x 0⟫) 
    (hinj : Function.Injective (fun i : ZMod 4 => zv x 0 ((![0, 5, 3, 6] : ZMod 4 → Fin 7) i)))
    (hn : NoTwoMaxC (fun i : ZMod 4 => zv x 0 ((![0, 5, 3, 6] : ZMod 4 → Fin 7) i))) :
    IsRupert (univ.image x) :=
  isRupert_F7_rimA F hN1 hN4 (uni_of_noTwoMax (by decide) _ hinj hn)

private theorem isRupert_F7_rimB_inj : Function.Injective (![0, 5, 3, 6, 1] : ZMod 5 → Fin 7) := by decide

theorem isRupert_F7_rimB (F : S0xFac 9 s0x_S24 x) (hN1 : 0 < ⟪F.N 1, w6 x 0⟫) 
    (huni : ∃ p : ZMod 5, ∀ i : ZMod 5, i ≠ p →
      zv x 0 ((![0, 5, 3, 6, 1] : ZMod 5 → Fin 7) i) < zv x 0 ((![0, 5, 3, 6, 1] : ZMod 5 → Fin 7) (i - 1 : ZMod 5)) ∨
      zv x 0 ((![0, 5, 3, 6, 1] : ZMod 5 → Fin 7) i) < zv x 0 ((![0, 5, 3, 6, 1] : ZMod 5 → Fin 7) (i + 1 : ZMod 5))) :
    IsRupert (univ.image x) := by
  refine rim_of_zv F 0 (w6_ne_zero F 0) (by decide : 3 ≤ 5) (![0, 5, 3, 6, 1] : ZMod 5 → Fin 7) isRupert_F7_rimB_inj
    (![2, 6, 7, 5, 0] : ZMod 5 → Fin 9) (![3, 3, 8, 1, 1] : ZMod 5 → Fin 9)
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ huni
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 5 - x 0) (F.N 2) (F.N 3) < 0
      edgeTac (edge05_23 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      edgeTac (edge35_36 F)
    · show (orientSign x) * Minimality.det3 (x 6 - x 3) (F.N 7) (F.N 8) < 0
      edgeTac (edge36_78 F)
    · show (orientSign x) * Minimality.det3 (x 1 - x 6) (F.N 5) (F.N 1) < 0
      edgeTac (edge16_15 F)
    · show (orientSign x) * Minimality.det3 (x 0 - x 1) (F.N 0) (F.N 1) < 0
      edgeTac (edge01_01 F)
  · intro i; fin_cases i
    · exact lexdn_gen F _ _ _ (w6_f2_neg F 0)
    · exact tilt_dn F 0 (by decide) (by decide) (w6_f6 F 0) _
    · exact tilt_dn F 0 (by decide) (by decide) (n7_zero F) _
    · exact lexdn_gen F _ _ _ (n5_w6_neg0 F)
    · exact lexdn_gen F _ _ _ (n0_w6_neg0 F)
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ (w6_f3_pos F (by norm_num))
    · exact lexup_gen F _ _ _ (w6_f3_pos F (by norm_num))
    · exact lexup_gen F _ _ _ (w6_f8_pos F le_rfl zero_le_one)
    · exact lexup_gen F _ _ _ hN1
    · exact lexup_gen F _ _ _ hN1

theorem isRupert_F7_rimB_ntm (F : S0xFac 9 s0x_S24 x) (hN1 : 0 < ⟪F.N 1, w6 x 0⟫) 
    (hinj : Function.Injective (fun i : ZMod 5 => zv x 0 ((![0, 5, 3, 6, 1] : ZMod 5 → Fin 7) i)))
    (hn : NoTwoMaxC (fun i : ZMod 5 => zv x 0 ((![0, 5, 3, 6, 1] : ZMod 5 → Fin 7) i))) :
    IsRupert (univ.image x) :=
  isRupert_F7_rimB F hN1 (uni_of_noTwoMax (by decide) _ hinj hn)

private theorem isRupert_F7_rimC_inj : Function.Injective (![0, 4, 6, 3, 5] : ZMod 5 → Fin 7) := by decide

theorem isRupert_F7_rimC (F : S0xFac 9 s0x_S24 x) (hN4 : ⟪F.N 4, w6 x 0⟫ < 0) 
    (huni : ∃ p : ZMod 5, ∀ i : ZMod 5, i ≠ p →
      zv x 0 ((![0, 4, 6, 3, 5] : ZMod 5 → Fin 7) i) < zv x 0 ((![0, 4, 6, 3, 5] : ZMod 5 → Fin 7) (i - 1 : ZMod 5)) ∨
      zv x 0 ((![0, 4, 6, 3, 5] : ZMod 5 → Fin 7) i) < zv x 0 ((![0, 4, 6, 3, 5] : ZMod 5 → Fin 7) (i + 1 : ZMod 5))) :
    IsRupert (univ.image x) := by
  refine rim_of_zv F 0 (w6_ne_zero F 0) (by decide : 3 ≤ 5) (![0, 4, 6, 3, 5] : ZMod 5 → Fin 7) isRupert_F7_rimC_inj
    (![4, 4, 7, 6, 2] : ZMod 5 → Fin 9) (![3, 8, 8, 3, 3] : ZMod 5 → Fin 9)
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (-orientSign x) (neg_ne_zero.mpr (orientSign_ne_zero x)) ?_ ?_ ?_ huni
  · intro i; fin_cases i
    · show (-orientSign x) * Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
      edgeTac (edge04_34 F)
    · show (-orientSign x) * Minimality.det3 (x 6 - x 4) (F.N 4) (F.N 8) < 0
      edgeTac (edge46_48 F)
    · show (-orientSign x) * Minimality.det3 (x 3 - x 6) (F.N 7) (F.N 8) < 0
      edgeTac (edge36_78 F)
    · show (-orientSign x) * Minimality.det3 (x 5 - x 3) (F.N 6) (F.N 3) < 0
      edgeTac (edge35_36 F)
    · show (-orientSign x) * Minimality.det3 (x 0 - x 5) (F.N 2) (F.N 3) < 0
      edgeTac (edge05_23 F)
  · intro i; fin_cases i
    · exact lexdn_gen F _ _ _ hN4
    · exact lexdn_gen F _ _ _ hN4
    · exact tilt_dn F 0 (by decide) (by decide) (n7_zero F) _
    · exact tilt_dn F 0 (by decide) (by decide) (w6_f6 F 0) _
    · exact lexdn_gen F _ _ _ (w6_f2_neg F 0)
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ (w6_f3_pos F (by norm_num))
    · exact lexup_gen F _ _ _ (w6_f8_pos F le_rfl zero_le_one)
    · exact lexup_gen F _ _ _ (w6_f8_pos F le_rfl zero_le_one)
    · exact lexup_gen F _ _ _ (w6_f3_pos F (by norm_num))
    · exact lexup_gen F _ _ _ (w6_f3_pos F (by norm_num))

theorem isRupert_F7_rimC_ntm (F : S0xFac 9 s0x_S24 x) (hN4 : ⟪F.N 4, w6 x 0⟫ < 0) 
    (hinj : Function.Injective (fun i : ZMod 5 => zv x 0 ((![0, 4, 6, 3, 5] : ZMod 5 → Fin 7) i)))
    (hn : NoTwoMaxC (fun i : ZMod 5 => zv x 0 ((![0, 4, 6, 3, 5] : ZMod 5 → Fin 7) i))) :
    IsRupert (univ.image x) :=
  isRupert_F7_rimC F hN4 (uni_of_noTwoMax (by decide) _ hinj hn)

private theorem isRupert_F3_rimD_inj : Function.Injective (![1, 6, 4, 3, 2] : ZMod 5 → Fin 7) := by decide

theorem isRupert_F3_rimD (F : S0xFac 9 s0x_S24 x) (hN0 : ⟪F.N 0, w6 x 1⟫ < 0) (hN1 : ⟪F.N 1, w6 x 1⟫ < 0) (hN4 : ⟪F.N 4, w6 x 1⟫ < 0) (hN5 : 0 < ⟪F.N 5, w6 x 1⟫) 
    (huni : ∃ p : ZMod 5, ∀ i : ZMod 5, i ≠ p →
      zv x 1 ((![1, 6, 4, 3, 2] : ZMod 5 → Fin 7) i) < zv x 1 ((![1, 6, 4, 3, 2] : ZMod 5 → Fin 7) (i - 1 : ZMod 5)) ∨
      zv x 1 ((![1, 6, 4, 3, 2] : ZMod 5 → Fin 7) i) < zv x 1 ((![1, 6, 4, 3, 2] : ZMod 5 → Fin 7) (i + 1 : ZMod 5))) :
    IsRupert (univ.image x) := by
  refine rim_of_zv F 1 (w6_ne_zero F 1) (by decide : 3 ≤ 5) (![1, 6, 4, 3, 2] : ZMod 5 → Fin 7) isRupert_F3_rimD_inj
    (![1, 4, 3, 6, 0] : ZMod 5 → Fin 9) (![5, 8, 8, 7, 5] : ZMod 5 → Fin 9)
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ huni
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 6 - x 1) (F.N 1) (F.N 5) < 0
      edgeTac (edge16_15 F)
    · show (orientSign x) * Minimality.det3 (x 4 - x 6) (F.N 4) (F.N 8) < 0
      edgeTac (edge46_48 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 4) (F.N 3) (F.N 8) < 0
      edgeTac (edge34_38 F)
    · show (orientSign x) * Minimality.det3 (x 2 - x 3) (F.N 6) (F.N 7) < 0
      edgeTac (edge23_67 F)
    · show (orientSign x) * Minimality.det3 (x 1 - x 2) (F.N 0) (F.N 5) < 0
      edgeTac (edge12_05 F)
  · intro i; fin_cases i
    · exact lexdn_gen F _ _ _ hN1
    · exact lexdn_gen F _ _ _ hN4
    · exact tilt_dn F 1 (by decide) (by decide) (n3_one F) _
    · exact tilt_dn F 1 (by decide) (by decide) (w6_f6 F 1) _
    · exact lexdn_gen F _ _ _ hN0
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ hN5
    · exact lexup_gen F _ _ _ (w6_f8_pos F zero_le_one le_rfl)
    · exact lexup_gen F _ _ _ (w6_f8_pos F zero_le_one le_rfl)
    · exact lexup_gen F _ _ _ (w6_f7_pos F one_pos)
    · exact lexup_gen F _ _ _ hN5

theorem isRupert_F3_rimD_ntm (F : S0xFac 9 s0x_S24 x) (hN0 : ⟪F.N 0, w6 x 1⟫ < 0) (hN1 : ⟪F.N 1, w6 x 1⟫ < 0) (hN4 : ⟪F.N 4, w6 x 1⟫ < 0) (hN5 : 0 < ⟪F.N 5, w6 x 1⟫) 
    (hinj : Function.Injective (fun i : ZMod 5 => zv x 1 ((![1, 6, 4, 3, 2] : ZMod 5 → Fin 7) i)))
    (hn : NoTwoMaxC (fun i : ZMod 5 => zv x 1 ((![1, 6, 4, 3, 2] : ZMod 5 → Fin 7) i))) :
    IsRupert (univ.image x) :=
  isRupert_F3_rimD F hN0 hN1 hN4 hN5 (uni_of_noTwoMax (by decide) _ hinj hn)

private theorem isRupert_F3_rimE_inj : Function.Injective (![2, 6, 4, 3] : ZMod 4 → Fin 7) := by decide

theorem isRupert_F3_rimE (F : S0xFac 9 s0x_S24 x) (hN4 : ⟪F.N 4, w6 x 1⟫ < 0) (hN5 : ⟪F.N 5, w6 x 1⟫ < 0) 
    (huni : ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
      zv x 1 ((![2, 6, 4, 3] : ZMod 4 → Fin 7) i) < zv x 1 ((![2, 6, 4, 3] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) ∨
      zv x 1 ((![2, 6, 4, 3] : ZMod 4 → Fin 7) i) < zv x 1 ((![2, 6, 4, 3] : ZMod 4 → Fin 7) (i + 1 : ZMod 4))) :
    IsRupert (univ.image x) := by
  refine rim_of_zv F 1 (w6_ne_zero F 1) (by decide : 3 ≤ 4) (![2, 6, 4, 3] : ZMod 4 → Fin 7) isRupert_F3_rimE_inj
    (![5, 4, 3, 6] : ZMod 4 → Fin 9) (![7, 8, 8, 7] : ZMod 4 → Fin 9)
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ huni
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 6 - x 2) (F.N 5) (F.N 7) < 0
      edgeTac (edge26_57 F)
    · show (orientSign x) * Minimality.det3 (x 4 - x 6) (F.N 4) (F.N 8) < 0
      edgeTac (edge46_48 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 4) (F.N 3) (F.N 8) < 0
      edgeTac (edge34_38 F)
    · show (orientSign x) * Minimality.det3 (x 2 - x 3) (F.N 6) (F.N 7) < 0
      edgeTac (edge23_67 F)
  · intro i; fin_cases i
    · exact lexdn_gen F _ _ _ hN5
    · exact lexdn_gen F _ _ _ hN4
    · exact tilt_dn F 1 (by decide) (by decide) (n3_one F) _
    · exact tilt_dn F 1 (by decide) (by decide) (w6_f6 F 1) _
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ (w6_f7_pos F one_pos)
    · exact lexup_gen F _ _ _ (w6_f8_pos F zero_le_one le_rfl)
    · exact lexup_gen F _ _ _ (w6_f8_pos F zero_le_one le_rfl)
    · exact lexup_gen F _ _ _ (w6_f7_pos F one_pos)

theorem isRupert_F3_rimE_ntm (F : S0xFac 9 s0x_S24 x) (hN4 : ⟪F.N 4, w6 x 1⟫ < 0) (hN5 : ⟪F.N 5, w6 x 1⟫ < 0) 
    (hinj : Function.Injective (fun i : ZMod 4 => zv x 1 ((![2, 6, 4, 3] : ZMod 4 → Fin 7) i)))
    (hn : NoTwoMaxC (fun i : ZMod 4 => zv x 1 ((![2, 6, 4, 3] : ZMod 4 → Fin 7) i))) :
    IsRupert (univ.image x) :=
  isRupert_F3_rimE F hN4 hN5 (uni_of_noTwoMax (by decide) _ hinj hn)

private theorem isRupert_F8_rimG1_inj : Function.Injective (![1, 6, 3, 2] : ZMod 4 → Fin 7) := by decide

theorem isRupert_F8_rimG1 (F : S0xFac 9 s0x_S24 x) (u : ℝ) (hu : 1 < u) (hN8 : ⟪F.N 8, w6 x u⟫ = 0) (hN0 : ⟪F.N 0, w6 x u⟫ < 0) (hN1 : ⟪F.N 1, w6 x u⟫ < 0) (hN5 : 0 < ⟪F.N 5, w6 x u⟫) 
    (huni : ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
      zv x u ((![1, 6, 3, 2] : ZMod 4 → Fin 7) i) < zv x u ((![1, 6, 3, 2] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) ∨
      zv x u ((![1, 6, 3, 2] : ZMod 4 → Fin 7) i) < zv x u ((![1, 6, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4))) :
    IsRupert (univ.image x) := by
  refine rim_of_zv F u (w6_ne_zero F u) (by decide : 3 ≤ 4) (![1, 6, 3, 2] : ZMod 4 → Fin 7) isRupert_F8_rimG1_inj
    (![1, 8, 6, 0] : ZMod 4 → Fin 9) (![5, 7, 7, 5] : ZMod 4 → Fin 9)
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ huni
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 6 - x 1) (F.N 1) (F.N 5) < 0
      edgeTac (edge16_15 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 6) (F.N 8) (F.N 7) < 0
      edgeTac (edge36_78 F)
    · show (orientSign x) * Minimality.det3 (x 2 - x 3) (F.N 6) (F.N 7) < 0
      edgeTac (edge23_67 F)
    · show (orientSign x) * Minimality.det3 (x 1 - x 2) (F.N 0) (F.N 5) < 0
      edgeTac (edge12_05 F)
  · intro i; fin_cases i
    · exact lexdn_gen F _ _ _ hN1
    · exact tilt_dn F u (by decide) (by decide) hN8 _
    · exact tilt_dn F u (by decide) (by decide) (w6_f6 F u) _
    · exact lexdn_gen F _ _ _ hN0
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ hN5
    · exact lexup_gen F _ _ _ (w6_f7_pos F (by linarith))
    · exact lexup_gen F _ _ _ (w6_f7_pos F (by linarith))
    · exact lexup_gen F _ _ _ hN5

theorem isRupert_F8_rimG1_ntm (F : S0xFac 9 s0x_S24 x) (u : ℝ) (hu : 1 < u) (hN8 : ⟪F.N 8, w6 x u⟫ = 0) (hN0 : ⟪F.N 0, w6 x u⟫ < 0) (hN1 : ⟪F.N 1, w6 x u⟫ < 0) (hN5 : 0 < ⟪F.N 5, w6 x u⟫) 
    (hinj : Function.Injective (fun i : ZMod 4 => zv x u ((![1, 6, 3, 2] : ZMod 4 → Fin 7) i)))
    (hn : NoTwoMaxC (fun i : ZMod 4 => zv x u ((![1, 6, 3, 2] : ZMod 4 → Fin 7) i))) :
    IsRupert (univ.image x) :=
  isRupert_F8_rimG1 F u hu hN8 hN0 hN1 hN5 (uni_of_noTwoMax (by decide) _ hinj hn)

private theorem isRupert_F8_rimG2_inj : Function.Injective (![0, 6, 3, 2] : ZMod 4 → Fin 7) := by decide

theorem isRupert_F8_rimG2 (F : S0xFac 9 s0x_S24 x) (u : ℝ) (hu : 1 < u) (hN8 : ⟪F.N 8, w6 x u⟫ = 0) (hN0 : 0 < ⟪F.N 0, w6 x u⟫) (hN1 : 0 < ⟪F.N 1, w6 x u⟫) (hN4 : ⟪F.N 4, w6 x u⟫ < 0) 
    (huni : ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
      zv x u ((![0, 6, 3, 2] : ZMod 4 → Fin 7) i) < zv x u ((![0, 6, 3, 2] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) ∨
      zv x u ((![0, 6, 3, 2] : ZMod 4 → Fin 7) i) < zv x u ((![0, 6, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4))) :
    IsRupert (univ.image x) := by
  refine rim_of_zv F u (w6_ne_zero F u) (by decide : 3 ≤ 4) (![0, 6, 3, 2] : ZMod 4 → Fin 7) isRupert_F8_rimG2_inj
    (![4, 8, 6, 2] : ZMod 4 → Fin 9) (![1, 7, 7, 0] : ZMod 4 → Fin 9)
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ huni
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 6 - x 0) (F.N 4) (F.N 1) < 0
      edgeTac (edge06_14 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 6) (F.N 8) (F.N 7) < 0
      edgeTac (edge36_78 F)
    · show (orientSign x) * Minimality.det3 (x 2 - x 3) (F.N 6) (F.N 7) < 0
      edgeTac (edge23_67 F)
    · show (orientSign x) * Minimality.det3 (x 0 - x 2) (F.N 2) (F.N 0) < 0
      edgeTac (edge02_02 F)
  · intro i; fin_cases i
    · exact lexdn_gen F _ _ _ hN4
    · exact tilt_dn F u (by decide) (by decide) hN8 _
    · exact tilt_dn F u (by decide) (by decide) (w6_f6 F u) _
    · exact lexdn_gen F _ _ _ (w6_f2_neg F u)
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ hN1
    · exact lexup_gen F _ _ _ (w6_f7_pos F (by linarith))
    · exact lexup_gen F _ _ _ (w6_f7_pos F (by linarith))
    · exact lexup_gen F _ _ _ hN0

theorem isRupert_F8_rimG2_ntm (F : S0xFac 9 s0x_S24 x) (u : ℝ) (hu : 1 < u) (hN8 : ⟪F.N 8, w6 x u⟫ = 0) (hN0 : 0 < ⟪F.N 0, w6 x u⟫) (hN1 : 0 < ⟪F.N 1, w6 x u⟫) (hN4 : ⟪F.N 4, w6 x u⟫ < 0) 
    (hinj : Function.Injective (fun i : ZMod 4 => zv x u ((![0, 6, 3, 2] : ZMod 4 → Fin 7) i)))
    (hn : NoTwoMaxC (fun i : ZMod 4 => zv x u ((![0, 6, 3, 2] : ZMod 4 → Fin 7) i))) :
    IsRupert (univ.image x) :=
  isRupert_F8_rimG2 F u hu hN8 hN0 hN1 hN4 (uni_of_noTwoMax (by decide) _ hinj hn)

private theorem isRupert_F8_rimG3_inj : Function.Injective (![0, 1, 6, 3, 2] : ZMod 5 → Fin 7) := by decide

theorem isRupert_F8_rimG3 (F : S0xFac 9 s0x_S24 x) (u : ℝ) (hu : 1 < u) (hN8 : ⟪F.N 8, w6 x u⟫ = 0) (hN0 : 0 < ⟪F.N 0, w6 x u⟫) (hN1 : ⟪F.N 1, w6 x u⟫ < 0) (hN5 : 0 < ⟪F.N 5, w6 x u⟫) 
    (huni : ∃ p : ZMod 5, ∀ i : ZMod 5, i ≠ p →
      zv x u ((![0, 1, 6, 3, 2] : ZMod 5 → Fin 7) i) < zv x u ((![0, 1, 6, 3, 2] : ZMod 5 → Fin 7) (i - 1 : ZMod 5)) ∨
      zv x u ((![0, 1, 6, 3, 2] : ZMod 5 → Fin 7) i) < zv x u ((![0, 1, 6, 3, 2] : ZMod 5 → Fin 7) (i + 1 : ZMod 5))) :
    IsRupert (univ.image x) := by
  refine rim_of_zv F u (w6_ne_zero F u) (by decide : 3 ≤ 5) (![0, 1, 6, 3, 2] : ZMod 5 → Fin 7) isRupert_F8_rimG3_inj
    (![1, 1, 8, 6, 2] : ZMod 5 → Fin 9) (![0, 5, 7, 7, 0] : ZMod 5 → Fin 9)
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ huni
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 1 - x 0) (F.N 1) (F.N 0) < 0
      edgeTac (edge01_01 F)
    · show (orientSign x) * Minimality.det3 (x 6 - x 1) (F.N 1) (F.N 5) < 0
      edgeTac (edge16_15 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 6) (F.N 8) (F.N 7) < 0
      edgeTac (edge36_78 F)
    · show (orientSign x) * Minimality.det3 (x 2 - x 3) (F.N 6) (F.N 7) < 0
      edgeTac (edge23_67 F)
    · show (orientSign x) * Minimality.det3 (x 0 - x 2) (F.N 2) (F.N 0) < 0
      edgeTac (edge02_02 F)
  · intro i; fin_cases i
    · exact lexdn_gen F _ _ _ hN1
    · exact lexdn_gen F _ _ _ hN1
    · exact tilt_dn F u (by decide) (by decide) hN8 _
    · exact tilt_dn F u (by decide) (by decide) (w6_f6 F u) _
    · exact lexdn_gen F _ _ _ (w6_f2_neg F u)
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ hN0
    · exact lexup_gen F _ _ _ hN5
    · exact lexup_gen F _ _ _ (w6_f7_pos F (by linarith))
    · exact lexup_gen F _ _ _ (w6_f7_pos F (by linarith))
    · exact lexup_gen F _ _ _ hN0

theorem isRupert_F8_rimG3_ntm (F : S0xFac 9 s0x_S24 x) (u : ℝ) (hu : 1 < u) (hN8 : ⟪F.N 8, w6 x u⟫ = 0) (hN0 : 0 < ⟪F.N 0, w6 x u⟫) (hN1 : ⟪F.N 1, w6 x u⟫ < 0) (hN5 : 0 < ⟪F.N 5, w6 x u⟫) 
    (hinj : Function.Injective (fun i : ZMod 5 => zv x u ((![0, 1, 6, 3, 2] : ZMod 5 → Fin 7) i)))
    (hn : NoTwoMaxC (fun i : ZMod 5 => zv x u ((![0, 1, 6, 3, 2] : ZMod 5 → Fin 7) i))) :
    IsRupert (univ.image x) :=
  isRupert_F8_rimG3 F u hu hN8 hN0 hN1 hN5 (uni_of_noTwoMax (by decide) _ hinj hn)

end Minimality.W6Views
