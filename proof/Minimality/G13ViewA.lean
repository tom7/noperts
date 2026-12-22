module

public import Minimality.ViewA
public import Minimality.EdgeOrient24
public import Minimality.ChainTails13
public import Minimality.RDispatch24

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13ViewA: view A (`uViewA, v1A, v2A`) assembly for type-24 piece G13, modulo named Props
-/

namespace Minimality.G13ViewA

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.ChainTails16 Minimality.EdgeOrient24 Minimality.ViewA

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

/-! ### 2. Lexicographic algebra -/

theorem lex_add {a0 a1 a2 b0 b1 b2 : ℝ} (ha : LexPos3 a0 a1 a2) (hb : LexPos3 b0 b1 b2) :
    LexPos3 (a0 + b0) (a1 + b1) (a2 + b2) := by
  rcases ha with h0 | ⟨h0, h1 | ⟨h1, h2⟩⟩ <;> rcases hb with g0 | ⟨g0, g1 | ⟨g1, g2⟩⟩ <;>
  first
  | exact Or.inl (by linarith)
  | exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
  | exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

theorem lex_smul {c a0 a1 a2 : ℝ} (hc : 0 < c) (ha : LexPos3 a0 a1 a2) :
    LexPos3 (c * a0) (c * a1) (c * a2) := by
  rcases ha with h0 | ⟨h0, h1 | ⟨h1, h2⟩⟩
  · exact Or.inl (mul_pos hc h0)
  · exact Or.inr ⟨by rw [h0]; ring, Or.inl (mul_pos hc h1)⟩
  · exact Or.inr ⟨by rw [h0]; ring, Or.inr ⟨by rw [h1]; ring, mul_pos hc h2⟩⟩

theorem lex_trich (a0 a1 a2 : ℝ) :
    LexPos3 a0 a1 a2 ∨ LexPos3 (-a0) (-a1) (-a2) ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0) := by
  rcases lt_trichotomy a0 0 with h0 | h0 | h0
  · exact Or.inr (Or.inl (Or.inl (by linarith)))
  · rcases lt_trichotomy a1 0 with h1 | h1 | h1
    · exact Or.inr (Or.inl (Or.inr ⟨by linarith, Or.inl (by linarith)⟩))
    · rcases lt_trichotomy a2 0 with h2 | h2 | h2
      · exact Or.inr (Or.inl (Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩))
      · exact Or.inr (Or.inr ⟨h0, h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩)
    · exact Or.inl (Or.inr ⟨h0, Or.inl h1⟩)
  · exact Or.inl (Or.inl h0)

/-- `w` is lexicographically positive along the view `(u, v1, v2)`. -/
def LPv (u v1 v2 w : ℝ³) : Prop := LexPos3 ⟪w, u⟫ ⟪w, v1⟫ ⟪w, v2⟫
/-- `w` is invisible along the view `(u, v1, v2)` (all three heights agree). -/
def ZvA (u v1 v2 w : ℝ³) : Prop := ⟪w, u⟫ = 0 ∧ ⟪w, v1⟫ = 0 ∧ ⟪w, v2⟫ = 0

theorem LPv_add {u v1 v2 a b : ℝ³} (ha : LPv u v1 v2 a) (hb : LPv u v1 v2 b) :
    LPv u v1 v2 (a + b) := by
  unfold LPv at *; simp only [inner_add_left]; exact lex_add ha hb

theorem LPv_smul {u v1 v2 w : ℝ³} {c : ℝ} (hc : 0 < c) (h : LPv u v1 v2 w) :
    LPv u v1 v2 (c • w) := by
  unfold LPv at *; simp only [real_inner_smul_left]; exact lex_smul hc h

theorem LPv_trich (u v1 v2 w : ℝ³) :
    LPv u v1 v2 w ∨ LPv u v1 v2 (-w) ∨ ZvA u v1 v2 w := by
  have := lex_trich ⟪w, u⟫ ⟪w, v1⟫ ⟪w, v2⟫
  unfold LPv ZvA
  simpa only [inner_neg_left] using this

/-! ### 3. View-A identities -/

private theorem Gm_inner' (x : Fin 7 → ℝ³) (i j : Fin 3) :
    Gm x i j = ⟪x (![0, 2, 6] i) - x 1, x (![0, 2, 6] j) - x 1⟫ := by
  simp [Gm, frameGram]

/-- **Target 1a.** `z0 - z2` at view A (Euclidean heights `⟪x i, uViewA x⟫`):
`⟪x 0 - x 2, uViewA x⟫ = omega4 * g00 - g11 + (1 - omega4) * g01`. -/
theorem z02_eq (x : Fin 7 → ℝ³) :
    ⟪x 0 - x 2, uViewA x⟫ =
      omega4 x * Gm x 0 0 - Gm x 1 1 + (1 - omega4 x) * Gm x 0 1 := by
  have g00 := Gm_inner' x 0 0
  have g01 := Gm_inner' x 0 1
  have g11 := Gm_inner' x 1 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at g00 g01 g11
  have h10 : ⟪x 2 - x 1, x 0 - x 1⟫ = Gm x 0 1 := by rw [real_inner_comm, g01]
  rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel]
  have aux : ∀ (A B : ℝ³) (w : ℝ), ⟪A - B, w • A + B⟫ = w * ⟪A, A⟫ + ⟪A, B⟫ - w * ⟪B, A⟫ - ⟪B, B⟫ := by
    intro A B w
    simp only [inner_sub_left, inner_add_right, real_inner_smul_right]
    ring
  have hu : uViewA x = omega4 x • (x 0 - x 1) + (x 2 - x 1) := rfl
  rw [hu, aux, h10, ← g00, ← g01, ← g11]
  ring

/-- **Target 1b.** `⟪N4, V012⟫ = f4(x1) * (z0 - z2)`, so (`f4(x1) < 0`) `z0 < z2 ↔ 0 < ⟪N4, V012⟫`. -/
theorem N4_V012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, V012 x⟫ = F.f 4 (x 1) * ⟪x 0 - x 2, uViewA x⟫ := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 4 0 1,
    F.inner_sub 4 2 1, F.zero 4 0 (by decide), f4_relA F, z02_eq]
  ring

theorem g13F2_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 4, V012 x⟫ ↔ ⟪x 0 - x 2, uViewA x⟫ < 0 := by
  have hf : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  rw [N4_V012_eq F]
  constructor
  · intro h
    by_contra hz
    push Not at hz
    nlinarith [mul_nonneg (neg_nonneg.2 hf.le) hz]
  · intro h
    nlinarith [mul_pos (neg_pos.2 hf) (neg_pos.2 h)]

/-- affine expansion of a facet functional in frame coordinates -/
private theorem f_expand' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      frameY x 1 0 2 6 i 0 * (F.f t (x 0) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 1 * (F.f t (x 2) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hx : x i - x 1 =
      frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
    have hx_emb : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) = x i - x 1 := by
      ext k
      simp only [emb, frameY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hE),
        Matrix.one_mulVec, PiLp.sub_apply]
    have e : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) =
        frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
        frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
      ext k
      simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [← e]; exact hx_emb.symm
  have hL : F.f t (x i) - F.f t (x 1) = ⟪F.N t, x i - x 1⟫ := F.inner_sub t i 1 |>.symm
  rw [hL, hx, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]

private theorem yf_st_eq' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    Yf x 3 0 = s * Yf x 4 0 + t * Yf x 5 0 + (1 - s - t) ∧
    Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 ∧
    Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have hY0 : Yf x 0 = ![1, 0, 0] := frameY_0 hE
  have hy3 : Yf x 3 = s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0 := by
    have hsub : x 3 - x 1 = s • ((x 4 - x 1) - (x 0 - x 1)) + t • ((x 5 - x 1) - (x 0 - x 1)) + (x 0 - x 1) := by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      have := congrArg (· + (x 0 - x 1)) hx3
      simpa [sub_add_sub_cancel'] using this
    ext k
    have hlin : (frameE x 1 0 2 6)⁻¹.mulVec (WithLp.ofLp (x 3 - x 1)) k =
        ((frameE x 1 0 2 6)⁻¹.mulVec (WithLp.ofLp (s • ((x 4 - x 1) - (x 0 - x 1)) +
          t • ((x 5 - x 1) - (x 0 - x 1)) + (x 0 - x 1)))) k := by
      rw [hsub]
    simp only [Yf, frameY, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hlin ⊢
    exact hlin
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun hy3 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_zero] at this
    linarith
  · have := congrFun hy3 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.head_cons] at this
    linarith
  · have := congrFun hy3 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_two,
      Matrix.cons_val_one, Matrix.tail_cons, Matrix.head_cons] at this
    linarith

/-! ### 4. Named Props and the assembly -/

/-- **G13F2**: `z0 < z2` at view A (equivalently `0 < ⟪F.N 4, V012 x⟫`, see `g13F2_iff`). -/
def G13F2 (x : Fin 7 → ℝ³) : Prop := ⟪x 0 - x 2, uViewA x⟫ < 0

private theorem x_expand {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (i : Fin 7) :
    x i - x 1 =
      frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
  have hE := frameE_det_ne_of_fac F
  have hx_emb : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) = x i - x 1 := by
    ext k
    simp only [emb, frameY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hE),
      Matrix.one_mulVec, PiLp.sub_apply]
  have e : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) =
      frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
    ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [← e]; exact hx_emb.symm

private theorem r0234_inj' : Function.Injective (![0, 2, 3, 4] : ZMod 4 → Fin 7) := by decide

private theorem r0234_a_mem' : ∀ i : ZMod 4,
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) ∧
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0234_b_mem' : ∀ i : ZMod 4,
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) ∧
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

/-- Facing signs of view A needed on rim `0-2-3-4` (all from `c > 1`, `omega4 > 0`). -/
theorem facings_A {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hc : 1 < Yf x 4 2) :
    ⟪F.N 7, uViewA x⟫ < 0 ∧ ⟪F.N 8, uViewA x⟫ < 0 ∧ 0 < ⟪F.N 3, uViewA x⟫ := by
  have hb := b4_pos F
  have hb' : 0 < frameY x 1 0 2 6 4 1 := hb
  have hc' : 1 < frameY x 1 0 2 6 4 2 := hc
  refine ⟨?_, ?_, ?_⟩
  · have h7 := N7_u0 F
    have a4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    have a0 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hb'.le h, mul_pos (sub_pos.2 hc') (neg_pos.2 a0)]
  · have h8 := N8_u0 F
    have a0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hb'.le h, mul_pos (sub_pos.2 hc') (neg_pos.2 a0)]
  · have h3 := N3_u0 F
    have a6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hb'.le (neg_nonneg.2 h), mul_pos (by linarith : (0:ℝ) < frameY x 1 0 2 6 4 2)
      (neg_pos.2 a6)]

end Minimality.G13ViewA
