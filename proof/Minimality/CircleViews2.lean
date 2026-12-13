module

public import Minimality.ViewP
public import Minimality.RimBridge
public import Minimality.Sym24Transport

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# CircleViews2 — Oriented `isRupert_of_..._oriented` instances via `RimBridge` (`HT265`)

Provides orientation-corrected (`orientSign x`) non-vanishing lemmas, `RimBridge`-backed
`isRupert_of_..._oriented` theorems (whose hypotheses are facing signs + depth unimodality,
with rim rows derived via `RimBridge.det3_edge`), and their `pi24` mirrors (`Sym24Transport`)
for the 6 HT261 / HT264 views:

1. `c025:flip_f6+e-` (and `pi24` mirror `c046:flip_f8+e-`)
2. `c025:flip_f7-e+` (and `pi24` mirror `c046:flip_f7-e+`)
3. `c236:flip_f8+e-` (and `pi24` mirror `c236:flip_f6+e-`)
4. `c012:tie_02-e-` (and `pi24` mirror `c016:tie_06-e-`)
5. `c236:flip_f3-e-` (and `pi24` mirror `c236:flip_f3-e-`)
6. `c236:tie_04+e+` (and `pi24` mirror `c236:tie_05+e+`)
-/

namespace Minimality.CircleViews2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Sym
  Minimality.Frame Minimality.Circle012Lex Minimality.ViewP Minimality.RimBridge

/-! ### 0. Generic `RimBridge` + `LexPos3` facing bridge -/

private theorem smul_eq_of_cross_eq_zero {a b : ℝ³} (hcr : Minimality.cross a b = 0) :
    ⟪b, b⟫ • a = ⟪a, b⟫ • b := by
  have hc0 : (Minimality.cross a b) 0 = 0 := by rw [hcr]; rfl
  have hc1 : (Minimality.cross a b) 1 = 0 := by rw [hcr]; rfl
  have hc2 : (Minimality.cross a b) 2 = 0 := by rw [hcr]; rfl
  simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hc0 hc1 hc2
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  fin_cases i <;> dsimp
  · linear_combination b 1 * hc2 - b 2 * hc1
  · linear_combination -b 0 * hc2 + b 2 * hc0
  · linear_combination b 0 * hc1 - b 1 * hc0

private theorem cross_normals_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {a b : Fin 9} {p q : Fin 7} (hpa : p ∈ s0x_S24 a) (hqa : q ∈ s0x_S24 a)
    (hpb : p ∈ s0x_S24 b) (hqb : q ∉ s0x_S24 b) :
    Minimality.cross (F.N a) (F.N b) ≠ 0 := by
  intro hcr
  have ha_pq : ⟪F.N a, x q - x p⟫ = 0 := by
    rw [F.inner_sub, F.zero a q hqa, F.zero a p hpa, sub_self]
  have hbq : F.f b (x q) < 0 := F.neg b q hqb
  have hb_pq : ⟪F.N b, x q - x p⟫ = F.f b (x q) := by
    rw [F.inner_sub, F.zero b p hpb, sub_zero]
  have hnb : F.N b ≠ 0 := inner_self_ne_zero.mp (nn24 F b).ne'
  have hcol0 := smul_eq_of_cross_eq_zero hcr
  have hcol := congrArg (fun v => ⟪v, x q - x p⟫) hcol0
  simp only [real_inner_smul_left, ha_pq, hb_pq, mul_zero] at hcol
  have hab : ⟪F.N a, F.N b⟫ = 0 := (mul_eq_zero.mp hcol.symm).resolve_right (ne_of_lt hbq)
  rw [hab, zero_smul] at hcol0
  have hna : F.N a = 0 := (smul_eq_zero.mp hcol0).resolve_left (inner_self_ne_zero.mpr hnb)
  exact (inner_self_ne_zero.mp (nn24 F a).ne') hna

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

/-! ### 1. Non-vanishing lemmas -/

public theorem cross_n2_n6_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.cross (F.N 2) (F.N 6) ≠ 0 :=
  cross_normals_ne_zero F (p := 2) (q := 0) (by decide) (by decide) (by decide) (by decide)

public theorem cross_n2_n7_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.cross (F.N 2) (F.N 7) ≠ 0 :=
  cross_normals_ne_zero F (p := 2) (q := 0) (by decide) (by decide) (by decide) (by decide)

public theorem cross_n7_n8_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.cross (F.N 7) (F.N 8) ≠ 0 :=
  cross_normals_ne_zero F (p := 3) (q := 2) (by decide) (by decide) (by decide) (by decide)

public theorem cross_n7_n3_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.cross (F.N 7) (F.N 3) ≠ 0 :=
  cross_normals_ne_zero F (p := 3) (q := 2) (by decide) (by decide) (by decide) (by decide)

public theorem cross_n0_x20_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.cross (F.N 0) (x 2 - x 0) ≠ 0 := by
  intro hcr
  have h00 : F.f 0 (x 0) = 0 := F.zero 0 0 (by decide)
  have h02 : F.f 0 (x 2) = 0 := F.zero 0 2 (by decide)
  have h10 : F.f 1 (x 0) = 0 := F.zero 1 0 (by decide)
  have h12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have hx20 : x 2 - x 0 ≠ 0 := by
    intro h0
    have h1_20 : ⟪F.N 1, x 2 - x 0⟫ = F.f 1 (x 2) := by rw [F.inner_sub, h10, sub_zero]
    rw [h0, inner_zero_right] at h1_20
    linarith
  have hperp : ⟪F.N 0, x 2 - x 0⟫ = 0 := by rw [F.inner_sub, h02, h00, sub_self]
  have hcol := smul_eq_of_cross_eq_zero hcr
  rw [hperp, zero_smul] at hcol
  have hn0 : F.N 0 = 0 := (smul_eq_zero.mp hcol).resolve_left (inner_self_ne_zero.mpr hx20)
  exact (inner_self_ne_zero.mp (nn24 F 0).ne') hn0

/-! ### 2. The 6 oriented instances and their `pi24` mirrors -/

/-- **1. `c025:flip_f6+e-`**: `u₀ = orientSign x • (N 2 × N 6)`, `v₁ = N 2 × (N 2 × N 6)`, `v₂ = -N 2`. -/
public theorem isRupert_of_c025_flip_f6_pm_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (a i), orientSign x • Minimality.cross (F.N 2) (F.N 6)⟫)
              (-⟪F.N (a i), Minimality.cross (F.N 2) (Minimality.cross (F.N 2) (F.N 6))⟫)
              (-⟪F.N (a i), -(F.N 2)⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (b i), orientSign x • Minimality.cross (F.N 2) (F.N 6)⟫
              ⟪F.N (b i), Minimality.cross (F.N 2) (Minimality.cross (F.N 2) (F.N 6))⟫
              ⟪F.N (b i), -(F.N 2)⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (r (i - 1)) - x (r i), orientSign x • Minimality.cross (F.N 2) (F.N 6)⟫
              ⟪x (r (i - 1)) - x (r i),
                Minimality.cross (F.N 2) (Minimality.cross (F.N 2) (F.N 6))⟫
              ⟪x (r (i - 1)) - x (r i), -(F.N 2)⟫ ∨
      LexPos3 ⟪x (r (i + 1)) - x (r i), orientSign x • Minimality.cross (F.N 2) (F.N 6)⟫
              ⟪x (r (i + 1)) - x (r i),
                Minimality.cross (F.N 2) (Minimality.cross (F.N 2) (F.N 6))⟫
              ⟪x (r (i + 1)) - x (r i), -(F.N 2)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_rimFacings F
    (orientSign x • Minimality.cross (F.N 2) (F.N 6))
    (Minimality.cross (F.N 2) (Minimality.cross (F.N 2) (F.N 6)))
    (-(F.N 2))
    (smul_ne_zero (orientSign_ne_zero x) (cross_n2_n6_ne_zero F))
    hk r hr_inj a b ha_mem hb_mem hrim hfaceA hfaceB huni

/-- **`pi24` mirror of `c025:flip_f6+e-`** (`c046:flip_f8+e-`). -/
public theorem isRupert_of_c046_flip_f8_pm_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (pi24 (r (i + 1))) - x (pi24 (r i)))
        (F.N (sig24 (a i))) (F.N (sig24 (b i))) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (sig24 (a i)), orientSign (x ∘ pi24) • Minimality.cross (F.N 4) (F.N 8)⟫)
              (-⟪F.N (sig24 (a i)),
                Minimality.cross (F.N 4) (Minimality.cross (F.N 4) (F.N 8))⟫)
              (-⟪F.N (sig24 (a i)), -(F.N 4)⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (sig24 (b i)), orientSign (x ∘ pi24) • Minimality.cross (F.N 4) (F.N 8)⟫
              ⟪F.N (sig24 (b i)), Minimality.cross (F.N 4) (Minimality.cross (F.N 4) (F.N 8))⟫
              ⟪F.N (sig24 (b i)), -(F.N 4)⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 4) (F.N 8)⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                Minimality.cross (F.N 4) (Minimality.cross (F.N 4) (F.N 8))⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)), -(F.N 4)⟫ ∨
      LexPos3 ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 4) (F.N 8)⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                Minimality.cross (F.N 4) (Minimality.cross (F.N 4) (F.N 8))⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)), -(F.N 4)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_comp_pi24
    (isRupert_of_c025_flip_f6_pm_oriented (sym24 F) hk r hr_inj a b ha_mem hb_mem hrim
      hfaceA hfaceB huni)

/-- **2. `c025:flip_f7-e+`**: `u₀ = orientSign x • (N 2 × N 7)`, `v₁ = (N 2 × N 7) × N 2`, `v₂ = N 2`. -/
public theorem isRupert_of_c025_flip_f7_mp_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (a i), orientSign x • Minimality.cross (F.N 2) (F.N 7)⟫)
              (-⟪F.N (a i), Minimality.cross (Minimality.cross (F.N 2) (F.N 7)) (F.N 2)⟫)
              (-⟪F.N (a i), F.N 2⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (b i), orientSign x • Minimality.cross (F.N 2) (F.N 7)⟫
              ⟪F.N (b i), Minimality.cross (Minimality.cross (F.N 2) (F.N 7)) (F.N 2)⟫
              ⟪F.N (b i), F.N 2⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (r (i - 1)) - x (r i), orientSign x • Minimality.cross (F.N 2) (F.N 7)⟫
              ⟪x (r (i - 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 2) (F.N 7)) (F.N 2)⟫
              ⟪x (r (i - 1)) - x (r i), F.N 2⟫ ∨
      LexPos3 ⟪x (r (i + 1)) - x (r i), orientSign x • Minimality.cross (F.N 2) (F.N 7)⟫
              ⟪x (r (i + 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 2) (F.N 7)) (F.N 2)⟫
              ⟪x (r (i + 1)) - x (r i), F.N 2⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_rimFacings F
    (orientSign x • Minimality.cross (F.N 2) (F.N 7))
    (Minimality.cross (Minimality.cross (F.N 2) (F.N 7)) (F.N 2))
    (F.N 2)
    (smul_ne_zero (orientSign_ne_zero x) (cross_n2_n7_ne_zero F))
    hk r hr_inj a b ha_mem hb_mem hrim hfaceA hfaceB huni

/-- **`pi24` mirror of `c025:flip_f7-e+`** (`c046:flip_f7-e+`). -/
public theorem isRupert_of_c046_flip_f7_mp_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (pi24 (r (i + 1))) - x (pi24 (r i)))
        (F.N (sig24 (a i))) (F.N (sig24 (b i))) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (sig24 (a i)), orientSign (x ∘ pi24) • Minimality.cross (F.N 4) (F.N 7)⟫)
              (-⟪F.N (sig24 (a i)),
                Minimality.cross (Minimality.cross (F.N 4) (F.N 7)) (F.N 4)⟫)
              (-⟪F.N (sig24 (a i)), F.N 4⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (sig24 (b i)), orientSign (x ∘ pi24) • Minimality.cross (F.N 4) (F.N 7)⟫
              ⟪F.N (sig24 (b i)), Minimality.cross (Minimality.cross (F.N 4) (F.N 7)) (F.N 4)⟫
              ⟪F.N (sig24 (b i)), F.N 4⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 4) (F.N 7)⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                Minimality.cross (Minimality.cross (F.N 4) (F.N 7)) (F.N 4)⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)), F.N 4⟫ ∨
      LexPos3 ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 4) (F.N 7)⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                Minimality.cross (Minimality.cross (F.N 4) (F.N 7)) (F.N 4)⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)), F.N 4⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_comp_pi24
    (isRupert_of_c025_flip_f7_mp_oriented (sym24 F) hk r hr_inj a b ha_mem hb_mem hrim
      hfaceA hfaceB huni)

/-- **3. `c236:flip_f8+e-`**: `u₀ = orientSign x • (N 7 × N 8)`, `v₁ = N 7 × (N 7 × N 8)`, `v₂ = -N 7`. -/
public theorem isRupert_of_c236_flip_f8_pm_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (a i), orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫)
              (-⟪F.N (a i), Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (F.N 8))⟫)
              (-⟪F.N (a i), -(F.N 7)⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (b i), orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫
              ⟪F.N (b i), Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (F.N 8))⟫
              ⟪F.N (b i), -(F.N 7)⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (r (i - 1)) - x (r i), orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫
              ⟪x (r (i - 1)) - x (r i),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (F.N 8))⟫
              ⟪x (r (i - 1)) - x (r i), -(F.N 7)⟫ ∨
      LexPos3 ⟪x (r (i + 1)) - x (r i), orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫
              ⟪x (r (i + 1)) - x (r i),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (F.N 8))⟫
              ⟪x (r (i + 1)) - x (r i), -(F.N 7)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_rimFacings F
    (orientSign x • Minimality.cross (F.N 7) (F.N 8))
    (Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (F.N 8)))
    (-(F.N 7))
    (smul_ne_zero (orientSign_ne_zero x) (cross_n7_n8_ne_zero F))
    hk r hr_inj a b ha_mem hb_mem hrim hfaceA hfaceB huni

/-- **`pi24` mirror of `c236:flip_f8+e-`** (`c236:flip_f6+e-`). -/
public theorem isRupert_of_c236_flip_f6_pm_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (pi24 (r (i + 1))) - x (pi24 (r i)))
        (F.N (sig24 (a i))) (F.N (sig24 (b i))) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (sig24 (a i)), orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (F.N 6)⟫)
              (-⟪F.N (sig24 (a i)),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (F.N 6))⟫)
              (-⟪F.N (sig24 (a i)), -(F.N 7)⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (sig24 (b i)), orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (F.N 6)⟫
              ⟪F.N (sig24 (b i)), Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (F.N 6))⟫
              ⟪F.N (sig24 (b i)), -(F.N 7)⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (F.N 6)⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (F.N 6))⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)), -(F.N 7)⟫ ∨
      LexPos3 ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (F.N 6)⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (F.N 6))⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)), -(F.N 7)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_comp_pi24
    (isRupert_of_c236_flip_f8_pm_oriented (sym24 F) hk r hr_inj a b ha_mem hb_mem hrim
      hfaceA hfaceB huni)

/-- **4. `c012:tie_02-e-`**: `u₀ = orientSign x • (N 0 × (x 2 - x 0))`,
`v₁ = (N 0 × (x 2 - x 0)) × N 0`, `v₂ = -N 0`. -/
public theorem isRupert_of_c012_tie_02_mm_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (a i), orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)⟫)
              (-⟪F.N (a i),
                Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫)
              (-⟪F.N (a i), -(F.N 0)⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (b i), orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)⟫
              ⟪F.N (b i), Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫
              ⟪F.N (b i), -(F.N 0)⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (r (i - 1)) - x (r i), orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)⟫
              ⟪x (r (i - 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫
              ⟪x (r (i - 1)) - x (r i), -(F.N 0)⟫ ∨
      LexPos3 ⟪x (r (i + 1)) - x (r i), orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)⟫
              ⟪x (r (i + 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫
              ⟪x (r (i + 1)) - x (r i), -(F.N 0)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_rimFacings F
    (orientSign x • Minimality.cross (F.N 0) (x 2 - x 0))
    (Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0))
    (-(F.N 0))
    (smul_ne_zero (orientSign_ne_zero x) (cross_n0_x20_ne_zero F))
    hk r hr_inj a b ha_mem hb_mem hrim hfaceA hfaceB huni

/-- **`pi24` mirror of `c012:tie_02-e-`** (`c016:tie_06-e-`). -/
public theorem isRupert_of_c016_tie_06_mm_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (pi24 (r (i + 1))) - x (pi24 (r i)))
        (F.N (sig24 (a i))) (F.N (sig24 (b i))) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (sig24 (a i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 1) (x 6 - x 0)⟫)
              (-⟪F.N (sig24 (a i)),
                Minimality.cross (Minimality.cross (F.N 1) (x 6 - x 0)) (F.N 1)⟫)
              (-⟪F.N (sig24 (a i)), -(F.N 1)⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (sig24 (b i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 1) (x 6 - x 0)⟫
              ⟪F.N (sig24 (b i)),
                Minimality.cross (Minimality.cross (F.N 1) (x 6 - x 0)) (F.N 1)⟫
              ⟪F.N (sig24 (b i)), -(F.N 1)⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 1) (x 6 - x 0)⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                Minimality.cross (Minimality.cross (F.N 1) (x 6 - x 0)) (F.N 1)⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)), -(F.N 1)⟫ ∨
      LexPos3 ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 1) (x 6 - x 0)⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                Minimality.cross (Minimality.cross (F.N 1) (x 6 - x 0)) (F.N 1)⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)), -(F.N 1)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_comp_pi24
    (isRupert_of_c012_tie_02_mm_oriented (sym24 F) hk r hr_inj a b ha_mem hb_mem hrim
      hfaceA hfaceB huni)

/-- **5. `c236:flip_f3-e-`**: `u₀ = orientSign x • (N 7 × N 3)`, `v₁ = (N 7 × N 3) × N 7`, `v₂ = -N 7`. -/
public theorem isRupert_of_c236_flip_f3_mm_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (a i), orientSign x • Minimality.cross (F.N 7) (F.N 3)⟫)
              (-⟪F.N (a i), Minimality.cross (Minimality.cross (F.N 7) (F.N 3)) (F.N 7)⟫)
              (-⟪F.N (a i), -(F.N 7)⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (b i), orientSign x • Minimality.cross (F.N 7) (F.N 3)⟫
              ⟪F.N (b i), Minimality.cross (Minimality.cross (F.N 7) (F.N 3)) (F.N 7)⟫
              ⟪F.N (b i), -(F.N 7)⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (r (i - 1)) - x (r i), orientSign x • Minimality.cross (F.N 7) (F.N 3)⟫
              ⟪x (r (i - 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 7) (F.N 3)) (F.N 7)⟫
              ⟪x (r (i - 1)) - x (r i), -(F.N 7)⟫ ∨
      LexPos3 ⟪x (r (i + 1)) - x (r i), orientSign x • Minimality.cross (F.N 7) (F.N 3)⟫
              ⟪x (r (i + 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 7) (F.N 3)) (F.N 7)⟫
              ⟪x (r (i + 1)) - x (r i), -(F.N 7)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_rimFacings F
    (orientSign x • Minimality.cross (F.N 7) (F.N 3))
    (Minimality.cross (Minimality.cross (F.N 7) (F.N 3)) (F.N 7))
    (-(F.N 7))
    (smul_ne_zero (orientSign_ne_zero x) (cross_n7_n3_ne_zero F))
    hk r hr_inj a b ha_mem hb_mem hrim hfaceA hfaceB huni

/-- **`pi24` mirror of `c236:flip_f3-e-`** (self-mirror facets, relabelled vertices). -/
public theorem isRupert_of_c236_flip_f3_mm_sym_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (pi24 (r (i + 1))) - x (pi24 (r i)))
        (F.N (sig24 (a i))) (F.N (sig24 (b i))) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (sig24 (a i)), orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (F.N 3)⟫)
              (-⟪F.N (sig24 (a i)),
                Minimality.cross (Minimality.cross (F.N 7) (F.N 3)) (F.N 7)⟫)
              (-⟪F.N (sig24 (a i)), -(F.N 7)⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (sig24 (b i)), orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (F.N 3)⟫
              ⟪F.N (sig24 (b i)), Minimality.cross (Minimality.cross (F.N 7) (F.N 3)) (F.N 7)⟫
              ⟪F.N (sig24 (b i)), -(F.N 7)⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (F.N 3)⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                Minimality.cross (Minimality.cross (F.N 7) (F.N 3)) (F.N 7)⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)), -(F.N 7)⟫ ∨
      LexPos3 ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (F.N 3)⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                Minimality.cross (Minimality.cross (F.N 7) (F.N 3)) (F.N 7)⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)), -(F.N 7)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_comp_pi24
    (isRupert_of_c236_flip_f3_mm_oriented (sym24 F) hk r hr_inj a b ha_mem hb_mem hrim
      hfaceA hfaceB huni)

/-- **6. `c236:tie_04+e+`**: `u₀ = orientSign x • (N 7 × (x 4 - x 0))`,
`v₁ = N 7 × (N 7 × (x 4 - x 0))`, `v₂ = N 7` (requires `cross (F.N 7) (x 4 - x 0) ≠ 0`). -/
public theorem isRupert_of_c236_tie_04_pp_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hcr : Minimality.cross (F.N 7) (x 4 - x 0) ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (a i), orientSign x • Minimality.cross (F.N 7) (x 4 - x 0)⟫)
              (-⟪F.N (a i),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 4 - x 0))⟫)
              (-⟪F.N (a i), F.N 7⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (b i), orientSign x • Minimality.cross (F.N 7) (x 4 - x 0)⟫
              ⟪F.N (b i), Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 4 - x 0))⟫
              ⟪F.N (b i), F.N 7⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (r (i - 1)) - x (r i), orientSign x • Minimality.cross (F.N 7) (x 4 - x 0)⟫
              ⟪x (r (i - 1)) - x (r i),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 4 - x 0))⟫
              ⟪x (r (i - 1)) - x (r i), F.N 7⟫ ∨
      LexPos3 ⟪x (r (i + 1)) - x (r i), orientSign x • Minimality.cross (F.N 7) (x 4 - x 0)⟫
              ⟪x (r (i + 1)) - x (r i),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 4 - x 0))⟫
              ⟪x (r (i + 1)) - x (r i), F.N 7⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_rimFacings F
    (orientSign x • Minimality.cross (F.N 7) (x 4 - x 0))
    (Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 4 - x 0)))
    (F.N 7)
    (smul_ne_zero (orientSign_ne_zero x) hcr)
    hk r hr_inj a b ha_mem hb_mem hrim hfaceA hfaceB huni

/-- **`pi24` mirror of `c236:tie_04+e+`** (`c236:tie_05+e+`). -/
public theorem isRupert_of_c236_tie_05_pp_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hcr : Minimality.cross (F.N 7) (x 5 - x 0) ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr_inj : Function.Injective r)
    (a b : ZMod k → Fin 9)
    (ha_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (a i) ∧ r (i + 1) ∈ s0x_S24 (a i))
    (hb_mem : ∀ i : ZMod k, r i ∈ s0x_S24 (b i) ∧ r (i + 1) ∈ s0x_S24 (b i))
    (hrim : ∀ i : ZMod k,
      Minimality.det3 (x (pi24 (r (i + 1))) - x (pi24 (r i)))
        (F.N (sig24 (a i))) (F.N (sig24 (b i))) < 0)
    (hfaceA : ∀ i : ZMod k,
      LexPos3 (-⟪F.N (sig24 (a i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (x 5 - x 0)⟫)
              (-⟪F.N (sig24 (a i)),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 5 - x 0))⟫)
              (-⟪F.N (sig24 (a i)), F.N 7⟫))
    (hfaceB : ∀ i : ZMod k,
      LexPos3 ⟪F.N (sig24 (b i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (x 5 - x 0)⟫
              ⟪F.N (sig24 (b i)),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 5 - x 0))⟫
              ⟪F.N (sig24 (b i)), F.N 7⟫)
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (x 5 - x 0)⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 5 - x 0))⟫
              ⟪x (pi24 (r (i - 1))) - x (pi24 (r i)), F.N 7⟫ ∨
      LexPos3 ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                orientSign (x ∘ pi24) • Minimality.cross (F.N 7) (x 5 - x 0)⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 5 - x 0))⟫
              ⟪x (pi24 (r (i + 1))) - x (pi24 (r i)), F.N 7⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_comp_pi24
    (isRupert_of_c236_tie_04_pp_oriented (sym24 F) hcr hk r hr_inj a b ha_mem hb_mem hrim
      hfaceA hfaceB huni)

end Minimality.CircleViews2
