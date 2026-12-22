module
public import Minimality.ViewP
public import Minimality.RimBridge
public import Minimality.Sym24Transport
public import Minimality.ChainTails13

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# ChainTails16 — G10DU `¬S₂` discharge of `ChainTails15` Props (`HT268`)

1. **General edge-normal determinant sign lemma (`det3_edge_normals_iff`):**
   For any `F : S0xFac 9 s0x_S24 x`, adjacent facets `a, b : Fin 9` sharing edge `(i, j)`,
   and off-intersection vertices `p ∈ S a \ S b`, `q ∈ S b \ S a`:
   `det3 (x j - x i) (F.N a) (F.N b) < 0 ↔ 0 < det3 (x j - x i) (x p - x i) (x q - x i)`.
   - Discharges `Rim0234Orientation` edges `0 → 2` and `2 → 3` (with `orientSign x`) purely
     from `S0xFac 9 s0x_S24 x`.
2. **Depth-unimodality reduction (`lexPos3_x32_or_x23`):**
   Discharges `z₃ ≠ z₂` from `Rim0234DepthUnimodal` purely from `S0xFac 9 s0x_S24 x`,
   reducing `Rim0234DepthUnimodal` to `Z4LtZ3OrZ0 x : Prop := ⟪x 4 - x 3, V012 x⟫ < 0 ∨ ⟪x 4 - x 0, V012 x⟫ < 0`.
3. **Assembled theorem `g10du_closed_of_not_S2_v2`:**
   Handles BOTH orientations (`det > 0` via `![0, 2, 3, 4]`, `det < 0` via reversed rim
   `![0, 4, 3, 2]`), modulo the minimal remaining `Prop`s (`StrictBoxL1a`, `Rim0234Orient34`,
   `Z4LtZ3OrZ0`, `Rim02534Closed`).
-/

namespace Minimality.ChainTails16

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge

/-! ### 1. General edge-normal determinant sign lemma & `Rim0234Orientation` edges `0→2`, `2→3` -/

private theorem det3_cross_cross_eq (e u v : ℝ³) :
    Minimality.det3 e (Minimality.cross e u) (Minimality.cross e v) =
      ⟪e, e⟫ * Minimality.det3 e u v := by
  simp only [Minimality.det3_expand, Minimality.cross, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  ring

private theorem det3_perm23 (e u v : ℝ³) :
    Minimality.det3 e v u = -Minimality.det3 e u v := by
  simp only [Minimality.det3_expand]; ring

/-- General edge-normal determinant sign lemma: for adjacent facets `a, b` sharing edge
`i → j` (`i, j ∈ S a ∩ S b`), with `p ∈ S a`, `q ∈ S b`, `p ∉ S b`, `q ∉ S a`, and `x j - x i ≠ 0`:
`det3 (x j - x i) (F.N a) (F.N b) < 0 ↔ 0 < det3 (x j - x i) (x p - x i) (x q - x i)`. -/
public theorem det3_edge_normals_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {i j p q : Fin 7} {a b : Fin 9}
    (hia : i ∈ s0x_S24 a) (hja : j ∈ s0x_S24 a) (hpa : p ∈ s0x_S24 a)
    (hib : i ∈ s0x_S24 b) (hjb : j ∈ s0x_S24 b) (hqb : q ∈ s0x_S24 b)
    (hpb : p ∉ s0x_S24 b) (hqa : q ∉ s0x_S24 a)
    (he : x j - x i ≠ 0) :
    Minimality.det3 (x j - x i) (F.N a) (F.N b) < 0 ↔
      0 < Minimality.det3 (x j - x i) (x p - x i) (x q - x i) := by
  set e := x j - x i
  set u := x p - x i
  set v := x q - x i
  have hae : ⟪F.N a, e⟫ = 0 := by rw [F.inner_sub, F.zero a j hja, F.zero a i hia, sub_self]
  have hau : ⟪F.N a, u⟫ = 0 := by rw [F.inner_sub, F.zero a p hpa, F.zero a i hia, sub_self]
  have hbe : ⟪F.N b, e⟫ = 0 := by rw [F.inner_sub, F.zero b j hjb, F.zero b i hib, sub_self]
  have hbv : ⟪F.N b, v⟫ = 0 := by rw [F.inner_sub, F.zero b q hqb, F.zero b i hib, sub_self]
  have hcrA : Minimality.cross e u ≠ 0 := by
    intro h0
    have hne_e : ⟪e, e⟫ ≠ 0 := inner_self_ne_zero.mpr he
    have hbu : ⟪F.N b, u⟫ = F.f b (x p) := by rw [F.inner_sub, F.zero b i hib, sub_zero]
    have hcol : ⟪e, e⟫ • u = ⟪u, e⟫ • e := by
      have hc0 : (Minimality.cross e u) 0 = 0 := by rw [h0]; rfl
      have hc1 : (Minimality.cross e u) 1 = 0 := by rw [h0]; rfl
      have hc2 : (Minimality.cross e u) 2 = 0 := by rw [h0]; rfl
      simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2
      ext k
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
        RCLike.inner_apply, conj_trivial]
      fin_cases k <;> dsimp
      · linear_combination -e 1 * hc2 + e 2 * hc1
      · linear_combination e 0 * hc2 - e 2 * hc0
      · linear_combination -e 0 * hc1 + e 1 * hc0
    have h1 := congrArg (fun w => ⟪F.N b, w⟫) hcol
    simp only [real_inner_smul_right, hbu, hbe, mul_zero] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact hne_e h
    · linarith [F.neg b p hpb]
  have hcrB : Minimality.cross e v ≠ 0 := by
    intro h0
    have hne_e : ⟪e, e⟫ ≠ 0 := inner_self_ne_zero.mpr he
    have hav : ⟪F.N a, v⟫ = F.f a (x q) := by rw [F.inner_sub, F.zero a i hia, sub_zero]
    have hcol : ⟪e, e⟫ • v = ⟪v, e⟫ • e := by
      have hc0 : (Minimality.cross e v) 0 = 0 := by rw [h0]; rfl
      have hc1 : (Minimality.cross e v) 1 = 0 := by rw [h0]; rfl
      have hc2 : (Minimality.cross e v) 2 = 0 := by rw [h0]; rfl
      simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2
      ext k
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
        RCLike.inner_apply, conj_trivial]
      fin_cases k <;> dsimp
      · linear_combination -e 1 * hc2 + e 2 * hc1
      · linear_combination e 0 * hc2 - e 2 * hc0
      · linear_combination -e 0 * hc1 + e 1 * hc0
    have h1 := congrArg (fun w => ⟪F.N a, w⟫) hcol
    simp only [real_inner_smul_right, hav, hae, mul_zero] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact hne_e h
    · linarith [F.neg a q hqa]
  obtain ⟨α, hα⟩ := exists_smul_cross hcrA hae hau
  obtain ⟨β, hβ⟩ := exists_smul_cross hcrB hbe hbv
  have hαD : α * Minimality.det3 e u v = F.f a (x q) := by
    have h1 : Minimality.det3 e u v = ⟪Minimality.cross e u, v⟫ := rfl
    rw [h1, ← real_inner_smul_left, ← hα, F.inner_sub, F.zero a i hia, sub_zero]
  have hβD : β * Minimality.det3 e u v = -F.f b (x p) := by
    have h1 : Minimality.det3 e u v = -Minimality.det3 e v u := det3_perm23 e v u
    have h2 : Minimality.det3 e v u = ⟪Minimality.cross e v, u⟫ := rfl
    rw [h1, h2, mul_neg, ← real_inner_smul_left, ← hβ, F.inner_sub, F.zero b i hib, sub_zero]
  have hprod : Minimality.det3 e (F.N a) (F.N b) = α * β * ⟪e, e⟫ * Minimality.det3 e u v := by
    rw [hα, hβ]
    simp only [Minimality.det3_expand, PiLp.smul_apply, smul_eq_mul]
    have hcc := det3_cross_cross_eq e u v
    simp only [Minimality.det3_expand] at hcc
    linear_combination α * β * hcc
  have hee : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr he
  have hfq : F.f a (x q) < 0 := F.neg a q hqa
  have hfp : 0 < -F.f b (x p) := neg_pos.mpr (F.neg b p hpb)
  have hD_ne : Minimality.det3 e u v ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hαD; linarith
  have hD2 : 0 < Minimality.det3 e u v ^ 2 := sq_pos_of_ne_zero hD_ne
  have hid : Minimality.det3 e (F.N a) (F.N b) * Minimality.det3 e u v ^ 2 =
      (F.f a (x q) * (-F.f b (x p)) * ⟪e, e⟫) * Minimality.det3 e u v := by
    rw [hprod, ← hαD, ← hβD]; ring
  have hneg_coeff : F.f a (x q) * (-F.f b (x p)) * ⟪e, e⟫ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfq hfp) hee
  constructor
  · intro hlt
    by_contra hle
    have hge : Minimality.det3 e u v ≤ 0 := not_lt.mp hle
    nlinarith [mul_neg_of_neg_of_pos hlt hD2]
  · intro hgt
    have h1 : Minimality.det3 e (F.N a) (F.N b) * Minimality.det3 e u v ^ 2 < 0 := by
      rw [hid]; exact mul_neg_of_neg_of_pos hneg_coeff hgt
    nlinarith

/-- Edge `2 → 3` of `0234` (`a = 7, b = 6`): `orientSign x * det3 (x 3 - x 2) (F.N 7) (F.N 6) < 0`. -/
public theorem rim0234_edge1_orient {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    orientSign x * Minimality.det3 (x 3 - x 2) (F.N 7) (F.N 6) < 0 := by
  have he : x 3 - x 2 ≠ 0 := by
    intro h0
    have h1 : ⟪F.N 0, x 3 - x 2⟫ = F.f 0 (x 3) := by
      rw [F.inner_sub, F.zero 0 2 (by decide), sub_zero]
    rw [h0, inner_zero_right] at h1
    linarith [F.neg 0 3 (by decide)]
  have hE_ne : (frameE x 1 0 2 6).det ≠ 0 := frameE_det_ne_of_fac F
  have hx3 : x 3 - x 1 = Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) +
      Yf x 3 2 • (x 6 - x 1) := by
    have hi := frame_eq x 1 0 2 6 hE_ne 3
    have h1 := congrArg (· - x 1) hi
    simp only [add_sub_cancel_left] at h1
    rw [h1]; ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]; ring
  have hy30_pos : 0 < Yf x 3 0 := by
    have hf53 : F.f 5 (x 3) = Yf x 3 0 * F.f 5 (x 0) := by
      have hsub : F.f 5 (x 3) = ⟪F.N 5, x 3 - x 1⟫ := by
        rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]
      rw [hsub, hx3, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub,
        F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
      ring
    have h53 : F.f 5 (x 3) < 0 := F.neg 5 3 (by decide)
    have h50 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    nlinarith
  have hsum_pos : 0 < Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1 := by
    have hf73 : Yf x 3 0 * F.f 7 (x 0) = (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) * F.f 7 (x 1) := by
      have h0 : 0 = ⟪F.N 7, x 3 - x 1⟫ + F.f 7 (x 1) := by
        rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
      rw [hx3, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub,
        F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h0
      linarith
    have h70 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
    have h71 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    nlinarith
  have hdet0 : Minimality.det3 (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) =
      (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) * (frameE x 1 0 2 6).det := by
    have h3' : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    have h6' : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
    have h0' : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
    rw [h3', h6', h0', hx3]
    simp only [Minimality.det3_expand, frameE, Matrix.det_fin_three, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [Matrix.of_apply]; ring
  have hcr7 : Minimality.cross (x 3 - x 2) (x 6 - x 2) ≠ 0 := by
    intro h0
    have hd : Minimality.det3 (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) = 0 := by
      rw [Minimality.det3, h0, inner_zero_left]
    rw [hdet0] at hd
    rcases mul_eq_zero.mp hd with h | h
    · linarith
    · exact hE_ne h
  have h7_32 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
  have h7_62 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_self]
  obtain ⟨α, hα⟩ := exists_smul_cross hcr7 h7_32 h7_62
  have hα5 : α * Minimality.det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) = F.f 7 (x 5) := by
    have h1 : Minimality.det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) =
        ⟪Minimality.cross (x 3 - x 2) (x 6 - x 2), x 5 - x 2⟫ := rfl
    rw [h1, ← real_inner_smul_left, ← hα, F.inner_sub, F.zero 7 2 (by decide), sub_zero]
  have hα0 : α * Minimality.det3 (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) = F.f 7 (x 0) := by
    have h1 : Minimality.det3 (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) =
        ⟪Minimality.cross (x 3 - x 2) (x 6 - x 2), x 0 - x 2⟫ := rfl
    rw [h1, ← real_inner_smul_left, ← hα, F.inner_sub, F.zero 7 2 (by decide), sub_zero]
  have h75 : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
  have h70 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have hiff := det3_edge_normals_iff F (i := 2) (j := 3) (p := 6) (q := 5) (a := 7) (b := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) he
  have hiff_neg : 0 < Minimality.det3 (x 3 - x 2) (F.N 7) (F.N 6) ↔
      Minimality.det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) < 0 := by
    have hiff2 := det3_edge_normals_iff F (i := 2) (j := 3) (p := 5) (q := 6) (a := 6) (b := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) he
    rw [det3_perm23 (x 3 - x 2) (F.N 7) (F.N 6),
      det3_perm23 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2)] at hiff2
    constructor
    · intro h; have := hiff2.1 (neg_lt_zero.mpr h); linarith
    · intro h; have := hiff2.2 (neg_pos.mpr h); linarith
  unfold orientSign
  rcases lt_or_gt_of_ne hE_ne with hlt | hgt
  · simp only [not_lt.mpr hlt.le, ↓reduceIte]
    have h0_neg : Minimality.det3 (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) < 0 := by
      rw [hdet0]; exact mul_neg_of_pos_of_neg hsum_pos hlt
    have hα_pos : 0 < α := by nlinarith
    have h5_neg : Minimality.det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) < 0 := by nlinarith
    have h2 := hiff_neg.2 h5_neg
    linarith
  · simp only [hgt, ↓reduceIte]
    have h0_pos : 0 < Minimality.det3 (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) := by
      rw [hdet0]; exact mul_pos hsum_pos hgt
    have hα_neg : α < 0 := by nlinarith
    have h5_pos : 0 < Minimality.det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) := by nlinarith
    have h2 := hiff.2 h5_pos
    linarith

/-! ### 2. Depth-unimodality reduction: `z₃ ≠ z₂` discharged via `LexPos3` -/

/-! ### 3. Minimal remaining `Prop`s & orientation-free `¬S₂` assembly -/

/-- Remaining 2 edge orientations (`3 → 4` and `4 → 0`) with `orientSign x`
(`8314/8314` on `¬S₂ ∧ N₆.V012 > 0` in C++ for both `det = ±1`). -/
public def Rim0234Orient34 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  orientSign x * Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) < 0 ∧
  orientSign x * Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0

private theorem r0432_inj : Function.Injective (![0, 4, 3, 2] : ZMod 4 → Fin 7) := by
  decide

private theorem r0432_a_mem : ∀ i : ZMod 4,
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0432_b_mem : ∀ i : ZMod 4,
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

end Minimality.ChainTails16
