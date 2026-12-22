module
public import Minimality.ViewP
public import Minimality.RimBridge
public import Minimality.Sym24Transport
public import Minimality.ChainTails13
public import Minimality.ChainTails15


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
  Minimality.RimBridge Minimality.CircleViews2 Minimality.ChainTails14 Minimality.ChainTails15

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

/-- Edge `0 → 2` of `0234` (`a = 0, b = 2`): `orientSign x * det3 (x 2 - x 0) (F.N 0) (F.N 2) < 0`. -/
public theorem rim0234_edge0_orient {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    orientSign x * Minimality.det3 (x 2 - x 0) (F.N 0) (F.N 2) < 0 := by
  have he : x 2 - x 0 ≠ 0 := by
    intro h0
    have h1 : ⟪F.N 1, x 2 - x 0⟫ = F.f 1 (x 2) := by
      rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero]
    rw [h0, inner_zero_right] at h1
    linarith [F.neg 1 2 (by decide)]
  have hE_ne : (frameE x 1 0 2 6).det ≠ 0 := frameE_det_ne_of_fac F
  have hx5 : x 5 - x 1 = Yf x 5 0 • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) +
      Yf x 5 2 • (x 6 - x 1) := by
    have hi := frame_eq x 1 0 2 6 hE_ne 5
    have h1 := congrArg (· - x 1) hi
    simp only [add_sub_cancel_left] at h1
    rw [h1]; ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]; ring
  have hy52_pos : 0 < Yf x 5 2 := by
    have hf05 : F.f 0 (x 5) = Yf x 5 2 * F.f 0 (x 6) := by
      have hsub : F.f 0 (x 5) = ⟪F.N 0, x 5 - x 1⟫ := by
        rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero]
      rw [hsub, hx5, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub,
        F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
      ring
    have h05 : F.f 0 (x 5) < 0 := F.neg 0 5 (by decide)
    have h06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    nlinarith
  have hdet_eq : Minimality.det3 (x 2 - x 0) (x 1 - x 0) (x 5 - x 0) =
      Yf x 5 2 * (frameE x 1 0 2 6).det := by
    have hx5' : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    have hx2' : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
    have hx1' : x 1 - x 0 = -(x 0 - x 1) := by abel
    rw [hx2', hx1', hx5', hx5]
    simp only [Minimality.det3_expand, frameE, Matrix.det_fin_three, PiLp.sub_apply,
      PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [Matrix.of_apply]; ring
  have hiff := det3_edge_normals_iff F (i := 0) (j := 2) (p := 1) (q := 5) (a := 0) (b := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) he
  have hiff_neg : 0 < Minimality.det3 (x 2 - x 0) (F.N 0) (F.N 2) ↔
      Minimality.det3 (x 2 - x 0) (x 1 - x 0) (x 5 - x 0) < 0 := by
    have hiff2 := det3_edge_normals_iff F (i := 0) (j := 2) (p := 5) (q := 1) (a := 2) (b := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) he
    rw [det3_perm23 (x 2 - x 0) (F.N 0) (F.N 2),
      det3_perm23 (x 2 - x 0) (x 1 - x 0) (x 5 - x 0)] at hiff2
    constructor
    · intro h; have := hiff2.1 (neg_lt_zero.mpr h); linarith
    · intro h; have := hiff2.2 (neg_pos.mpr h); linarith
  unfold orientSign
  rcases lt_or_gt_of_ne hE_ne with hlt | hgt
  · simp only [not_lt.mpr hlt.le, ↓reduceIte]
    have h1 : Minimality.det3 (x 2 - x 0) (x 1 - x 0) (x 5 - x 0) < 0 := by
      rw [hdet_eq]; exact mul_neg_of_pos_of_neg hy52_pos hlt
    have h2 := hiff_neg.2 h1
    linarith
  · simp only [hgt, ↓reduceIte]
    have h1 : 0 < Minimality.det3 (x 2 - x 0) (x 1 - x 0) (x 5 - x 0) := by
      rw [hdet_eq]; exact mul_pos hy52_pos hgt
    have h2 := hiff.2 h1
    linarith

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

/-- Because `(u₀, v₁, v₂)` is an orthogonal basis of `ℝ³` and `x 3 - x 2 ≠ 0`,
either `LexPos3 (z₃ - z₂)` or `LexPos3 (z₂ - z₃)` holds purely from `S0xFac 9 s0x_S24 x`. -/
public theorem lexPos3_x32_or_x23 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    let u₀ := orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)
    let v₁ := Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)
    let v₂ := -(F.N 0)
    LexPos3 ⟪x 3 - x 2, u₀⟫ ⟪x 3 - x 2, v₁⟫ ⟪x 3 - x 2, v₂⟫ ∨
    LexPos3 ⟪x 2 - x 3, u₀⟫ ⟪x 2 - x 3, v₁⟫ ⟪x 2 - x 3, v₂⟫ := by
  intro u₀ v₁ v₂
  set d := x 3 - x 2
  have hd_ne : d ≠ 0 := by
    intro h0
    have h1 : ⟪F.N 0, d⟫ = F.f 0 (x 3) := by rw [F.inner_sub, F.zero 0 2 (by decide), sub_zero]
    rw [h0, inner_zero_right] at h1
    linarith [F.neg 0 3 (by decide)]
  by_cases h0 : ⟪d, u₀⟫ = 0
  · by_cases h1 : ⟪d, v₁⟫ = 0
    · have hcr : Minimality.cross (F.N 0) (x 2 - x 0) ≠ 0 := cross_n0_x20_ne_zero F
      have h0' : ⟪d, Minimality.cross (F.N 0) (x 2 - x 0)⟫ = 0 := by
        dsimp [u₀] at h0
        rw [real_inner_smul_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (orientSign_ne_zero x)
      -- `d` is orthogonal to `cross (F.N 0) (x 2 - x 0)` and `cross (cross (F.N 0) (x 2 - x 0)) (F.N 0)`,
      -- hence parallel to `F.N 0`, so `⟪d, F.N 0⟫ ≠ 0`!
      have hv1_ne : v₁ ≠ 0 := by
        intro hv0
        have hpos := v2_v1_x20_pos F
        rw [show Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0) = v₁ from rfl,
          hv0, inner_zero_right] at hpos
        linarith
      have h2_ne : ⟪d, v₂⟫ ≠ 0 := by
        intro h2
        have hdn0 : ⟪d, F.N 0⟫ = 0 := by
          dsimp [v₂] at h2; rw [inner_neg_right, neg_eq_zero] at h2; exact h2
        obtain ⟨l, hl⟩ := exists_smul_cross (d := d) hv1_ne h0' hdn0
        have h1' : l * ⟪v₁, v₁⟫ = 0 := by
          have := h1; rw [hl, real_inner_smul_left] at this; exact this
        have hl0 : l = 0 := (mul_eq_zero.mp h1').resolve_right (inner_self_ne_zero.mpr hv1_ne)
        rw [hl0, zero_smul] at hl
        exact hd_ne hl
      rcases lt_or_gt_of_ne h2_ne with h2lt | h2gt
      · refine Or.inr (Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩)
        · rw [show x 2 - x 3 = -(x 3 - x 2) by abel, show x 3 - x 2 = d from rfl, inner_neg_left, h0, neg_zero]
        · rw [show x 2 - x 3 = -(x 3 - x 2) by abel, show x 3 - x 2 = d from rfl, inner_neg_left, h1, neg_zero]
        · rw [show x 2 - x 3 = -(x 3 - x 2) by abel, show x 3 - x 2 = d from rfl, inner_neg_left]; exact neg_pos.mpr h2lt
      · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, h2gt⟩⟩)
    · rcases lt_or_gt_of_ne h1 with h1lt | h1gt
      · refine Or.inr (Or.inr ⟨?_, Or.inl ?_⟩)
        · rw [show x 2 - x 3 = -(x 3 - x 2) by abel, show x 3 - x 2 = d from rfl, inner_neg_left, h0, neg_zero]
        · rw [show x 2 - x 3 = -(x 3 - x 2) by abel, show x 3 - x 2 = d from rfl, inner_neg_left]; exact neg_pos.mpr h1lt
      · exact Or.inl (Or.inr ⟨h0, Or.inl h1gt⟩)
  · rcases lt_or_gt_of_ne h0 with h0lt | h0gt
    · exact Or.inr (Or.inl (by rw [show x 2 - x 3 = -(x 3 - x 2) by abel, show x 3 - x 2 = d from rfl, inner_neg_left]; exact neg_pos.mpr h0lt))
    · exact Or.inl (Or.inl h0gt)

/-! ### 3. Minimal remaining `Prop`s & orientation-free `¬S₂` assembly -/

/-- Remaining 2 edge orientations (`3 → 4` and `4 → 0`) with `orientSign x`
(`8314/8314` on `¬S₂ ∧ N₆.V012 > 0` in C++ for both `det = ±1`). -/
public def Rim0234Orient34 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  orientSign x * Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) < 0 ∧
  orientSign x * Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0

/-- Remaining depth inequality on `0-2-3-4` (`z₄ < z₃ ∨ z₄ < z₀`; `8314/8314` in C++). -/
public def Z4LtZ3OrZ0 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 4 - x 3, V012 x⟫ < 0 ∨ ⟪x 4 - x 0, V012 x⟫ < 0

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

/-- Refined `¬S₂` theorem (`8329/8329` in C++, both orientations `det = ±1`):
discharges `0 → 2`, `2 → 3` orientations and `z₃ ≠ z₂` from `S0xFac 9 s0x_S24 x`. -/
public theorem g10du_closed_of_not_S2_v2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hOB : OB1 x) (hNotS2 : NotS2_V2 x F)
    (hPos : 0 < ⟪F.N 6, V012 x⟫ →
      StrictBoxL1a x F ∧ Rim0234Orient34 x F ∧ Z4LtZ3OrZ0 x)
    (hNeg : Rim02534Closed x F) :
    IsRupert (univ.image x) := by
  by_cases hn6 : 0 < ⟪F.N 6, V012 x⟫
  · obtain ⟨hStrict, hO34, hZ4⟩ := hPos hn6
    have hE_ne : (frameE x 1 0 2 6).det ≠ 0 := frameE_det_ne_of_fac F
    have h0 := rim0234_edge0_orient F
    have h1 := rim0234_edge1_orient F
    obtain ⟨c, hc0, hu⟩ := v2_u0_pos_smul_V012 F hOB
    let u₀ := orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)
    let v₁ := Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)
    let v₂ := -(F.N 0)
    have hu_eq : u₀ = c • V012 x := hu
    have h0_lt_2 : LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫ := by
      have h0z : ⟪x 2 - x 0, u₀⟫ = 0 := by
        rw [show u₀ = c • V012 x from hu_eq, real_inner_smul_right, v012_x20_eq_zero x, mul_zero]
      exact Or.inr ⟨h0z, Or.inl (v2_v1_x20_pos F)⟩
    have h32_or := lexPos3_x32_or_x23 F
    rcases lt_or_gt_of_ne hE_ne with hdet_lt | hdet_gt
    · -- `det < 0`: `orientSign x = -1`, so use reversed rim `![0, 4, 3, 2]`
      have hos : orientSign x = -1 := by unfold orientSign; simp [not_lt.mpr hdet_lt.le]
      unfold Rim0234Orient34 at hO34
      rw [hos] at h0 h1 hO34
      have hrim_rev : ∀ i : ZMod 4, Minimality.det3
          (x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
           x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i))
          (F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i))
          (F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i)) < 0 := by
        intro i; fin_cases i
        · change Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
          rw [show x 4 - x 0 = -(x 0 - x 4) by abel]
          have hd : Minimality.det3 (-(x 0 - x 4)) (F.N 4) (F.N 3) =
              -Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) := by
            simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
          rw [hd]; linarith [hO34.2]
        · change Minimality.det3 (x 3 - x 4) (F.N 8) (F.N 3) < 0
          rw [show x 3 - x 4 = -(x 4 - x 3) by abel]
          have hd : Minimality.det3 (-(x 4 - x 3)) (F.N 8) (F.N 3) =
              -Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) := by
            simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
          rw [hd]; linarith [hO34.1]
        · change Minimality.det3 (x 2 - x 3) (F.N 7) (F.N 6) < 0
          rw [show x 2 - x 3 = -(x 3 - x 2) by abel]
          have hd : Minimality.det3 (-(x 3 - x 2)) (F.N 7) (F.N 6) =
              -Minimality.det3 (x 3 - x 2) (F.N 7) (F.N 6) := by
            simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
          rw [hd]; linarith [h1]
        · change Minimality.det3 (x 0 - x 2) (F.N 0) (F.N 2) < 0
          rw [show x 0 - x 2 = -(x 2 - x 0) by abel]
          have hd : Minimality.det3 (-(x 2 - x 0)) (F.N 0) (F.N 2) =
              -Minimality.det3 (x 2 - x 0) (F.N 0) (F.N 2) := by
            simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
          rw [hd]; linarith [h0]
      have hfaceA_rev : ∀ i : ZMod 4,
          LexPos3 (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), u₀⟫)
                  (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), v₁⟫)
                  (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), v₂⟫) := by
        intro i; fin_cases i
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hStrict.1))
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hNotS2.2))
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hStrict.2))
        · have h0u : -⟪F.N 0, u₀⟫ = 0 := by rw [hu_eq, real_inner_smul_right, v012_f0_eq_zero F, mul_zero, neg_zero]
          have h0v1 : -⟪F.N 0, v₁⟫ = 0 := by
            dsimp [v₁]
            have h : ⟪F.N 0, Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫ = 0 := by
              simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
            rw [h, neg_zero]
          have h0v2 : 0 < -⟪F.N 0, v₂⟫ := by dsimp [v₂]; rw [inner_neg_right, neg_neg]; exact nn24 F 0
          exact Or.inr ⟨h0u, Or.inr ⟨h0v1, h0v2⟩⟩
      have hfaceB_rev : ∀ i : ZMod 4,
          LexPos3 ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), u₀⟫
                  ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), v₁⟫
                  ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), v₂⟫ := by
        intro i; fin_cases i
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hn6)
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
      refine isRupert_of_c012_tie_02_mm_oriented F (by decide : 3 ≤ 4) ![0, 4, 3, 2] r0432_inj
        ![4, 8, 7, 0] ![3, 3, 6, 2] r0432_a_mem r0432_b_mem hrim_rev hfaceA_rev hfaceB_rev ?_
      rcases h32_or with h3_gt_2 | h2_gt_3
      · refine ⟨2, fun i hi => ?_⟩
        fin_cases i
        · refine Or.inl ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
        · rcases hZ4 with hz43 | hz40
          · refine Or.inr (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
            rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz43)
          · refine Or.inl (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz40)
        · exact False.elim (hi rfl)
        · refine Or.inl ?_; change LexPos3 ⟪x 3 - x 2, u₀⟫ ⟪x 3 - x 2, v₁⟫ ⟪x 3 - x 2, v₂⟫; exact h3_gt_2
      · refine ⟨3, fun i hi => ?_⟩
        fin_cases i
        · refine Or.inl ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
        · rcases hZ4 with hz43 | hz40
          · refine Or.inr (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
            rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz43)
          · refine Or.inl (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz40)
        · refine Or.inr ?_; change LexPos3 ⟪x 2 - x 3, u₀⟫ ⟪x 2 - x 3, v₁⟫ ⟪x 2 - x 3, v₂⟫; exact h2_gt_3
        · exact False.elim (hi rfl)
    · -- `det > 0`: `orientSign x = 1`, use `![0, 2, 3, 4]`
      have hos : orientSign x = 1 := by unfold orientSign; simp [hdet_gt]
      unfold Rim0234Orient34 at hO34
      rw [hos, one_mul] at h0 h1 hO34
      have hrim : Rim0234Orientation x F := by
        intro i; fin_cases i
        · exact h0
        · exact h1
        · exact hO34.1
        · change Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0
          simpa using hO34.2
      -- Reuse `isRupert_of_c012_tie_02_mm_oriented` with `h32_or`
      have hfaceA : ∀ i : ZMod 4,
          LexPos3 (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), u₀⟫)
                  (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), v₁⟫)
                  (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), v₂⟫) := by
        intro i; fin_cases i
        · have h0u : -⟪F.N 0, u₀⟫ = 0 := by rw [hu_eq, real_inner_smul_right, v012_f0_eq_zero F, mul_zero, neg_zero]
          have h0v1 : -⟪F.N 0, v₁⟫ = 0 := by
            dsimp [v₁]
            have h : ⟪F.N 0, Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫ = 0 := by
              simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
            rw [h, neg_zero]
          have h0v2 : 0 < -⟪F.N 0, v₂⟫ := by dsimp [v₂]; rw [inner_neg_right, neg_neg]; exact nn24 F 0
          exact Or.inr ⟨h0u, Or.inr ⟨h0v1, h0v2⟩⟩
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hStrict.2))
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hNotS2.2))
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hStrict.1))
      have hfaceB : ∀ i : ZMod 4,
          LexPos3 ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), u₀⟫
                  ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), v₁⟫
                  ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), v₂⟫ := by
        intro i; fin_cases i
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hn6)
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
      have ha_mem : ∀ i : ZMod 4,
          (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) ∧
          (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) := by
        intro i; fin_cases i <;> decide
      have hb_mem : ∀ i : ZMod 4,
          (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) ∧
          (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) := by
        intro i; fin_cases i <;> decide
      refine isRupert_of_c012_tie_02_mm_oriented F (by decide : 3 ≤ 4) ![0, 2, 3, 4]
        (by decide : Function.Injective (![0, 2, 3, 4] : ZMod 4 → Fin 7))
        ![0, 7, 8, 4] ![2, 6, 3, 3] ha_mem hb_mem hrim hfaceA hfaceB ?_
      rcases h32_or with h3_gt_2 | h2_gt_3
      · refine ⟨2, fun i hi => ?_⟩
        fin_cases i
        · refine Or.inr ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
        · refine Or.inr ?_; change LexPos3 ⟪x 3 - x 2, u₀⟫ ⟪x 3 - x 2, v₁⟫ ⟪x 3 - x 2, v₂⟫; exact h3_gt_2
        · exact False.elim (hi rfl)
        · rcases hZ4 with hz43 | hz40
          · refine Or.inl (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
            rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz43)
          · refine Or.inr (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz40)
      · refine ⟨1, fun i hi => ?_⟩
        fin_cases i
        · refine Or.inr ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
        · exact False.elim (hi rfl)
        · refine Or.inl ?_; change LexPos3 ⟪x 2 - x 3, u₀⟫ ⟪x 2 - x 3, v₁⟫ ⟪x 2 - x 3, v₂⟫; exact h2_gt_3
        · rcases hZ4 with hz43 | hz40
          · refine Or.inl (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
            rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz43)
          · refine Or.inr (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz40)
  · exact hNeg (not_lt.mp hn6)

end Minimality.ChainTails16
