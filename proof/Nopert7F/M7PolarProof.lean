module

public import Nopert7F.M7PolarBounds

@[expose] public section

/-!
# M7 all-centers polar proof: quadratic wrapper, low-`S`, pentagon, and `S = 1`

Completes the analytical reduction lemmas from `7f/POLARS.md` §§3–6 on top of
`Nopert7F.M7PolarBounds`:

1. **Quadratic convex-combination wrapper** (`quad_ge_of_polarVal`):
   Any quadratic `P` on `ℝ × ℝ × ℝ` satisfies
   `P(∑ i, w i • v i) = ∑ i, ∑ j, w i * w j * polarVal P (v i) (v j)`
   for weights `w` with `∑ i, w i = 1`, hence `m ≤ P x` for every
   `x ∈ convexHull ℝ (Set.range vert)` whenever `m ≤ polarVal P (vert i) (vert j)`
   for all vertex pairs `(i, j)`.
   Applied to `Ep` (`≥ 3`) and `Eq80F` (`≥ 67/49`).

2. **Low-`S` (`S ≤ 1/2`) band inequalities** (`POLARS.md` §3):
   Exact values of `K = (38*c - 11)/(22*c - 27)` for all four bands,
   `-1/2 ≤ r·u ≤ R` bounds, and strict negativity of all three chain
   numerators `6→4`, `4→0`, `0→9`.

3. **Pentagon (`1/2 ≤ S < 1`) depth & foot lemmas** (`POLARS.md` §4):
   `H1 < H8`, the exact equivalence `H3 < H9 ↔ 0 < E(r_i)`, the exact foot
   equation `(δ + 3*q) * α * L(foot) = (4/7) * F`, the branch analysis for
   `E(q) > 0` vs `E(q) ≤ 0`, and non-parallelism at `H1 = H3`.

4. **`S = 1` boundary lower bound** (`POLARS.md` §6):
   `2/13 ≤ r_i` for every coordinate on the boundary `S = 1`.
-/

namespace Nopert7F.M7PolarProof

open Nopert7F.M7PolarBounds
open Finset

/-! ### 1. Quadratic convex-combination wrapper -/

/-- Coordinatewise scalar multiplication and addition on `ℝ³` as `ℝ × ℝ × ℝ`. -/
abbrev P3 := ℝ × ℝ × ℝ

/-- Standard symmetric bilinear expansion of a quadratic polynomial on `ℝ × ℝ × ℝ`. -/
structure IsQuad3 (P : P3 → ℝ) (B : P3 → P3 → ℝ) (L : P3 → ℝ) (c : ℝ) : Prop where
  eq : ∀ x : P3, P x = B x x + L x + c
  bsym : ∀ x y : P3, B x y = B y x
  badd_l : ∀ x y z : P3, B (x + y) z = B x z + B y z
  bsmul_l : ∀ (a : ℝ) (x y : P3), B (a • x) y = a * B x y
  bzero_l : ∀ y : P3, B 0 y = 0
  ladd : ∀ x y : P3, L (x + y) = L x + L y
  lsmul : ∀ (a : ℝ) (x : P3), L (a • x) = a * L x
  lzero : L 0 = 0

private theorem IsQuad3.badd_r {P B L c} (h : IsQuad3 P B L c) (x y z : P3) :
    B x (y + z) = B x y + B x z := by
  rw [h.bsym, h.badd_l, h.bsym y x, h.bsym z x]

private theorem IsQuad3.bsmul_r {P B L c} (h : IsQuad3 P B L c) (a : ℝ) (x y : P3) :
    B x (a • y) = a * B x y := by
  rw [h.bsym, h.bsmul_l, h.bsym y x]

private theorem IsQuad3.bzero_r {P B L c} (h : IsQuad3 P B L c) (x : P3) :
    B x 0 = 0 := by
  rw [h.bsym, h.bzero_l]

private theorem IsQuad3.bsum_l {ι : Type*} {P B L c} (h : IsQuad3 P B L c)
    (s : Finset ι) (f : ι → P3) (y : P3) :
    B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.bzero_l]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, h.badd_l, ih, Finset.sum_insert ha]

private theorem IsQuad3.bsum_r {ι : Type*} {P B L c} (h : IsQuad3 P B L c)
    (s : Finset ι) (x : P3) (f : ι → P3) :
    B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.bzero_r]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, h.badd_r, ih, Finset.sum_insert ha]

private theorem IsQuad3.lsum {ι : Type*} {P B L c} (h : IsQuad3 P B L c)
    (s : Finset ι) (f : ι → P3) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.lzero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, h.ladd, ih, Finset.sum_insert ha]

/-- For a quadratic `P(x) = B(x,x) + L(x) + c`, `polarVal P v w = B v w + (L v + L w)/2 + c`. -/
theorem IsQuad3.polarVal_eq {P B L c} (h : IsQuad3 P B L c) (v w : P3) :
    polarVal P v w = B v w + (L v + L w) / 2 + c := by
  have hmid : ((v.1 + w.1) / 2, (v.2.1 + w.2.1) / 2, (v.2.2 + w.2.2) / 2) =
      (1 / 2 : ℝ) • (v + w) := by
    ext <;> simp [div_eq_mul_inv] <;> ring
  unfold polarVal
  rw [hmid, h.eq, h.eq, h.eq, h.bsmul_l, h.bsmul_r, h.badd_l, h.badd_r, h.badd_r,
    h.bsym w v, h.lsmul, h.ladd]
  ring

/-- Key quadratic convex-combination identity:
`P(∑ w_i v_i) = ∑_i ∑_j w_i w_j polarVal P v_i v_j` when `∑ w_i = 1`. -/
theorem IsQuad3.eval_combo {ι : Type*} [Fintype ι] {P B L c} (h : IsQuad3 P B L c)
    (w : ι → ℝ) (v : ι → P3) (hsum : ∑ i, w i = 1) :
    P (∑ i, w i • v i) = ∑ i, ∑ j, w i * w j * polarVal P (v i) (v j) := by
  rw [h.eq, h.bsum_l, h.lsum]
  have hB : ∑ i, B (w i • v i) (∑ j, w j • v j) = ∑ i, ∑ j, w i * w j * B (v i) (v j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.bsmul_l, h.bsum_r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.bsmul_r]; ring
  have hL : ∑ i, L (w i • v i) = ∑ i, ∑ j, w i * w j * ((L (v i) + L (v j)) / 2) := by
    have h1 : ∑ i, ∑ j, w i * w j * (L (v i) / 2) = (∑ i, w i * L (v i)) / 2 := by
      have : ∑ i, ∑ j, w i * w j * (L (v i) / 2) = ∑ i, w i * (L (v i) / 2) * (∑ j, w j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hsum]
      simp only [mul_one, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, ∑ j, w i * w j * (L (v j) / 2) = (∑ j, w j * L (v j)) / 2 := by
      rw [Finset.sum_comm]
      have : ∑ j, ∑ i, w i * w j * (L (v j) / 2) = ∑ j, w j * (L (v j) / 2) * (∑ i, w i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hsum]
      simp only [mul_one, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    calc ∑ i, L (w i • v i)
        = ∑ i, w i * L (v i) := Finset.sum_congr rfl fun i _ => h.lsmul _ _
      _ = (∑ i, w i * L (v i)) / 2 + (∑ j, w j * L (v j)) / 2 := by ring
      _ = ∑ i, ∑ j, w i * w j * (L (v i) / 2) + ∑ i, ∑ j, w i * w j * (L (v j) / 2) := by
          rw [h1, h2]
      _ = ∑ i, ∑ j, w i * w j * ((L (v i) + L (v j)) / 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hc : c = ∑ i, ∑ j, w i * w j * c := by
    calc c = (∑ i, w i) * ((∑ j, w j) * c) := by rw [hsum, one_mul, one_mul]
      _ = ∑ i, w i * ((∑ j, w j) * c) := by rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, w i * w j * c := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [hB, hL]
  conv_lhs => rw [hc]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.polarVal_eq]; ring

/-- Lower bound on a convex hull of finitely many vertices from all pairwise `polarVal` bounds. -/
theorem IsQuad3.ge_of_mem_convexHull {ι : Type*} [Fintype ι] {P B L c : _}
    (h : IsQuad3 P B L c) (v : ι → P3) (m : ℝ)
    (hm : ∀ i j : ι, m ≤ polarVal P (v i) (v j))
    {x : P3} (hx : x ∈ convexHull ℝ (Set.range v)) :
    m ≤ P x := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨κ, _, w, y, hw0, hw1, hy, rfl⟩ := hx
  choose idx hidx using hy
  have heq : ∑ a : κ, w a • y a = ∑ i : ι, (∑ a : κ with idx a = i, w a) • v i := by
    calc ∑ a : κ, w a • y a
        = ∑ a : κ, w a • v (idx a) := Finset.sum_congr rfl fun a _ => by rw [← hidx a]
      _ = ∑ i : ι, ∑ a : κ with idx a = i, w a • v i := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      _ = ∑ i : ι, (∑ a : κ with idx a = i, w a) • v i :=
          Finset.sum_congr rfl fun i _ => (Finset.sum_smul).symm
  set W : ι → ℝ := fun i => ∑ a : κ with idx a = i, w a
  have hW0 : ∀ i, 0 ≤ W i := fun i => Finset.sum_nonneg fun a _ => hw0 a
  have hW1 : ∑ i, W i = 1 := by
    have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := idx) (f := w) (fun _ _ => Finset.mem_univ _)
    simpa [W] using this.trans hw1
  rw [heq, h.eval_combo W v hW1]
  have hlb : ∑ i : ι, ∑ j : ι, W i * W j * m = m := by
    have hinner : ∀ i : ι, ∑ j : ι, W i * W j * m = W i * ((∑ j, W j) * m) := fun i => by
      rw [hW1, one_mul]
      calc ∑ j, W i * W j * m = ∑ j, W j * (W i * m) := Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j, W j) * (W i * m) := (Finset.sum_mul _ _ _).symm
        _ = W i * m := by rw [hW1, one_mul]
    calc ∑ i, ∑ j, W i * W j * m
        = ∑ i, W i * ((∑ j, W j) * m) := Finset.sum_congr rfl fun i _ => hinner i
      _ = (∑ i, W i) * ((∑ j, W j) * m) := by rw [← Finset.sum_mul]
      _ = m := by rw [hW1, one_mul, one_mul]
  rw [← hlb]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (hm i j) (mul_nonneg (hW0 i) (hW0 j))

/-- Quadratic decomposition of `Ep`. -/
noncomputable def BEp (x y : P3) : ℝ :=
  -63 * (x.1 * (y.1 + y.2.1 + y.2.2) + y.1 * (x.1 + x.2.1 + x.2.2)) / 2 -
    51 * (x.1 + x.2.1 + x.2.2) * (y.1 + y.2.1 + y.2.2) +
    441 * (x.1 * y.2.1 + y.1 * x.2.1) / 2 +
    21 * ((x.1 + x.2.1 + x.2.2) * y.2.1 + (y.1 + y.2.1 + y.2.2) * x.2.1) / 2

def LEp (x : P3) : ℝ :=
  63 * x.1 + 102 * (x.1 + x.2.1 + x.2.2) - 21 * x.2.1

theorem isQuad3_Ep : IsQuad3 Ep BEp LEp (-51) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> simp only [Ep, E, BEp, LEp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> ring

/-- Pointwise bound `3 ≤ Ep x` on the convex hull of the 8 M7 polytope vertices. -/
theorem ep_ge_three_on_hull {x : P3} (hx : x ∈ convexHull ℝ (Set.range vert)) :
    (3 : ℝ) ≤ Ep x :=
  isQuad3_Ep.ge_of_mem_convexHull vert 3 ep_polar_ge_three hx

/-- Quadratic decomposition of `Eq80F`. -/
noncomputable def BEq80F (x y : P3) : ℝ :=
  -63 * (x.1 * (y.1 + y.2.1 + y.2.2) + y.1 * (x.1 + x.2.1 + x.2.2)) / 2 -
    51 * (x.1 + x.2.1 + x.2.2) * (y.1 + y.2.1 + y.2.2) +
    441 * (x.1 * y.2.2 + y.1 * x.2.2) / 2 +
    21 * ((x.1 + x.2.1 + x.2.2) * y.2.2 + (y.1 + y.2.1 + y.2.2) * x.2.2) / 2 +
    80 * (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2) -
    80 * 11 / 49 * (x.1 + x.2.1 + x.2.2) * (y.1 + y.2.1 + y.2.2)

noncomputable def LEq80F (x : P3) : ℝ :=
  63 * x.1 + 102 * (x.1 + x.2.1 + x.2.2) - 21 * x.2.2 - 80 * (x.2.2 + x.1) -
    80 * 4 / 7 * (x.1 + x.2.1 + x.2.2) +
    80 * 22 / 49 * (x.1 + x.2.1 + x.2.2)

theorem isQuad3_Eq80F : IsQuad3 Eq80F BEq80F LEq80F (-51 + 80 * 4 / 7 - 80 * 11 / 49) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> simp only [Eq80F, E, F, BEq80F, LEq80F, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> ring

/-- Pointwise bound `67/49 ≤ Eq80F x` on the convex hull of the 8 M7 polytope vertices. -/
theorem eq80f_ge_on_hull {x : P3} (hx : x ∈ convexHull ℝ (Set.range vert)) :
    (67 / 49 : ℝ) ≤ Eq80F x :=
  isQuad3_Eq80F.ge_of_mem_convexHull vert (67 / 49) eq80f_polar_ge hx

/-! ### 2. Low-`S` (`S ≤ 1/2`) band lemmas (`POLARS.md` §3) -/

/-- `K = (38*c - 11)/(22*c - 27)` for `u = (1, -c, -c)`. -/
noncomputable def K_of (c : ℝ) : ℝ := (38 * c - 11) / (22 * c - 27)

/-- Exact `G * u` proportionality: for `G = I + (11/16)J` and `u = (1, -c, -c)`,
`Gu = ((27 - 22c)/16, (11 - 38c)/16, (11 - 38c)/16)`, which is `((22c - 27)/16) • (-1, -K, -K)`. -/
theorem gu_proportional (c : ℝ) (hc : 22 * c - 27 ≠ 0) :
    let s := 1 - 2 * c
    let g0 := 1 + (11 / 16 : ℝ) * s
    let g1 := -c + (11 / 16 : ℝ) * s
    g0 = ((22 * c - 27) / 16) * (-1) ∧
    g1 = ((22 * c - 27) / 16) * (-K_of c) := by
  dsimp only [K_of]
  constructor
  · ring
  · have hmul : ((22 * c - 27) / 16) * (-((38 * c - 11) / (22 * c - 27))) =
        (11 - 38 * c) / 16 := by
      field_simp [hc]; ring
    linarith [hmul]

theorem K_band1 : K_of 2 = 65 / 17 := by simp only [K_of]; norm_num
theorem K_band2 : K_of (23 / 10) = 191 / 59 := by simp only [K_of]; norm_num
theorem K_band3 : K_of (27 / 10) = 229 / 81 := by simp only [K_of]; norm_num
theorem K_band4 : K_of 3 = 103 / 39 := by simp only [K_of]; norm_num

/-- Helper for the three strict chain numerators in `POLARS.md` §3. -/
theorem low_S_chains {R rj rk K : ℝ}
    (_hR : 0 ≤ R) (_hrj : 0 ≤ rj) (hrk : 0 ≤ rk)
    (hjR : rj ≤ R) (hK : 0 < K)
    (h64 : 2 * rj < K)
    (h40 : K * R < 1 - rj)
    (h09 : R + rj < 1) :
    -K * (1 + 2 * R + 2 * rk) + 2 * (1 + K) * rj < 0 ∧
    -(1 - rj + 2 * rk) + K * R < 0 ∧
    -K * (1 - R - rj) - (1 + K) * rk < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · nlinarith

/-- Band 1: `R ≤ 1/5`, `S ≤ 1/2`, `c = 2`, `K = 65/17`. -/
theorem low_S_band1 {R rj rk : ℝ}
    (hR : 0 ≤ R) (hrj : 0 ≤ rj) (hrk : 0 ≤ rk)
    (hjR : rj ≤ R) (_hkR : rk ≤ R)
    (hRu : R ≤ 1 / 5) (hS : R + rj + rk ≤ 1 / 2) :
    -1 / 2 ≤ (1 + 2) * R - 2 * (R + rj + rk) ∧
    (1 + 2) * R - 2 * (R + rj + rk) ≤ R ∧
    -K_of 2 * (1 + 2 * R + 2 * rk) + 2 * (1 + K_of 2) * rj < 0 ∧
    -(1 - rj + 2 * rk) + K_of 2 * R < 0 ∧
    -K_of 2 * (1 - R - rj) - (1 + K_of 2) * rk < 0 := by
  have hK := K_band1
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hK]
  exact low_S_chains hR hrj hrk hjR (by norm_num) (by linarith) (by linarith) (by linarith)

/-- Band 2: `1/5 ≤ R ≤ 23/100`, `S ≤ 1/2`, `c = 23/10`, `K = 191/59`. -/
theorem low_S_band2 {R rj rk : ℝ}
    (hR : 0 ≤ R) (hrj : 0 ≤ rj) (hrk : 0 ≤ rk)
    (hjR : rj ≤ R) (_hkR : rk ≤ R)
    (hRl : 1 / 5 ≤ R) (hRu : R ≤ 23 / 100) (hS : R + rj + rk ≤ 1 / 2) :
    -1 / 2 ≤ (1 + 23 / 10) * R - (23 / 10) * (R + rj + rk) ∧
    (1 + 23 / 10) * R - (23 / 10) * (R + rj + rk) ≤ R ∧
    -K_of (23 / 10) * (1 + 2 * R + 2 * rk) + 2 * (1 + K_of (23 / 10)) * rj < 0 ∧
    -(1 - rj + 2 * rk) + K_of (23 / 10) * R < 0 ∧
    -K_of (23 / 10) * (1 - R - rj) - (1 + K_of (23 / 10)) * rk < 0 := by
  have hK := K_band2
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hK]
  exact low_S_chains hR hrj hrk hjR (by norm_num) (by linarith) (by linarith) (by linarith)

/-- Band 3: `23/100 ≤ R ≤ 1/4`, `S ≤ 1/2`, `c = 27/10`, `K = 229/81`. -/
theorem low_S_band3 {R rj rk : ℝ}
    (hR : 0 ≤ R) (hrj : 0 ≤ rj) (hrk : 0 ≤ rk)
    (hjR : rj ≤ R) (_hkR : rk ≤ R)
    (hRl : 23 / 100 ≤ R) (hRu : R ≤ 1 / 4) (hS : R + rj + rk ≤ 1 / 2) :
    -1 / 2 ≤ (1 + 27 / 10) * R - (27 / 10) * (R + rj + rk) ∧
    (1 + 27 / 10) * R - (27 / 10) * (R + rj + rk) ≤ R ∧
    -K_of (27 / 10) * (1 + 2 * R + 2 * rk) + 2 * (1 + K_of (27 / 10)) * rj < 0 ∧
    -(1 - rj + 2 * rk) + K_of (27 / 10) * R < 0 ∧
    -K_of (27 / 10) * (1 - R - rj) - (1 + K_of (27 / 10)) * rk < 0 := by
  have hK := K_band3
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hK]
  exact low_S_chains hR hrj hrk hjR (by norm_num) (by linarith) (by linarith) (by linarith)

/-- Band 4: `1/4 ≤ R ≤ 11/39`, `S ≤ 1/2`, `c = 3`, `K = 103/39`. -/
theorem low_S_band4 {R rj rk : ℝ}
    (hR : 0 ≤ R) (hrj : 0 ≤ rj) (hrk : 0 ≤ rk)
    (hjR : rj ≤ R) (_hkR : rk ≤ R)
    (hRl : 1 / 4 ≤ R) (hRu : R ≤ 11 / 39) (hS : R + rj + rk ≤ 1 / 2) :
    -1 / 2 ≤ (1 + 3) * R - 3 * (R + rj + rk) ∧
    (1 + 3) * R - 3 * (R + rj + rk) ≤ R ∧
    -K_of 3 * (1 + 2 * R + 2 * rk) + 2 * (1 + K_of 3) * rj < 0 ∧
    -(1 - rj + 2 * rk) + K_of 3 * R < 0 ∧
    -K_of 3 * (1 - R - rj) - (1 + K_of 3) * rk < 0 := by
  have hK := K_band4
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hK]
  exact low_S_chains hR hrj hrk hjR (by norm_num) (by linarith) (by linarith) (by linarith)

/-! ### 3. Pentagon (`1/2 ≤ S < 1`) depth & foot lemmas (`POLARS.md` §4) -/

/-- Exact comparison `H_1 < H_8` at `u_0 = (1, 1, 1 + δ/R)`. -/
theorem pentagon_H1_lt_H8 {R δ rj : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hrj : 0 ≤ rj)
    (_hδ_le : δ ≤ 1 / 2) :
    let ε := δ / R
    ε / (δ + 3 * rj) < (147 + 77 * ε) / (44 * δ + 84 * rj) := by
  dsimp only
  have hd1 : 0 < δ + 3 * rj := by linarith
  have hd2 : 0 < 44 * δ + 84 * rj := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  have hR_le : δ / R = δ / R := rfl
  nlinarith [div_mul_cancel₀ δ hR.ne', mul_pos hδ hd2]

/-- Exact equivalence `H_3 < H_9 ↔ 0 < E(r_i)` at `u_0 = (1, 1, 1 + δ/R)`. -/
theorem pentagon_H3_lt_H9_iff {R p q ri : ℝ}
    (hR : 0 < R) (hδ : 0 < 1 - (R + p + q)) (hri : 0 ≤ ri) :
    let δ := 1 - (R + p + q)
    let ε := δ / R
    ε / (δ + 3 * ri) < (147 - 7 * ε) / (44 * δ + 84 * R) ↔ 0 < E R p q ri := by
  dsimp only
  set δ := 1 - (R + p + q)
  have hd1 : 0 < δ + 3 * ri := by linarith
  have hd2 : 0 < 44 * δ + 84 * R := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  have hid : ((147 - 7 * (δ / R)) * (δ + 3 * ri) - (δ / R) * (44 * δ + 84 * R)) * R =
      E R p q ri := by
    simp only [E]
    field_simp [hR.ne']
    ring
  constructor
  · intro h
    rw [← hid]
    exact mul_pos (sub_pos.mpr h) hR
  · intro h
    rw [← hid] at h
    exact sub_pos.mp (pos_of_mul_pos_left h hR.le)

/-- Exact foot-line identity `(δ + 3*q) * α * L(foot) = (4/7) * F` from `POLARS.md` §4. -/
theorem foot_line_identity {R p q : ℝ} (hδ_pos : 0 < 1 - (R + p + q) + 3 * q)
    (hα_ne : (1 - (R + p + q)) ^ 2 * (-11 / 49) + (R ^ 2 + p ^ 2 + (1 - q) ^ 2) ≠ 0) :
    let δ := 1 - (R + p + q)
    let r0 := p; let r1 := q; let r2 := R
    -- n = e_1 - r = (-p, 1 - q, -R), G⁻¹ = I - (11/49) J
    let sn := (-r0) + (1 - r1) + (-r2) -- = δ
    let gn0 := -r0 - (11 / 49) * sn
    let gn1 := (1 - r1) - (11 / 49) * sn
    let gn2 := -r2 - (11 / 49) * sn
    let α := (-r0) * gn0 + (1 - r1) * gn1 + (-r2) * gn2
    -- Y_1 = (1, -2, 1) / (δ + 3q)
    let y0 := 1 / (δ + 3 * q)
    let y1 := -2 / (δ + 3 * q)
    let y2 := 1 / (δ + 3 * q)
    -- foot = Y_1 + 3 * G⁻¹n / ((δ + 3q) * α)
    let t := 3 / ((δ + 3 * q) * α)
    let f0 := y0 + t * gn0
    let f1 := y1 + t * gn1
    let f2 := y2 + t * gn2
    let Lf := -(1 + r0 * f0 + r1 * f1 + r2 * f2) / 7 - f0 / 3 - 11 * f2 / 21
    (δ + 3 * q) * α * Lf = (4 / 7) * F R p q := by
  dsimp only
  have hsn : -p + (1 - q) + -R = 1 - (R + p + q) := by ring
  rw [hsn]
  set δ := 1 - (R + p + q) with hδ_def
  set α_v := -p * (-p - 11 / 49 * δ) + (1 - q) * (1 - q - 11 / 49 * δ) +
      -R * (-R - 11 / 49 * δ) with hα_def
  have hα_eq : α_v = δ ^ 2 * (-11 / 49) + (R ^ 2 + p ^ 2 + (1 - q) ^ 2) := by
    rw [hα_def]; ring
  have hα' : α_v ≠ 0 := by rwa [hα_eq]
  have hterm : (δ + 3 * q) * α_v *
      (-(1 + p * (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-p - 11 / 49 * δ)) +
            q * (-2 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (1 - q - 11 / 49 * δ)) +
            R * (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-R - 11 / 49 * δ))) / 7 -
        (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-p - 11 / 49 * δ)) / 3 -
        11 * (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-R - 11 / 49 * δ)) / 21) =
      (4 / 7) * F R p q := by
    have hL_lin : -(1 + p * (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-p - 11 / 49 * δ)) +
            q * (-2 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (1 - q - 11 / 49 * δ)) +
            R * (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-R - 11 / 49 * δ))) / 7 -
        (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-p - 11 / 49 * δ)) / 3 -
        11 * (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-R - 11 / 49 * δ)) / 21 =
      -(1 + (p - 2 * q + R) / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) *
          (p * (-p - 11 / 49 * δ) + q * (1 - q - 11 / 49 * δ) + R * (-R - 11 / 49 * δ))) / 7 -
        (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-p - 11 / 49 * δ)) / 3 -
        11 * (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-R - 11 / 49 * δ)) / 21 := by ring
    rw [hL_lin]
    have h1 : (δ + 3 * q) * α_v * (1 / (δ + 3 * q)) = α_v := by field_simp [hδ_pos.ne']
    have h2 : (δ + 3 * q) * α_v * (3 / ((δ + 3 * q) * α_v)) = 3 := by
      field_simp [hδ_pos.ne', hα']
    have hnum : (δ + 3 * q) * α_v *
        (-(1 + (p - 2 * q + R) / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) *
            (p * (-p - 11 / 49 * δ) + q * (1 - q - 11 / 49 * δ) + R * (-R - 11 / 49 * δ))) / 7 -
          (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-p - 11 / 49 * δ)) / 3 -
          11 * (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-R - 11 / 49 * δ)) / 21) =
        -((δ + 3 * q) * α_v + (p - 2 * q + R) * α_v + 3 *
            (p * (-p - 11 / 49 * δ) + q * (1 - q - 11 / 49 * δ) + R * (-R - 11 / 49 * δ))) / 7 -
          (α_v + 3 * (-p - 11 / 49 * δ)) / 3 -
          11 * (α_v + 3 * (-R - 11 / 49 * δ)) / 21 := by
      have hd : (δ + 3 * q) * α_v * ((p - 2 * q + R) / (δ + 3 * q)) = (p - 2 * q + R) * α_v := by
        field_simp [hδ_pos.ne']
      calc (δ + 3 * q) * α_v *
            (-(1 + (p - 2 * q + R) / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) *
                (p * (-p - 11 / 49 * δ) + q * (1 - q - 11 / 49 * δ) + R * (-R - 11 / 49 * δ))) / 7 -
              (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-p - 11 / 49 * δ)) / 3 -
              11 * (1 / (δ + 3 * q) + 3 / ((δ + 3 * q) * α_v) * (-R - 11 / 49 * δ)) / 21)
          = -((δ + 3 * q) * α_v + (δ + 3 * q) * α_v * ((p - 2 * q + R) / (δ + 3 * q)) +
                ((δ + 3 * q) * α_v * (3 / ((δ + 3 * q) * α_v))) *
                  (p * (-p - 11 / 49 * δ) + q * (1 - q - 11 / 49 * δ) + R * (-R - 11 / 49 * δ))) / 7 -
              ((δ + 3 * q) * α_v * (1 / (δ + 3 * q)) +
                ((δ + 3 * q) * α_v * (3 / ((δ + 3 * q) * α_v))) * (-p - 11 / 49 * δ)) / 3 -
              11 * ((δ + 3 * q) * α_v * (1 / (δ + 3 * q)) +
                ((δ + 3 * q) * α_v * (3 / ((δ + 3 * q) * α_v))) * (-R - 11 / 49 * δ)) / 21 := by ring
        _ = -((δ + 3 * q) * α_v + (p - 2 * q + R) * α_v + 3 *
                (p * (-p - 11 / 49 * δ) + q * (1 - q - 11 / 49 * δ) + R * (-R - 11 / 49 * δ))) / 7 -
              (α_v + 3 * (-p - 11 / 49 * δ)) / 3 -
              11 * (α_v + 3 * (-R - 11 / 49 * δ)) / 21 := by rw [hd, h1, h2]
    rw [hnum, hα_eq]
    simp only [F]
    rw [← hδ_def]
    ring
  exact hterm

/-- In the kept branch (`E(q) ≤ 0`), `Eq80F ≥ 67/49` forces `F < 0` strictly. -/
theorem foot_F_neg_of_Eq_nonpos {v : P3}
    (hv : v ∈ convexHull ℝ (Set.range vert))
    (hEq : E v.1 v.2.1 v.2.2 v.2.2 ≤ 0) :
    F v.1 v.2.1 v.2.2 < 0 := by
  have h := eq80f_ge_on_hull hv
  simp only [Eq80F] at h
  linarith

/-- Non-parallelism at `H_1 = H_3`: the `k`-component of `G⁻¹n` is `-R - 11*δ/49 < 0`. -/
theorem ginv_n_k_neg {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) :
    -R - (11 / 49) * δ < 0 := by
  linarith

/-! ### 4. Boundary `S = 1` lower bound (`POLARS.md` §6) -/

/-- On the boundary `S = 1`, every coordinate satisfies `2/13 ≤ r_i` (in particular `r_i > 0`). -/
theorem boundary_S1_pos {r0 r1 r2 : ℝ}
    (hS : r0 + r1 + r2 = 1)
    (h0 : r0 ≤ 11 / 26) (h1 : r1 ≤ 11 / 26) (h2 : r2 ≤ 11 / 26) :
    2 / 13 ≤ r0 ∧ 2 / 13 ≤ r1 ∧ 2 / 13 ≤ r2 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Pentagon branch dichotomy on the M7 polytope (`POLARS.md` §4):**
Every point `x` in `convexHull ℝ (Set.range vert)` either satisfies
`0 < E x.1 x.2.1 x.2.2 x.2.2` (axis-swap branch) or
`F x.1 x.2.1 x.2.2 < 0` (kept branch, ensuring `foot_F_neg_of_Eq_nonpos`). -/
theorem m7_pentagon_branch_dichotomy {x : P3}
    (hx : x ∈ convexHull ℝ (Set.range vert)) :
    0 < E x.1 x.2.1 x.2.2 x.2.2 ∨ F x.1 x.2.1 x.2.2 < 0 := by
  by_cases hE : 0 < E x.1 x.2.1 x.2.2 x.2.2
  · exact Or.inl hE
  · exact Or.inr (foot_F_neg_of_Eq_nonpos hx (not_lt.mp hE))

/-- **Three strictly positive lift widths on the `S = 1` boundary (`POLARS.md` §6):**
When `S = 1` and `r_i ≤ 11/26`, all three ratios `r_i / (1 - r_i)` lie in
`[2/11, 11/15]`, so every corner has a strictly nontrivial positive fiber. -/
theorem boundary_S1_ratio_bounds {r0 r1 r2 : ℝ}
    (hS : r0 + r1 + r2 = 1)
    (h0 : r0 ≤ 11 / 26) (h1 : r1 ≤ 11 / 26) (h2 : r2 ≤ 11 / 26) :
    0 < r0 ∧ r0 < 1 ∧ 0 < r1 ∧ r1 < 1 ∧ 0 < r2 ∧ r2 < 1 := by
  obtain ⟨g0, g1, g2⟩ := boundary_S1_pos hS h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Nopert7F.M7PolarProof
