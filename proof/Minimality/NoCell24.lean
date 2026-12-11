module

public import Minimality.Type24Z0
public import Minimality.M4Type24
public import Minimality.ResidueRows
public import Minimality.Type24TailCerts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# S369: not `FacetCellF` as explicit inequalities (type 24)

Module header (converted on landing, 12-11).
`V3`: plain triples.  `exists_w`: division-free three-normal lemma.  `nc_X`: one lemma per triangle facet.
Bridge: `S0xFac` -> frame data (`oblX0, oblX2, oblX6`).
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.Frame Minimality.T24.Z0 Minimality.T24.SAT Minimality.T24.M4

namespace Minimality.NoCell24

@[ext] structure V3 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ

namespace V3
def dot (u v : V3) : ℝ := u.c0 * v.c0 + u.c1 * v.c1 + u.c2 * v.c2
def det (u v w : V3) : ℝ :=
  u.c0 * (v.c1 * w.c2 - v.c2 * w.c1) - u.c1 * (v.c0 * w.c2 - v.c2 * w.c0) +
    u.c2 * (v.c0 * w.c1 - v.c1 * w.c0)
def cross (u v : V3) : V3 :=
  ⟨u.c1 * v.c2 - u.c2 * v.c1, u.c2 * v.c0 - u.c0 * v.c2, u.c0 * v.c1 - u.c1 * v.c0⟩
def smul (κ : ℝ) (u : V3) : V3 := ⟨κ * u.c0, κ * u.c1, κ * u.c2⟩
def sub (u v : V3) : V3 := ⟨u.c0 - v.c0, u.c1 - v.c1, u.c2 - v.c2⟩
end V3

theorem det_smul3 (k1 k2 k3 : ℝ) (u v w : V3) :
    V3.det (V3.smul k1 u) (V3.smul k2 v) (V3.smul k3 w) = k1 * k2 * k3 * V3.det u v w := by
  simp only [V3.det, V3.smul]; ring

/-- (1) the generic division-free three-normal lemma, direction `eps * D < 0 -> cell`. -/
theorem exists_w (N n1 n2 n3 : V3) (eps : ℝ) (heps : eps = 1 ∨ eps = -1)
    (h1 : 0 < eps * V3.det N n2 n3) (h2 : 0 < eps * V3.det n1 N n3)
    (h3 : 0 < eps * V3.det n1 n2 N) (hD : eps * V3.det n1 n2 n3 < 0) :
    ∃ w : V3, 0 < V3.dot N w ∧ V3.dot n1 w < 0 ∧ V3.dot n2 w < 0 ∧ V3.dot n3 w < 0 := by
  have hD0 : V3.det n1 n2 n3 ≠ 0 := by
    intro h; rw [h, mul_zero] at hD; exact lt_irrefl _ hD
  let W : V3 := ⟨(V3.cross n2 n3).c0 + (V3.cross n3 n1).c0 + (V3.cross n1 n2).c0,
    (V3.cross n2 n3).c1 + (V3.cross n3 n1).c1 + (V3.cross n1 n2).c1,
    (V3.cross n2 n3).c2 + (V3.cross n3 n1).c2 + (V3.cross n1 n2).c2⟩
  have sm : ∀ (κ : ℝ) (n : V3), V3.dot n (V3.smul κ W) = κ * V3.dot n W := by
    intro κ n; simp only [V3.dot, V3.smul]; ring
  have d1 : V3.dot n1 W = V3.det n1 n2 n3 := by simp only [V3.dot, V3.det, V3.cross, W]; ring
  have d2 : V3.dot n2 W = V3.det n1 n2 n3 := by simp only [V3.dot, V3.det, V3.cross, W]; ring
  have d3 : V3.dot n3 W = V3.det n1 n2 n3 := by simp only [V3.dot, V3.det, V3.cross, W]; ring
  have dN : V3.dot N W = V3.det N n2 n3 + V3.det n1 N n3 + V3.det n1 n2 N := by
    simp only [V3.dot, V3.det, V3.cross, W]; ring
  have k1 : (-1 / V3.det n1 n2 n3) * V3.det n1 n2 n3 = -1 := by field_simp
  refine ⟨V3.smul (-1 / V3.det n1 n2 n3) W, ?_, ?_, ?_, ?_⟩
  · rw [sm, dN]
    rcases heps with rfl | rfl
    · have hneg : V3.det n1 n2 n3 < 0 := by linarith
      have : 0 < V3.det N n2 n3 + V3.det n1 N n3 + V3.det n1 n2 N := by linarith
      have e : -1 / V3.det n1 n2 n3 * (V3.det N n2 n3 + V3.det n1 N n3 + V3.det n1 n2 N) =
        (-(V3.det N n2 n3 + V3.det n1 N n3 + V3.det n1 n2 N)) / V3.det n1 n2 n3 := by ring
      rw [e]; exact div_pos_of_neg_of_neg (by linarith) hneg
    · have hpos : 0 < V3.det n1 n2 n3 := by linarith
      have : V3.det N n2 n3 + V3.det n1 N n3 + V3.det n1 n2 N < 0 := by linarith
      have e : -1 / V3.det n1 n2 n3 * (V3.det N n2 n3 + V3.det n1 N n3 + V3.det n1 n2 N) =
        (-(V3.det N n2 n3 + V3.det n1 N n3 + V3.det n1 n2 N)) / V3.det n1 n2 n3 := by ring
      rw [e]; exact div_pos (by linarith) hpos
  · rw [sm, d1, k1]; norm_num
  · rw [sm, d2, k1]; norm_num
  · rw [sm, d3, k1]; norm_num

/-- converse: `0 <= eps * D` (with the sign conditions) gives no cell. -/
theorem noCell_of_nonneg (N n1 n2 n3 : V3) (eps : ℝ)
    (h1 : 0 < eps * V3.det N n2 n3) (h2 : 0 < eps * V3.det n1 N n3)
    (h3 : 0 < eps * V3.det n1 n2 N) (hD : 0 ≤ eps * V3.det n1 n2 n3) :
    ¬ ∃ w : V3, 0 < V3.dot N w ∧ V3.dot n1 w < 0 ∧ V3.dot n2 w < 0 ∧ V3.dot n3 w < 0 := by
  rintro ⟨w, hN, a1, a2, a3⟩
  have key : V3.det n1 n2 n3 * V3.dot N w = V3.det N n2 n3 * V3.dot n1 w +
      V3.det n1 N n3 * V3.dot n2 w + V3.det n1 n2 N * V3.dot n3 w := by
    simp only [V3.dot, V3.det]; ring
  have p0 := mul_nonneg hD hN.le
  have p1 := mul_neg_of_pos_of_neg h1 a1
  have p2 := mul_neg_of_pos_of_neg h2 a2
  have p3 := mul_neg_of_pos_of_neg h3 a3
  have k2 : eps * V3.det n1 n2 n3 * V3.dot N w = eps * N.det n2 n3 * n1.dot w +
      eps * n1.det N n3 * n2.dot w + eps * n1.det n2 N * n3.dot w := by
    have := congrArg (eps * ·) key
    linarith [this]
  linarith

/-! ### Motzkin / Gordan in `V3` for 4 neighbor normals -/

def InCone3 (N a b c : V3) : Prop :=
  (0 < V3.det a b c ∧ 0 ≤ V3.det N b c ∧ 0 ≤ V3.det a N c ∧ 0 ≤ V3.det a b N) ∨
  (V3.det a b c < 0 ∧ V3.det N b c ≤ 0 ∧ V3.det a N c ≤ 0 ∧ V3.det a b N ≤ 0)

def ZeroInConv4 (n1 n2 n3 n4 : V3) : Prop :=
  (0 ≤ V3.det n2 n3 n4 ∧ 0 ≤ -V3.det n1 n3 n4 ∧ 0 ≤ V3.det n1 n2 n4 ∧ 0 ≤ -V3.det n1 n2 n3) ∨
  (V3.det n2 n3 n4 ≤ 0 ∧ -V3.det n1 n3 n4 ≤ 0 ∧ V3.det n1 n2 n4 ≤ 0 ∧ -V3.det n1 n2 n3 ≤ 0)

def QuadMotzkin (N n1 n2 n3 n4 : V3) : Prop :=
  InCone3 N n2 n3 n4 ∨ InCone3 N n1 n3 n4 ∨ InCone3 N n1 n2 n4 ∨ InCone3 N n1 n2 n3 ∨
    ZeroInConv4 n1 n2 n3 n4

theorem inCone3_smul {k0 k1 k2 k3 : ℝ} (h0 : 0 < k0) (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3)
    {N a b c : V3} (h : InCone3 (V3.smul k0 N) (V3.smul k1 a) (V3.smul k2 b) (V3.smul k3 c)) :
    InCone3 N a b c := by
  have h123 : 0 < k1 * k2 * k3 := mul_pos (mul_pos h1 h2) h3
  have h023 : 0 < k0 * k2 * k3 := mul_pos (mul_pos h0 h2) h3
  have h103 : 0 < k1 * k0 * k3 := mul_pos (mul_pos h1 h0) h3
  have h120 : 0 < k1 * k2 * k0 := mul_pos (mul_pos h1 h2) h0
  rcases h with ⟨hD, hA, hB, hC⟩ | ⟨hD, hA, hB, hC⟩ <;>
    rw [det_smul3] at hD hA hB hC
  · exact Or.inl ⟨(mul_pos_iff_of_pos_left h123).1 hD,
      (mul_nonneg_iff_of_pos_left h023).1 hA,
      (mul_nonneg_iff_of_pos_left h103).1 hB,
      (mul_nonneg_iff_of_pos_left h120).1 hC⟩
  · exact Or.inr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem zeroInConv4_smul {k1 k2 k3 k4 : ℝ} (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3) (h4 : 0 < k4)
    {n1 n2 n3 n4 : V3}
    (h : ZeroInConv4 (V3.smul k1 n1) (V3.smul k2 n2) (V3.smul k3 n3) (V3.smul k4 n4)) :
    ZeroInConv4 n1 n2 n3 n4 := by
  have h234 : 0 < k2 * k3 * k4 := mul_pos (mul_pos h2 h3) h4
  have h134 : 0 < k1 * k3 * k4 := mul_pos (mul_pos h1 h3) h4
  have h124 : 0 < k1 * k2 * k4 := mul_pos (mul_pos h1 h2) h4
  have h123 : 0 < k1 * k2 * k3 := mul_pos (mul_pos h1 h2) h3
  rcases h with ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩ <;>
    rw [det_smul3] at hA hB hC hD
  · refine Or.inl ⟨(mul_nonneg_iff_of_pos_left h234).1 hA, ?_,
      (mul_nonneg_iff_of_pos_left h124).1 hC, ?_⟩
    · rw [← mul_neg] at hB; exact (mul_nonneg_iff_of_pos_left h134).1 hB
    · rw [← mul_neg] at hD; exact (mul_nonneg_iff_of_pos_left h123).1 hD
  · refine Or.inr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem quadMotzkin_smul {k0 k1 k2 k3 k4 : ℝ}
    (h0 : 0 < k0) (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3) (h4 : 0 < k4) {N n1 n2 n3 n4 : V3}
    (h : QuadMotzkin (V3.smul k0 N) (V3.smul k1 n1) (V3.smul k2 n2) (V3.smul k3 n3) (V3.smul k4 n4)) :
    QuadMotzkin N n1 n2 n3 n4 := by
  rcases h with h234 | h134 | h124 | h123 | hz
  · exact Or.inl (inCone3_smul h0 h2 h3 h4 h234)
  · exact Or.inr (Or.inl (inCone3_smul h0 h1 h3 h4 h134))
  · exact Or.inr (Or.inr (Or.inl (inCone3_smul h0 h1 h2 h4 h124)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (inCone3_smul h0 h1 h2 h3 h123))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (zeroInConv4_smul h1 h2 h3 h4 hz))))

lemma inCone3_swap12 {N a b c : V3} (h : InCone3 N a b c) : InCone3 N b a c := by
  have e0 : V3.det b a c = -V3.det a b c := by simp only [V3.det]; ring
  have e1 : V3.det N a c = -V3.det a N c := by simp only [V3.det]; ring
  have e2 : V3.det b N c = -V3.det N b c := by simp only [V3.det]; ring
  have e3 : V3.det b a N = -V3.det a b N := by simp only [V3.det]; ring
  rcases h with ⟨hD, hA, hB, hC⟩ | ⟨hD, hA, hB, hC⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma inCone3_swap23 {N a b c : V3} (h : InCone3 N a b c) : InCone3 N a c b := by
  have e0 : V3.det a c b = -V3.det a b c := by simp only [V3.det]; ring
  have e1 : V3.det N c b = -V3.det N b c := by simp only [V3.det]; ring
  have e2 : V3.det a N b = -V3.det a b N := by simp only [V3.det]; ring
  have e3 : V3.det a c N = -V3.det a N c := by simp only [V3.det]; ring
  rcases h with ⟨hD, hA, hB, hC⟩ | ⟨hD, hA, hB, hC⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma zeroInConv4_swap14 {n1 n2 n3 n4 : V3} (h : ZeroInConv4 n1 n2 n3 n4) :
    ZeroInConv4 n4 n2 n3 n1 := by
  have e1 : V3.det n2 n3 n1 = V3.det n1 n2 n3 := by simp only [V3.det]; ring
  have e2 : -V3.det n4 n3 n1 = V3.det n1 n3 n4 := by simp only [V3.det]; ring
  have e3 : V3.det n4 n2 n1 = -V3.det n1 n2 n4 := by simp only [V3.det]; ring
  have e4 : -V3.det n4 n2 n3 = -V3.det n2 n3 n4 := by simp only [V3.det]; ring
  rcases h with ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma zeroInConv4_swap24 {n1 n2 n3 n4 : V3} (h : ZeroInConv4 n1 n2 n3 n4) :
    ZeroInConv4 n1 n4 n3 n2 := by
  have e1 : V3.det n4 n3 n2 = -V3.det n2 n3 n4 := by simp only [V3.det]; ring
  have e2 : -V3.det n1 n3 n2 = V3.det n1 n2 n3 := by simp only [V3.det]; ring
  have e3 : V3.det n1 n4 n2 = -V3.det n1 n2 n4 := by simp only [V3.det]; ring
  have e4 : -V3.det n1 n4 n3 = V3.det n1 n3 n4 := by simp only [V3.det]; ring
  rcases h with ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma zeroInConv4_swap34 {n1 n2 n3 n4 : V3} (h : ZeroInConv4 n1 n2 n3 n4) :
    ZeroInConv4 n1 n2 n4 n3 := by
  have e1 : V3.det n2 n4 n3 = -V3.det n2 n3 n4 := by simp only [V3.det]; ring
  have e2 : -V3.det n1 n4 n3 = V3.det n1 n3 n4 := by simp only [V3.det]; ring
  have e3 : V3.det n1 n2 n3 = V3.det n1 n2 n3 := rfl
  have e4 : -V3.det n1 n2 n4 = -V3.det n1 n2 n4 := rfl
  rcases h with ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma exists_pos_ray_2 {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : d < 0)
    (had : a * d - c * b < 0) :
    ∃ y1 y2 : ℝ, 0 < y1 ∧ 0 < y2 ∧ 0 < a * y1 + c * y2 ∧ b * y1 + d * y2 < 0 := by
  by_cases hb0 : b = 0
  · refine ⟨(-c + 1) / a, 1, div_pos (by linarith) ha, one_pos, ?_, ?_⟩
    · have : a * ((-c + 1) / a) + c * 1 = 1 := by field_simp; ring
      linarith
    · simp [hb0, hd]
  · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    refine ⟨(-c) * b + a * (-d), 2 * a * b, by nlinarith, by nlinarith, ?_, ?_⟩
    · have : a * ((-c) * b + a * (-d)) + c * (2 * a * b) = a * (-(a * d - c * b)) := by ring
      rw [this]; exact mul_pos ha (neg_pos.mpr had)
    · have : b * ((-c) * b + a * (-d)) + d * (2 * a * b) = b * (a * d - c * b) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg hbp had

lemma exists_pos_ray_3_pad {α1 α2 α3 β1 β2 β3 : ℝ}
    (ha : 0 < α1) (hb : 0 ≤ β1) (hc : α2 ≤ 0) (hd : β2 < 0) (had : α1 * β2 - α2 * β1 < 0) :
    ∃ y1 y2 y3 : ℝ, 0 < y1 ∧ 0 < y2 ∧ 0 < y3 ∧
      0 < α1 * y1 + α2 * y2 + α3 * y3 ∧ β1 * y1 + β2 * y2 + β3 * y3 < 0 := by
  obtain ⟨y1, y2, hy1, hy2, hA, hB⟩ := exists_pos_ray_2 ha hb hc hd had
  let M : ℝ := 2 * (1 + |α3| + |β3|)
  have hM : 0 < M := by positivity
  let y3 : ℝ := min (α1 * y1 + α2 * y2) (-(β1 * y1 + β2 * y2)) / M
  have hy3 : 0 < y3 := div_pos (lt_min hA (neg_pos.mpr hB)) hM
  have hy3M : y3 * M = min (α1 * y1 + α2 * y2) (-(β1 * y1 + β2 * y2)) := by
    dsimp [y3]; field_simp
  have hm1 : y3 * M ≤ α1 * y1 + α2 * y2 := hy3M ▸ min_le_left _ _
  have hm2 : y3 * M ≤ -(β1 * y1 + β2 * y2) := hy3M ▸ min_le_right _ _
  have eA : -|α3| ≤ α3 := neg_abs_le α3
  have eB : β3 ≤ |β3| := le_abs_self β3
  have mA : y3 * (-|α3|) ≤ y3 * α3 := mul_le_mul_of_nonneg_left eA hy3.le
  have mB : y3 * β3 ≤ y3 * |β3| := mul_le_mul_of_nonneg_left eB hy3.le
  refine ⟨y1, y2, y3, hy1, hy2, hy3, ?_, ?_⟩
  · nlinarith [mul_nonneg hy3.le (abs_nonneg β3)]
  · nlinarith [mul_nonneg hy3.le (abs_nonneg α3)]

lemma exists_pos_ray_3_diag {α1 α2 α3 β1 β2 β3 : ℝ} (ha : 0 < α1) (hb : β1 < 0) :
    ∃ y1 y2 y3 : ℝ, 0 < y1 ∧ 0 < y2 ∧ 0 < y3 ∧
      0 < α1 * y1 + α2 * y2 + α3 * y3 ∧ β1 * y1 + β2 * y2 + β3 * y3 < 0 := by
  let M : ℝ := 2 * (1 + |α2| + |α3| + |β2| + |β3|)
  have hM : 0 < M := by positivity
  let ε : ℝ := min α1 (-β1) / M
  have hε : 0 < ε := div_pos (lt_min ha (neg_pos.mpr hb)) hM
  have hεM : ε * M = min α1 (-β1) := by dsimp [ε]; field_simp
  have hm1 : ε * M ≤ α1 := hεM ▸ min_le_left _ _
  have hm2 : ε * M ≤ -β1 := hεM ▸ min_le_right _ _
  have a2 : ε * (-|α2|) ≤ ε * α2 := mul_le_mul_of_nonneg_left (neg_abs_le α2) hε.le
  have a3 : ε * (-|α3|) ≤ ε * α3 := mul_le_mul_of_nonneg_left (neg_abs_le α3) hε.le
  have b2 : ε * β2 ≤ ε * |β2| := mul_le_mul_of_nonneg_left (le_abs_self β2) hε.le
  have b3 : ε * β3 ≤ ε * |β3| := mul_le_mul_of_nonneg_left (le_abs_self β3) hε.le
  refine ⟨1, ε, ε, one_pos, hε, hε, ?_, ?_⟩
  · nlinarith [mul_nonneg hε.le (abs_nonneg β2), mul_nonneg hε.le (abs_nonneg β3)]
  · nlinarith [mul_nonneg hε.le (abs_nonneg α2), mul_nonneg hε.le (abs_nonneg α3)]

lemma exists_pos_ray_3 {α1 α2 α3 β1 β2 β3 : ℝ}
    (hα : 0 < α1 ∨ 0 < α2 ∨ 0 < α3) (hβ : β1 < 0 ∨ β2 < 0 ∨ β3 < 0)
    (h1 : 0 < α1 → ¬ (0 ≤ β1 ∧ 0 ≤ α1 * β2 - α2 * β1 ∧ 0 ≤ α1 * β3 - α3 * β1))
    (h2 : 0 < α2 → ¬ (0 ≤ β2 ∧ 0 ≤ α2 * β1 - α1 * β2 ∧ 0 ≤ α2 * β3 - α3 * β2))
    (h3 : 0 < α3 → ¬ (0 ≤ β3 ∧ 0 ≤ α3 * β1 - α1 * β3 ∧ 0 ≤ α3 * β2 - α2 * β3)) :
    ∃ y1 y2 y3 : ℝ, 0 < y1 ∧ 0 < y2 ∧ 0 < y3 ∧
      0 < α1 * y1 + α2 * y2 + α3 * y3 ∧ β1 * y1 + β2 * y2 + β3 * y3 < 0 := by
  by_cases d1 : 0 < α1 ∧ β1 < 0
  · exact exists_pos_ray_3_diag d1.1 d1.2
  by_cases d2 : 0 < α2 ∧ β2 < 0
  · obtain ⟨y2, y1, y3, hy2, hy1, hy3, hA, hB⟩ :=
      exists_pos_ray_3_diag (α2 := α1) (α3 := α3) (β2 := β1) (β3 := β3) d2.1 d2.2
    exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
  by_cases d3 : 0 < α3 ∧ β3 < 0
  · obtain ⟨y3, y1, y2, hy3, hy1, hy2, hA, hB⟩ := exists_pos_ray_3_diag (α2 := α1) (α3 := α2) (β2 := β1) (β3 := β2) d3.1 d3.2
    exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
  have hb1 : 0 < α1 → 0 ≤ β1 := fun ha => not_lt.1 fun hb => d1 ⟨ha, hb⟩
  have hb2 : 0 < α2 → 0 ≤ β2 := fun ha => not_lt.1 fun hb => d2 ⟨ha, hb⟩
  have hb3 : 0 < α3 → 0 ≤ β3 := fun ha => not_lt.1 fun hb => d3 ⟨ha, hb⟩
  have ha1 : β1 < 0 → α1 ≤ 0 := fun hb => not_lt.1 fun ha => d1 ⟨ha, hb⟩
  have ha2 : β2 < 0 → α2 ≤ 0 := fun hb => not_lt.1 fun ha => d2 ⟨ha, hb⟩
  have ha3 : β3 < 0 → α3 ≤ 0 := fun hb => not_lt.1 fun ha => d3 ⟨ha, hb⟩
  by_cases p1 : 0 < α1 <;> by_cases p2 : 0 < α2 <;> by_cases p3 : 0 < α3
  · rcases hβ with b1 | b2 | b3
    · exact absurd p1 (not_lt.2 (ha1 b1))
    · exact absurd p2 (not_lt.2 (ha2 b2))
    · exact absurd p3 (not_lt.2 (ha3 b3))
  · -- α1 > 0, α2 > 0, α3 ≤ 0 ⇒ β1 ≥ 0, β2 ≥ 0 ⇒ β3 < 0
    have c3 : β3 < 0 := hβ.elim (fun b1 => absurd (hb1 p1) (not_le.2 b1))
      (fun h => h.elim (fun b2 => absurd (hb2 p2) (not_le.2 b2)) id)
    by_cases m12 : 0 ≤ α1 * β2 - α2 * β1
    · have m13 : α1 * β3 - α3 * β1 < 0 := by
        by_contra h
        exact h1 p1 ⟨hb1 p1, m12, not_lt.1 h⟩
      obtain ⟨y1, y3, y2, hy1, hy3, hy2, hA, hB⟩ :=
        exists_pos_ray_3_pad (α3 := α2) (β3 := β2) p1 (hb1 p1) (not_lt.1 p3) c3 m13
      exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
    · have m21 : 0 ≤ α2 * β1 - α1 * β2 := by linarith
      have m23 : α2 * β3 - α3 * β2 < 0 := by
        by_contra h
        exact h2 p2 ⟨hb2 p2, m21, not_lt.1 h⟩
      obtain ⟨y2, y3, y1, hy2, hy3, hy1, hA, hB⟩ :=
        exists_pos_ray_3_pad (α3 := α1) (β3 := β1) p2 (hb2 p2) (not_lt.1 p3) c3 m23
      exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
  · -- α1 > 0, α2 ≤ 0, α3 > 0 ⇒ β2 < 0
    have c2 : β2 < 0 := hβ.elim (fun b1 => absurd (hb1 p1) (not_le.2 b1))
      (fun h => h.elim id (fun b3 => absurd (hb3 p3) (not_le.2 b3)))
    by_cases m13 : 0 ≤ α1 * β3 - α3 * β1
    · have m12 : α1 * β2 - α2 * β1 < 0 := by
        by_contra h
        exact h1 p1 ⟨hb1 p1, not_lt.1 h, m13⟩
      exact exists_pos_ray_3_pad p1 (hb1 p1) (not_lt.1 p2) c2 m12
    · have m31 : 0 ≤ α3 * β1 - α1 * β3 := by linarith
      have m32 : α3 * β2 - α2 * β3 < 0 := by
        by_contra h
        exact h3 p3 ⟨hb3 p3, m31, not_lt.1 h⟩
      obtain ⟨y3, y2, y1, hy3, hy2, hy1, hA, hB⟩ :=
        exists_pos_ray_3_pad (α3 := α1) (β3 := β1) p3 (hb3 p3) (not_lt.1 p2) c2 m32
      exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
  · -- α1 > 0, α2 ≤ 0, α3 ≤ 0
    have neg1 : ¬ (0 ≤ α1 * β2 - α2 * β1 ∧ 0 ≤ α1 * β3 - α3 * β1) :=
      fun ⟨u, v⟩ => h1 p1 ⟨hb1 p1, u, v⟩
    rw [not_and_or] at neg1
    rcases neg1 with m12 | m13
    · have m12' : α1 * β2 - α2 * β1 < 0 := lt_of_not_ge m12
      have c2 : β2 < 0 := by nlinarith [hb1 p1, not_lt.1 p2]
      exact exists_pos_ray_3_pad p1 (hb1 p1) (not_lt.1 p2) c2 m12'
    · have m13' : α1 * β3 - α3 * β1 < 0 := lt_of_not_ge m13
      have c3 : β3 < 0 := by nlinarith [hb1 p1, not_lt.1 p3]
      obtain ⟨y1, y3, y2, hy1, hy3, hy2, hA, hB⟩ :=
        exists_pos_ray_3_pad (α3 := α2) (β3 := β2) p1 (hb1 p1) (not_lt.1 p3) c3 m13'
      exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
  · -- α1 ≤ 0, α2 > 0, α3 > 0 ⇒ β1 < 0
    have c1 : β1 < 0 := hβ.elim id
      (fun h => h.elim (fun b2 => absurd (hb2 p2) (not_le.2 b2)) (fun b3 => absurd (hb3 p3) (not_le.2 b3)))
    by_cases m23 : 0 ≤ α2 * β3 - α3 * β2
    · have m21 : α2 * β1 - α1 * β2 < 0 := by
        by_contra h
        exact h2 p2 ⟨hb2 p2, not_lt.1 h, m23⟩
      obtain ⟨y2, y1, y3, hy2, hy1, hy3, hA, hB⟩ :=
        exists_pos_ray_3_pad (α3 := α3) (β3 := β3) p2 (hb2 p2) (not_lt.1 p1) c1 m21
      exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
    · have m32 : 0 ≤ α3 * β2 - α2 * β3 := by linarith
      have m31 : α3 * β1 - α1 * β3 < 0 := by
        by_contra h
        exact h3 p3 ⟨hb3 p3, not_lt.1 h, m32⟩
      obtain ⟨y3, y1, y2, hy3, hy1, hy2, hA, hB⟩ :=
        exists_pos_ray_3_pad (α3 := α2) (β3 := β2) p3 (hb3 p3) (not_lt.1 p1) c1 m31
      exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
  · -- α1 ≤ 0, α2 > 0, α3 ≤ 0
    have neg2 : ¬ (0 ≤ α2 * β1 - α1 * β2 ∧ 0 ≤ α2 * β3 - α3 * β2) :=
      fun ⟨u, v⟩ => h2 p2 ⟨hb2 p2, u, v⟩
    rw [not_and_or] at neg2
    rcases neg2 with m21 | m23
    · have m21' : α2 * β1 - α1 * β2 < 0 := lt_of_not_ge m21
      have c1 : β1 < 0 := by nlinarith [hb2 p2, not_lt.1 p1]
      obtain ⟨y2, y1, y3, hy2, hy1, hy3, hA, hB⟩ :=
        exists_pos_ray_3_pad (α3 := α3) (β3 := β3) p2 (hb2 p2) (not_lt.1 p1) c1 m21'
      exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
    · have m23' : α2 * β3 - α3 * β2 < 0 := lt_of_not_ge m23
      have c3 : β3 < 0 := by nlinarith [hb2 p2, not_lt.1 p3]
      obtain ⟨y2, y3, y1, hy2, hy3, hy1, hA, hB⟩ :=
        exists_pos_ray_3_pad (α3 := α1) (β3 := β1) p2 (hb2 p2) (not_lt.1 p3) c3 m23'
      exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
  · -- α1 ≤ 0, α2 ≤ 0, α3 > 0
    have neg3 : ¬ (0 ≤ α3 * β1 - α1 * β3 ∧ 0 ≤ α3 * β2 - α2 * β3) :=
      fun ⟨u, v⟩ => h3 p3 ⟨hb3 p3, u, v⟩
    rw [not_and_or] at neg3
    rcases neg3 with m31 | m32
    · have m31' : α3 * β1 - α1 * β3 < 0 := lt_of_not_ge m31
      have c1 : β1 < 0 := by nlinarith [hb3 p3, not_lt.1 p1]
      obtain ⟨y3, y1, y2, hy3, hy1, hy2, hA, hB⟩ :=
        exists_pos_ray_3_pad (α3 := α2) (β3 := β2) p3 (hb3 p3) (not_lt.1 p1) c1 m31'
      exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
    · have m32' : α3 * β2 - α2 * β3 < 0 := lt_of_not_ge m32
      have c2 : β2 < 0 := by nlinarith [hb3 p3, not_lt.1 p2]
      obtain ⟨y3, y2, y1, hy3, hy2, hy1, hA, hB⟩ :=
        exists_pos_ray_3_pad (α3 := α1) (β3 := β1) p3 (hb3 p3) (not_lt.1 p2) c2 m32'
      exact ⟨y1, y2, y3, hy1, hy2, hy3, by linarith, by linarith⟩
  · exact absurd hα (by push Not; exact ⟨not_lt.1 p1, not_lt.1 p2, not_lt.1 p3⟩)

lemma exists_w_of_det_ne_zero (N n1 n2 n3 n4 : V3) (hD : V3.det n1 n2 n3 ≠ 0)
    (h123 : ¬ InCone3 N n1 n2 n3) (h423 : ¬ InCone3 N n4 n2 n3)
    (h143 : ¬ InCone3 N n1 n4 n3) (h124 : ¬ InCone3 N n1 n2 n4)
    (hz : ¬ ZeroInConv4 n1 n2 n3 n4) :
    ∃ w : V3, 0 < V3.dot N w ∧ V3.dot n1 w < 0 ∧ V3.dot n2 w < 0 ∧ V3.dot n3 w < 0 ∧
      V3.dot n4 w < 0 := by
  let D : ℝ := V3.det n1 n2 n3
  let α1 : ℝ := V3.det n2 n3 n4 / D
  let α2 : ℝ := -V3.det n1 n3 n4 / D
  let α3 : ℝ := V3.det n1 n2 n4 / D
  let β1 : ℝ := V3.det N n2 n3 / D
  let β2 : ℝ := V3.det n1 N n3 / D
  let β3 : ℝ := V3.det n1 n2 N / D
  have hα : 0 < α1 ∨ 0 < α2 ∨ 0 < α3 := by
    by_contra h
    push Not at h
    rcases lt_or_gt_of_ne hD with hDn | hDp
    · have e1 : 0 ≤ V3.det n2 n3 n4 := by
        have := mul_nonneg_of_nonpos_of_nonpos h.1 hDn.le
        dsimp [α1] at this; rw [div_mul_cancel₀ _ hD] at this; exact this
      have e2 : 0 ≤ -V3.det n1 n3 n4 := by
        have := mul_nonneg_of_nonpos_of_nonpos h.2.1 hDn.le
        dsimp [α2] at this; rw [div_mul_cancel₀ _ hD] at this; exact this
      have e3 : 0 ≤ V3.det n1 n2 n4 := by
        have := mul_nonneg_of_nonpos_of_nonpos h.2.2 hDn.le
        dsimp [α3] at this; rw [div_mul_cancel₀ _ hD] at this; exact this
      exact hz (Or.inl ⟨e1, e2, e3, by linarith⟩)
    · have e1 : V3.det n2 n3 n4 ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg h.1 hDp.le
        dsimp [α1] at this; rw [div_mul_cancel₀ _ hD] at this; exact this
      have e2 : -V3.det n1 n3 n4 ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg h.2.1 hDp.le
        dsimp [α2] at this; rw [div_mul_cancel₀ _ hD] at this; exact this
      have e3 : V3.det n1 n2 n4 ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg h.2.2 hDp.le
        dsimp [α3] at this; rw [div_mul_cancel₀ _ hD] at this; exact this
      exact hz (Or.inr ⟨e1, e2, e3, by linarith⟩)
  have hβ : β1 < 0 ∨ β2 < 0 ∨ β3 < 0 := by
    by_contra h
    push Not at h
    rcases lt_or_gt_of_ne hD with hDn | hDp
    · refine h123 (Or.inr ⟨hDn, ?_, ?_, ?_⟩)
      · have := mul_nonpos_of_nonneg_of_nonpos h.1 hDn.le
        dsimp [β1] at this; rwa [div_mul_cancel₀ _ hD] at this
      · have := mul_nonpos_of_nonneg_of_nonpos h.2.1 hDn.le
        dsimp [β2] at this; rwa [div_mul_cancel₀ _ hD] at this
      · have := mul_nonpos_of_nonneg_of_nonpos h.2.2 hDn.le
        dsimp [β3] at this; rwa [div_mul_cancel₀ _ hD] at this
    · refine h123 (Or.inl ⟨hDp, ?_, ?_, ?_⟩)
      · have := mul_nonneg h.1 hDp.le
        dsimp [β1] at this; rwa [div_mul_cancel₀ _ hD] at this
      · have := mul_nonneg h.2.1 hDp.le
        dsimp [β2] at this; rwa [div_mul_cancel₀ _ hD] at this
      · have := mul_nonneg h.2.2 hDp.le
        dsimp [β3] at this; rwa [div_mul_cancel₀ _ hD] at this
  have det_id423 : V3.det n4 n2 n3 = D * α1 := by
    dsimp [α1, D]; field_simp; simp only [V3.det]; ring
  have det_id143 : V3.det n1 n4 n3 = D * α2 := by
    dsimp [α2, D]; field_simp; simp only [V3.det]; ring
  have det_id124 : V3.det n1 n2 n4 = D * α3 := by
    dsimp [α3, D]; field_simp
  have det_id4N3 : V3.det n4 N n3 = D * (α1 * β2 - α2 * β1) := by
    dsimp [α1, α2, β1, β2, D]; field_simp; simp only [V3.det]; ring
  have det_id42N : V3.det n4 n2 N = D * (α1 * β3 - α3 * β1) := by
    dsimp [α1, α3, β1, β3, D]; field_simp; simp only [V3.det]; ring
  have det_idN43 : V3.det N n4 n3 = D * (α2 * β1 - α1 * β2) := by
    dsimp [α1, α2, β1, β2, D]; field_simp; simp only [V3.det]; ring
  have det_id14N : V3.det n1 n4 N = D * (α2 * β3 - α3 * β2) := by
    dsimp [α2, α3, β2, β3, D]; field_simp; simp only [V3.det]; ring
  have det_idN24 : V3.det N n2 n4 = D * (α3 * β1 - α1 * β3) := by
    dsimp [α1, α3, β1, β3, D]; field_simp; simp only [V3.det]; ring
  have det_id1N4 : V3.det n1 N n4 = D * (α3 * β2 - α2 * β3) := by
    dsimp [α2, α3, β2, β3, D]; field_simp; simp only [V3.det]; ring
  have h1 : 0 < α1 → ¬ (0 ≤ β1 ∧ 0 ≤ α1 * β2 - α2 * β1 ∧ 0 ≤ α1 * β3 - α3 * β1) := by
    intro ha ⟨hb1, h12, h13⟩
    apply h423
    rcases lt_or_gt_of_ne hD with hDn | hDp
    · refine Or.inr ⟨by rw [det_id423]; exact mul_neg_of_neg_of_pos hDn ha, ?_, ?_, ?_⟩
      · have : V3.det N n2 n3 = D * β1 := by dsimp [β1]; exact (mul_div_cancel₀ _ hD).symm
        rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hDn.le hb1
      · rw [det_id4N3]; exact mul_nonpos_of_nonpos_of_nonneg hDn.le h12
      · rw [det_id42N]; exact mul_nonpos_of_nonpos_of_nonneg hDn.le h13
    · refine Or.inl ⟨by rw [det_id423]; exact mul_pos hDp ha, ?_, ?_, ?_⟩
      · have : V3.det N n2 n3 = D * β1 := by dsimp [β1]; exact (mul_div_cancel₀ _ hD).symm
        rw [this]; exact mul_nonneg hDp.le hb1
      · rw [det_id4N3]; exact mul_nonneg hDp.le h12
      · rw [det_id42N]; exact mul_nonneg hDp.le h13
  have h2 : 0 < α2 → ¬ (0 ≤ β2 ∧ 0 ≤ α2 * β1 - α1 * β2 ∧ 0 ≤ α2 * β3 - α3 * β2) := by
    intro ha ⟨hb2, h21, h23⟩
    apply h143
    rcases lt_or_gt_of_ne hD with hDn | hDp
    · refine Or.inr ⟨by rw [det_id143]; exact mul_neg_of_neg_of_pos hDn ha, ?_, ?_, ?_⟩
      · rw [det_idN43]; exact mul_nonpos_of_nonpos_of_nonneg hDn.le h21
      · have : V3.det n1 N n3 = D * β2 := by dsimp [β2]; exact (mul_div_cancel₀ _ hD).symm
        rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hDn.le hb2
      · rw [det_id14N]; exact mul_nonpos_of_nonpos_of_nonneg hDn.le h23
    · refine Or.inl ⟨by rw [det_id143]; exact mul_pos hDp ha, ?_, ?_, ?_⟩
      · rw [det_idN43]; exact mul_nonneg hDp.le h21
      · have : V3.det n1 N n3 = D * β2 := by dsimp [β2]; exact (mul_div_cancel₀ _ hD).symm
        rw [this]; exact mul_nonneg hDp.le hb2
      · rw [det_id14N]; exact mul_nonneg hDp.le h23
  have h3 : 0 < α3 → ¬ (0 ≤ β3 ∧ 0 ≤ α3 * β1 - α1 * β3 ∧ 0 ≤ α3 * β2 - α2 * β3) := by
    intro ha ⟨hb3, h31, h32⟩
    apply h124
    rcases lt_or_gt_of_ne hD with hDn | hDp
    · refine Or.inr ⟨by rw [det_id124]; exact mul_neg_of_neg_of_pos hDn ha, ?_, ?_, ?_⟩
      · rw [det_idN24]; exact mul_nonpos_of_nonpos_of_nonneg hDn.le h31
      · rw [det_id1N4]; exact mul_nonpos_of_nonpos_of_nonneg hDn.le h32
      · have : V3.det n1 n2 N = D * β3 := by dsimp [β3]; exact (mul_div_cancel₀ _ hD).symm
        rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hDn.le hb3
    · refine Or.inl ⟨by rw [det_id124]; exact mul_pos hDp ha, ?_, ?_, ?_⟩
      · rw [det_idN24]; exact mul_nonneg hDp.le h31
      · rw [det_id1N4]; exact mul_nonneg hDp.le h32
      · have : V3.det n1 n2 N = D * β3 := by dsimp [β3]; exact (mul_div_cancel₀ _ hD).symm
        rw [this]; exact mul_nonneg hDp.le hb3
  obtain ⟨y1, y2, y3, hy1, hy2, hy3, hyA, hyB⟩ := exists_pos_ray_3 hα hβ h1 h2 h3
  let W : V3 :=
    ⟨y1 * (V3.cross n2 n3).c0 + y2 * (V3.cross n3 n1).c0 + y3 * (V3.cross n1 n2).c0,
     y1 * (V3.cross n2 n3).c1 + y2 * (V3.cross n3 n1).c1 + y3 * (V3.cross n1 n2).c1,
     y1 * (V3.cross n2 n3).c2 + y2 * (V3.cross n3 n1).c2 + y3 * (V3.cross n1 n2).c2⟩
  let w : V3 := V3.smul (-1 / D) W
  have sm : ∀ (n : V3), V3.dot n w = (-1 / D) * V3.dot n W := by
    intro n; simp only [w, V3.dot, V3.smul]; ring
  have d1 : V3.dot n1 W = y1 * D := by simp only [V3.dot, V3.cross, V3.det, W, D]; ring
  have d2 : V3.dot n2 W = y2 * D := by simp only [V3.dot, V3.cross, V3.det, W, D]; ring
  have d3 : V3.dot n3 W = y3 * D := by simp only [V3.dot, V3.cross, V3.det, W, D]; ring
  have d4 : V3.dot n4 W = D * (α1 * y1 + α2 * y2 + α3 * y3) := by
    dsimp [α1, α2, α3, D]; field_simp; simp only [V3.dot, V3.cross, V3.det, W]; ring
  have dN : V3.dot N W = D * (β1 * y1 + β2 * y2 + β3 * y3) := by
    dsimp [β1, β2, β3, D]; field_simp; simp only [V3.dot, V3.cross, V3.det, W]; ring
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sm, dN]
    have : (-1 / D) * (D * (β1 * y1 + β2 * y2 + β3 * y3)) = -(β1 * y1 + β2 * y2 + β3 * y3) := by
      have hDD : D / D = 1 := div_self hD
      calc (-1 / D) * (D * (β1 * y1 + β2 * y2 + β3 * y3))
          = -(D / D) * (β1 * y1 + β2 * y2 + β3 * y3) := by ring
        _ = -(β1 * y1 + β2 * y2 + β3 * y3) := by rw [hDD]; ring
    linarith
  · rw [sm, d1]
    have : (-1 / D) * (y1 * D) = -y1 := by
      have hDD : D / D = 1 := div_self hD
      calc (-1 / D) * (y1 * D) = -(D / D) * y1 := by ring
        _ = -y1 := by rw [hDD]; ring
    linarith
  · rw [sm, d2]
    have : (-1 / D) * (y2 * D) = -y2 := by
      have hDD : D / D = 1 := div_self hD
      calc (-1 / D) * (y2 * D) = -(D / D) * y2 := by ring
        _ = -y2 := by rw [hDD]; ring
    linarith
  · rw [sm, d3]
    have : (-1 / D) * (y3 * D) = -y3 := by
      have hDD : D / D = 1 := div_self hD
      calc (-1 / D) * (y3 * D) = -(D / D) * y3 := by ring
        _ = -y3 := by rw [hDD]; ring
    linarith
  · rw [sm, d4]
    have : (-1 / D) * (D * (α1 * y1 + α2 * y2 + α3 * y3)) = -(α1 * y1 + α2 * y2 + α3 * y3) := by
      have hDD : D / D = 1 := div_self hD
      calc (-1 / D) * (D * (α1 * y1 + α2 * y2 + α3 * y3))
          = -(D / D) * (α1 * y1 + α2 * y2 + α3 * y3) := by ring
        _ = -(α1 * y1 + α2 * y2 + α3 * y3) := by rw [hDD]; ring
    linarith

lemma zeroInConv4_swap23 {n1 n2 n3 n4 : V3} (h : ZeroInConv4 n1 n2 n3 n4) :
    ZeroInConv4 n1 n3 n2 n4 := by
  have e1 : V3.det n3 n2 n4 = -V3.det n2 n3 n4 := by simp only [V3.det]; ring
  have e2 : -V3.det n1 n2 n4 = -V3.det n1 n2 n4 := rfl
  have e3 : V3.det n1 n3 n4 = V3.det n1 n3 n4 := rfl
  have e4 : -V3.det n1 n3 n2 = V3.det n1 n2 n3 := by simp only [V3.det]; ring
  rcases h with ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma zeroInConv4_swap12 {n1 n2 n3 n4 : V3} (h : ZeroInConv4 n1 n2 n3 n4) :
    ZeroInConv4 n2 n1 n3 n4 := by
  have e1 : V3.det n1 n3 n4 = V3.det n1 n3 n4 := rfl
  have e2 : -V3.det n2 n3 n4 = -V3.det n2 n3 n4 := rfl
  have e3 : V3.det n2 n1 n4 = -V3.det n1 n2 n4 := by simp only [V3.det]; ring
  have e4 : -V3.det n2 n1 n3 = V3.det n1 n2 n3 := by simp only [V3.det]; ring
  rcases h with ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem quadMotzkin_of_no_w (N n1 n2 n3 n4 : V3)
    (h : ¬ ∃ w : V3, 0 < V3.dot N w ∧ V3.dot n1 w < 0 ∧ V3.dot n2 w < 0 ∧ V3.dot n3 w < 0 ∧
      V3.dot n4 w < 0) :
    QuadMotzkin N n1 n2 n3 n4 := by
  by_contra hc
  simp only [QuadMotzkin, not_or] at hc
  rcases hc with ⟨h234, h134, h124, h123, hz⟩
  by_cases d123 : V3.det n1 n2 n3 ≠ 0
  · exact h (exists_w_of_det_ne_zero N n1 n2 n3 n4 d123 h123
      (fun u => h234 (inCone3_swap23 (inCone3_swap12 u)))
      (fun u => h134 (inCone3_swap23 u))
      h124 hz)
  by_cases d234 : V3.det n2 n3 n4 ≠ 0
  · obtain ⟨w, hN, hn2, hn3, hn4, hn1⟩ := exists_w_of_det_ne_zero N n2 n3 n4 n1 d234 h234
      h134 (fun u => h124 (inCone3_swap12 u)) (fun u => h123 (inCone3_swap12 (inCone3_swap23 u)))
      (fun u => hz (zeroInConv4_swap12 (zeroInConv4_swap23 (zeroInConv4_swap34 u))))
    exact h ⟨w, hN, hn1, hn2, hn3, hn4⟩
  by_cases d134 : V3.det n1 n3 n4 ≠ 0
  · obtain ⟨w, hN, hn1, hn3, hn4, hn2⟩ := exists_w_of_det_ne_zero N n1 n3 n4 n2 d134 h134
      h234 h124 (fun u => h123 (inCone3_swap23 u))
      (fun u => hz (zeroInConv4_swap23 (zeroInConv4_swap34 u)))
    exact h ⟨w, hN, hn1, hn2, hn3, hn4⟩
  by_cases d124 : V3.det n1 n2 n4 ≠ 0
  · obtain ⟨w, hN, hn1, hn2, hn4, hn3⟩ := exists_w_of_det_ne_zero N n1 n2 n4 n3 d124 h124
      (fun u => h234 (inCone3_swap12 u)) h134 h123 (fun u => hz (zeroInConv4_swap34 u))
    exact h ⟨w, hN, hn1, hn2, hn3, hn4⟩
  push Not at d123 d234 d134 d124
  exact hz (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)

/-- generic: `m` perpendicular to `e1, e2`, `N` too, both negative on `v`: `m = kappa N`, `kappa > 0`. -/
theorem normal_of (m N e1 e2 v : V3) (hN1 : V3.dot N e1 = 0) (hN2 : V3.dot N e2 = 0)
    (hm1 : V3.dot m e1 = 0) (hm2 : V3.dot m e2 = 0) (hmv : V3.dot m v < 0) (hNv : V3.dot N v < 0)
    (hdet : V3.det e1 e2 v ≠ 0) : ∃ κ : ℝ, 0 < κ ∧ m = V3.smul κ N := by
  have key : ∀ y : V3, V3.dot m y * V3.dot N v = V3.dot N y * V3.dot m v := by
    intro y
    have hm : V3.det e1 e2 v * V3.dot m y = V3.det y e2 v * V3.dot m e1 + V3.det e1 y v * V3.dot m e2
        + V3.det e1 e2 y * V3.dot m v := by simp only [V3.dot, V3.det]; ring
    have hn : V3.det e1 e2 v * V3.dot N y = V3.det y e2 v * V3.dot N e1 + V3.det e1 y v * V3.dot N e2
        + V3.det e1 e2 y * V3.dot N v := by simp only [V3.dot, V3.det]; ring
    rw [hm1, hm2] at hm; rw [hN1, hN2] at hn
    apply mul_left_cancel₀ hdet
    calc V3.det e1 e2 v * (V3.dot m y * V3.dot N v)
        = (V3.det e1 e2 v * V3.dot m y) * V3.dot N v := by ring
      _ = (V3.det e1 e2 v * V3.dot N y) * V3.dot m v := by rw [hm, hn]; ring
      _ = V3.det e1 e2 v * (V3.dot N y * V3.dot m v) := by ring
  refine ⟨V3.dot m v / V3.dot N v, div_pos_of_neg_of_neg hmv hNv, ?_⟩
  have k0 := key ⟨1, 0, 0⟩
  have k1 := key ⟨0, 1, 0⟩
  have k2 := key ⟨0, 0, 1⟩
  have a0 : ∀ u : V3, V3.dot u ⟨1, 0, 0⟩ = u.c0 := by intro u; simp [V3.dot]
  have a1 : ∀ u : V3, V3.dot u ⟨0, 1, 0⟩ = u.c1 := by intro u; simp [V3.dot]
  have a2 : ∀ u : V3, V3.dot u ⟨0, 0, 1⟩ = u.c2 := by intro u; simp [V3.dot]
  rw [a0, a0] at k0; rw [a1, a1] at k1; rw [a2, a2] at k2
  have hne : V3.dot N v ≠ 0 := hNv.ne
  ext
  · show m.c0 = _ * N.c0
    rw [div_mul_eq_mul_div, eq_div_iff hne]; linarith
  · show m.c1 = _ * N.c1
    rw [div_mul_eq_mul_div, eq_div_iff hne]; linarith
  · show m.c2 = _ * N.c2
    rw [div_mul_eq_mul_div, eq_div_iff hne]; linarith

/-! ### frame polynomials and normals -/

structure Cfg where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  s : ℝ
  t : ℝ

namespace Cfg
def p (C : Cfg) : ℝ := 1 + C.s * (C.a - 1) + C.t * (C.d - 1)
def q (C : Cfg) : ℝ := C.s * C.b + C.t * C.e
def r (C : Cfg) : ℝ := C.s * C.c + C.t * C.f
end Cfg

/-- vertices 0..6 in frame coordinates: `x0 = e0, x1 = 0, x2 = e1, x3 = (p,q,r), x4 = (a,b,c), x5 = (d,e,f),
x6 = e2`. -/
def Pt (C : Cfg) : Fin 7 → V3 :=
  ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨C.p, C.q, C.r⟩, ⟨C.a, C.b, C.c⟩, ⟨C.d, C.e, C.f⟩, ⟨0, 0, 1⟩]

theorem Pt_0 (C : Cfg) : Pt C 0 = ⟨1, 0, 0⟩ := rfl
theorem Pt_1 (C : Cfg) : Pt C 1 = ⟨0, 0, 0⟩ := rfl
theorem Pt_2 (C : Cfg) : Pt C 2 = ⟨0, 1, 0⟩ := rfl
theorem Pt_3 (C : Cfg) : Pt C 3 = ⟨C.p, C.q, C.r⟩ := rfl
theorem Pt_4 (C : Cfg) : Pt C 4 = ⟨C.a, C.b, C.c⟩ := rfl
theorem Pt_5 (C : Cfg) : Pt C 5 = ⟨C.d, C.e, C.f⟩ := rfl
theorem Pt_6 (C : Cfg) : Pt C 6 = ⟨0, 0, 1⟩ := rfl

/-- outward normal (frame coordinates, up to a positive scalar): `sigma * (pj - pi) x (pk - pi)`. -/
def Nf (σ : ℝ) (i j k : Fin 7) (pt : Fin 7 → V3) : V3 :=
  V3.smul σ (V3.cross (V3.sub (pt j) (pt i)) (V3.sub (pt k) (pt i)))

def NfA (C : Cfg) : V3 := Nf 1 0 1 2 (Pt C)
def NfB (C : Cfg) : V3 := Nf (-1) 0 1 6 (Pt C)
def NfF (C : Cfg) : V3 := Nf 1 0 2 5 (Pt C)
def NfG (C : Cfg) : V3 := Nf (-1) 0 4 5 (Pt C)
def NfE (C : Cfg) : V3 := Nf 1 0 4 6 (Pt C)
def NfC (C : Cfg) : V3 := Nf (-1) 1 2 6 (Pt C)
def NfH (C : Cfg) : V3 := Nf 1 2 3 5 (Pt C)
def NfD (C : Cfg) : V3 := Nf (-1) 2 3 6 (Pt C)
def NfI (C : Cfg) : V3 := Nf (-1) 3 4 6 (Pt C)

def gG6 (C : Cfg) : ℝ := C.a * C.e - C.b * C.d - C.b * C.f + C.b + C.c * C.e - C.e
def gF4 (C : Cfg) : ℝ := -C.a * C.f - C.b * C.f + C.c * C.d + C.c * C.e - C.c + C.f
def gH6 (C : Cfg) : ℝ :=
  -C.a * C.e * C.s - C.a * C.f * C.s + C.a * C.s + C.b * C.d * C.s + C.c * C.d * C.s + C.d * C.t - C.d
    + C.e * C.s + C.e * C.t - C.e + C.f * C.s + C.f * C.t - C.f - C.s - C.t + 1
def gD4 (C : Cfg) : ℝ :=
  C.a * C.e * C.t + C.a * C.f * C.t + C.a * C.s - C.a - C.b * C.d * C.t + C.b * C.s + C.b * C.t - C.b
    - C.c * C.d * C.t + C.c * C.s + C.c * C.t - C.c + C.d * C.t - C.s - C.t + 1
def L1 (C : Cfg) : ℝ := C.p * C.f - C.r * (C.d - 1)
def L2 (C : Cfg) : ℝ := (C.q - 1) * (C.d - 1) - C.p * C.e
def L1p (C : Cfg) : ℝ := C.p * C.b - C.q * (C.a - 1)
def L2p (C : Cfg) : ℝ := (C.r - 1) * (C.a - 1) - C.p * C.c

/-- the positivity facts on a type 24 frame shape (all are fields of `Facts`, see the report). -/
structure Pos (C : Cfg) : Prop where
  hs : 0 < C.s
  ht : 0 < C.t
  hf : 0 < C.f
  hb : 0 < C.b
  hp0 : 0 < C.p
  hG6 : 0 < gG6 C
  hF4 : 0 < gF4 C
  hH6 : 0 < gH6 C
  hD4 : 0 < gD4 C

macro "unf" : tactic => `(tactic| simp only [NfA, NfB, NfF, NfG, NfE, NfC, NfH, NfD, NfI, Nf, Pt_0, Pt_1, Pt_2,
  Pt_3, Pt_4, Pt_5, Pt_6, V3.det, V3.dot, V3.cross, V3.sub, V3.smul, gG6, gF4, gH6, gD4, L1, L2, L1p, L2p,
  Cfg.p, Cfg.q, Cfg.r])

variable {C : Cfg}

theorem Nf_dot_e1 (σ : ℝ) (i j k : Fin 7) (pt : Fin 7 → V3) :
    V3.dot (Nf σ i j k pt) (V3.sub (pt j) (pt i)) = 0 := by
  simp only [Nf, V3.dot, V3.cross, V3.sub, V3.smul]; ring
theorem Nf_dot_e2 (σ : ℝ) (i j k : Fin 7) (pt : Fin 7 → V3) :
    V3.dot (Nf σ i j k pt) (V3.sub (pt k) (pt i)) = 0 := by
  simp only [Nf, V3.dot, V3.cross, V3.sub, V3.smul]; ring
theorem Nf_dot (σ : ℝ) (i j k : Fin 7) (pt : Fin 7 → V3) (w : V3) :
    V3.dot (Nf σ i j k pt) w = σ * V3.det (V3.sub (pt j) (pt i)) (V3.sub (pt k) (pt i)) w := by
  simp only [Nf, V3.dot, V3.det, V3.cross, V3.sub, V3.smul]; ring

/-- the 9 gap facts: each normal is negative on a vertex off its facet. -/
theorem gap_A : V3.dot (NfA C) (V3.sub (Pt C 6) (Pt C 0)) < 0 := by
  have e : V3.dot (NfA C) (V3.sub (Pt C 6) (Pt C 0)) = -1 := by unf; ring
  rw [e]; norm_num
theorem gap_B : V3.dot (NfB C) (V3.sub (Pt C 2) (Pt C 0)) < 0 := by
  have e : V3.dot (NfB C) (V3.sub (Pt C 2) (Pt C 0)) = -1 := by unf; ring
  rw [e]; norm_num
theorem gap_F (P : Pos C) : V3.dot (NfF C) (V3.sub (Pt C 1) (Pt C 0)) < 0 := by
  have e : V3.dot (NfF C) (V3.sub (Pt C 1) (Pt C 0)) = -C.f := by unf; ring
  rw [e]; linarith [P.hf]
theorem gap_G (P : Pos C) : V3.dot (NfG C) (V3.sub (Pt C 6) (Pt C 0)) < 0 := by
  have e : V3.dot (NfG C) (V3.sub (Pt C 6) (Pt C 0)) = -gG6 C := by unf; ring
  rw [e]; linarith [P.hG6]
theorem gap_E (P : Pos C) : V3.dot (NfE C) (V3.sub (Pt C 1) (Pt C 0)) < 0 := by
  have e : V3.dot (NfE C) (V3.sub (Pt C 1) (Pt C 0)) = -C.b := by unf; ring
  rw [e]; linarith [P.hb]
theorem gap_C : V3.dot (NfC C) (V3.sub (Pt C 0) (Pt C 1)) < 0 := by
  have e : V3.dot (NfC C) (V3.sub (Pt C 0) (Pt C 1)) = -1 := by unf; ring
  rw [e]; norm_num
theorem gap_H (P : Pos C) : V3.dot (NfH C) (V3.sub (Pt C 6) (Pt C 2)) < 0 := by
  have e : V3.dot (NfH C) (V3.sub (Pt C 6) (Pt C 2)) = -gH6 C := by unf; ring
  rw [e]; linarith [P.hH6]
theorem gap_D (P : Pos C) : V3.dot (NfD C) (V3.sub (Pt C 4) (Pt C 2)) < 0 := by
  have e : V3.dot (NfD C) (V3.sub (Pt C 4) (Pt C 2)) = -gD4 C := by unf; ring
  rw [e]; linarith [P.hD4]
theorem gap_I (P : Pos C) : V3.dot (NfI C) (V3.sub (Pt C 0) (Pt C 3)) < 0 := by
  have e : V3.dot (NfI C) (V3.sub (Pt C 0) (Pt C 3)) = -(C.t * gG6 C) := by unf; ring
  rw [e]; have := mul_pos P.ht P.hG6; linarith

/-! ### the eight triangle facets (abstract) -/

theorem nc_A (P : Pos C) {k0 k1 k2 k3 : ℝ} (h0 : 0 < k0) (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3)
    (h : ¬ ∃ w : V3, 0 < (V3.smul k0 (NfA C)).dot w ∧ (V3.smul k1 (NfB C)).dot w < 0 ∧
      (V3.smul k2 (NfC C)).dot w < 0 ∧ (V3.smul k3 (NfF C)).dot w < 0) : 0 ≤ 1 * (C.d+C.e-1) := by
  have hp0' := P.hp0
  have hs := P.hs; have ht := P.ht; have hf := P.hf; have hb := P.hb; have hp0 := P.hp0
  have hG6 := P.hG6; have hF4 := P.hF4; have hH6 := P.hH6; have hD4 := P.hD4
  by_contra hc
  apply h
  have e1 : (1:ℝ) * V3.det (NfA C) (NfC C) (NfF C) = C.f := by unf; ring
  have e2 : (1:ℝ) * V3.det (NfB C) (NfA C) (NfF C) = C.f := by unf; ring
  have e3 : (1:ℝ) * V3.det (NfB C) (NfC C) (NfA C) = 1 := by unf; ring
  have eD : (1:ℝ) * V3.det (NfB C) (NfC C) (NfF C) = 1 * (C.d+C.e-1) := by unf; ring
  have hc' : 1 * (C.d+C.e-1) < 0 := not_le.1 hc
  refine exists_w _ _ _ _ (1:ℝ) (Or.inl rfl) ?_ ?_ ?_ ?_
  · rw [det_smul3, show (1:ℝ) * (k0 * k2 * k3 * V3.det (NfA C) (NfC C) (NfF C)) =
      k0 * k2 * k3 * ((1:ℝ) * V3.det (NfA C) (NfC C) (NfF C)) by ring, e1]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k0 * k3 * V3.det (NfB C) (NfA C) (NfF C)) =
      k1 * k0 * k3 * ((1:ℝ) * V3.det (NfB C) (NfA C) (NfF C)) by ring, e2]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k2 * k0 * V3.det (NfB C) (NfC C) (NfA C)) =
      k1 * k2 * k0 * ((1:ℝ) * V3.det (NfB C) (NfC C) (NfA C)) by ring, e3]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k2 * k3 * V3.det (NfB C) (NfC C) (NfF C)) =
      k1 * k2 * k3 * ((1:ℝ) * V3.det (NfB C) (NfC C) (NfF C)) by ring, eD]
    exact mul_neg_of_pos_of_neg (by positivity) hc'

theorem nc_B (P : Pos C) {k0 k1 k2 k3 : ℝ} (h0 : 0 < k0) (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3)
    (h : ¬ ∃ w : V3, 0 < (V3.smul k0 (NfB C)).dot w ∧ (V3.smul k1 (NfA C)).dot w < 0 ∧
      (V3.smul k2 (NfC C)).dot w < 0 ∧ (V3.smul k3 (NfE C)).dot w < 0) : 0 ≤ 1 * (C.a+C.c-1) := by
  have hp0' := P.hp0
  have hs := P.hs; have ht := P.ht; have hf := P.hf; have hb := P.hb; have hp0 := P.hp0
  have hG6 := P.hG6; have hF4 := P.hF4; have hH6 := P.hH6; have hD4 := P.hD4
  by_contra hc
  apply h
  have e1 : (-1:ℝ) * V3.det (NfB C) (NfC C) (NfE C) = C.b := by unf; ring
  have e2 : (-1:ℝ) * V3.det (NfA C) (NfB C) (NfE C) = C.b := by unf; ring
  have e3 : (-1:ℝ) * V3.det (NfA C) (NfC C) (NfB C) = 1 := by unf; ring
  have eD : (-1:ℝ) * V3.det (NfA C) (NfC C) (NfE C) = 1 * (C.a+C.c-1) := by unf; ring
  have hc' : 1 * (C.a+C.c-1) < 0 := not_le.1 hc
  refine exists_w _ _ _ _ (-1:ℝ) (Or.inr rfl) ?_ ?_ ?_ ?_
  · rw [det_smul3, show (-1:ℝ) * (k0 * k2 * k3 * V3.det (NfB C) (NfC C) (NfE C)) =
      k0 * k2 * k3 * ((-1:ℝ) * V3.det (NfB C) (NfC C) (NfE C)) by ring, e1]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k0 * k3 * V3.det (NfA C) (NfB C) (NfE C)) =
      k1 * k0 * k3 * ((-1:ℝ) * V3.det (NfA C) (NfB C) (NfE C)) by ring, e2]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k2 * k0 * V3.det (NfA C) (NfC C) (NfB C)) =
      k1 * k2 * k0 * ((-1:ℝ) * V3.det (NfA C) (NfC C) (NfB C)) by ring, e3]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k2 * k3 * V3.det (NfA C) (NfC C) (NfE C)) =
      k1 * k2 * k3 * ((-1:ℝ) * V3.det (NfA C) (NfC C) (NfE C)) by ring, eD]
    exact mul_neg_of_pos_of_neg (by positivity) hc'

theorem nc_F (P : Pos C) {k0 k1 k2 k3 : ℝ} (h0 : 0 < k0) (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3)
    (h : ¬ ∃ w : V3, 0 < (V3.smul k0 (NfF C)).dot w ∧ (V3.smul k1 (NfA C)).dot w < 0 ∧
      (V3.smul k2 (NfH C)).dot w < 0 ∧ (V3.smul k3 (NfG C)).dot w < 0) : 0 ≤ (gF4 C) * (C.r-C.f) := by
  have hp0' := P.hp0
  have hs := P.hs; have ht := P.ht; have hf := P.hf; have hb := P.hb; have hp0 := P.hp0
  have hG6 := P.hG6; have hF4 := P.hF4; have hH6 := P.hH6; have hD4 := P.hD4
  by_contra hc
  apply h
  have e1 : (1:ℝ) * V3.det (NfF C) (NfH C) (NfG C) = C.s*(gF4 C)*(gF4 C) := by unf; ring
  have e2 : (1:ℝ) * V3.det (NfA C) (NfF C) (NfG C) = C.f*(gF4 C) := by unf; ring
  have e3 : (1:ℝ) * V3.det (NfA C) (NfH C) (NfF C) = C.f*(C.s*(gF4 C)) := by unf; ring
  have eD : (1:ℝ) * V3.det (NfA C) (NfH C) (NfG C) = (gF4 C) * (C.r-C.f) := by unf; ring
  have hc' : (gF4 C) * (C.r-C.f) < 0 := not_le.1 hc
  refine exists_w _ _ _ _ (1:ℝ) (Or.inl rfl) ?_ ?_ ?_ ?_
  · rw [det_smul3, show (1:ℝ) * (k0 * k2 * k3 * V3.det (NfF C) (NfH C) (NfG C)) =
      k0 * k2 * k3 * ((1:ℝ) * V3.det (NfF C) (NfH C) (NfG C)) by ring, e1]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k0 * k3 * V3.det (NfA C) (NfF C) (NfG C)) =
      k1 * k0 * k3 * ((1:ℝ) * V3.det (NfA C) (NfF C) (NfG C)) by ring, e2]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k2 * k0 * V3.det (NfA C) (NfH C) (NfF C)) =
      k1 * k2 * k0 * ((1:ℝ) * V3.det (NfA C) (NfH C) (NfF C)) by ring, e3]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k2 * k3 * V3.det (NfA C) (NfH C) (NfG C)) =
      k1 * k2 * k3 * ((1:ℝ) * V3.det (NfA C) (NfH C) (NfG C)) by ring, eD]
    exact mul_neg_of_pos_of_neg (by positivity) hc'

theorem nc_E (P : Pos C) {k0 k1 k2 k3 : ℝ} (h0 : 0 < k0) (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3)
    (h : ¬ ∃ w : V3, 0 < (V3.smul k0 (NfE C)).dot w ∧ (V3.smul k1 (NfG C)).dot w < 0 ∧
      (V3.smul k2 (NfI C)).dot w < 0 ∧ (V3.smul k3 (NfB C)).dot w < 0) : 0 ≤ (gG6 C) * (C.q-C.b) := by
  have hp0' := P.hp0
  have hs := P.hs; have ht := P.ht; have hf := P.hf; have hb := P.hb; have hp0 := P.hp0
  have hG6 := P.hG6; have hF4 := P.hF4; have hH6 := P.hH6; have hD4 := P.hD4
  by_contra hc
  apply h
  have e1 : (1:ℝ) * V3.det (NfE C) (NfI C) (NfB C) = C.b*(gG6 C)*C.t := by unf; ring
  have e2 : (1:ℝ) * V3.det (NfG C) (NfE C) (NfB C) = C.b*(gG6 C) := by unf; ring
  have e3 : (1:ℝ) * V3.det (NfG C) (NfI C) (NfE C) = (gG6 C)*(C.t*(gG6 C)) := by unf; ring
  have eD : (1:ℝ) * V3.det (NfG C) (NfI C) (NfB C) = (gG6 C) * (C.q-C.b) := by unf; ring
  have hc' : (gG6 C) * (C.q-C.b) < 0 := not_le.1 hc
  refine exists_w _ _ _ _ (1:ℝ) (Or.inl rfl) ?_ ?_ ?_ ?_
  · rw [det_smul3, show (1:ℝ) * (k0 * k2 * k3 * V3.det (NfE C) (NfI C) (NfB C)) =
      k0 * k2 * k3 * ((1:ℝ) * V3.det (NfE C) (NfI C) (NfB C)) by ring, e1]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k0 * k3 * V3.det (NfG C) (NfE C) (NfB C)) =
      k1 * k0 * k3 * ((1:ℝ) * V3.det (NfG C) (NfE C) (NfB C)) by ring, e2]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k2 * k0 * V3.det (NfG C) (NfI C) (NfE C)) =
      k1 * k2 * k0 * ((1:ℝ) * V3.det (NfG C) (NfI C) (NfE C)) by ring, e3]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k2 * k3 * V3.det (NfG C) (NfI C) (NfB C)) =
      k1 * k2 * k3 * ((1:ℝ) * V3.det (NfG C) (NfI C) (NfB C)) by ring, eD]
    exact mul_neg_of_pos_of_neg (by positivity) hc'

theorem nc_C (P : Pos C) {k0 k1 k2 k3 : ℝ} (h0 : 0 < k0) (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3)
    (h : ¬ ∃ w : V3, 0 < (V3.smul k0 (NfC C)).dot w ∧ (V3.smul k1 (NfA C)).dot w < 0 ∧
      (V3.smul k2 (NfD C)).dot w < 0 ∧ (V3.smul k3 (NfB C)).dot w < 0) : 0 ≤ 1 * (C.q+C.r-1) := by
  have hp0' := P.hp0
  have hs := P.hs; have ht := P.ht; have hf := P.hf; have hb := P.hb; have hp0 := P.hp0
  have hG6 := P.hG6; have hF4 := P.hF4; have hH6 := P.hH6; have hD4 := P.hD4
  by_contra hc
  apply h
  have e1 : (-1:ℝ) * V3.det (NfC C) (NfD C) (NfB C) = C.p := by unf; ring
  have e2 : (-1:ℝ) * V3.det (NfA C) (NfC C) (NfB C) = 1 := by unf; ring
  have e3 : (-1:ℝ) * V3.det (NfA C) (NfD C) (NfC C) = C.p := by unf; ring
  have eD : (-1:ℝ) * V3.det (NfA C) (NfD C) (NfB C) = 1 * (C.q+C.r-1) := by unf; ring
  have hc' : 1 * (C.q+C.r-1) < 0 := not_le.1 hc
  refine exists_w _ _ _ _ (-1:ℝ) (Or.inr rfl) ?_ ?_ ?_ ?_
  · rw [det_smul3, show (-1:ℝ) * (k0 * k2 * k3 * V3.det (NfC C) (NfD C) (NfB C)) =
      k0 * k2 * k3 * ((-1:ℝ) * V3.det (NfC C) (NfD C) (NfB C)) by ring, e1]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k0 * k3 * V3.det (NfA C) (NfC C) (NfB C)) =
      k1 * k0 * k3 * ((-1:ℝ) * V3.det (NfA C) (NfC C) (NfB C)) by ring, e2]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k2 * k0 * V3.det (NfA C) (NfD C) (NfC C)) =
      k1 * k2 * k0 * ((-1:ℝ) * V3.det (NfA C) (NfD C) (NfC C)) by ring, e3]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k2 * k3 * V3.det (NfA C) (NfD C) (NfB C)) =
      k1 * k2 * k3 * ((-1:ℝ) * V3.det (NfA C) (NfD C) (NfB C)) by ring, eD]
    exact mul_neg_of_pos_of_neg (by positivity) hc'

theorem nc_H (P : Pos C) {k0 k1 k2 k3 : ℝ} (h0 : 0 < k0) (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3)
    (h : ¬ ∃ w : V3, 0 < (V3.smul k0 (NfH C)).dot w ∧ (V3.smul k1 (NfD C)).dot w < 0 ∧
      (V3.smul k2 (NfG C)).dot w < 0 ∧ (V3.smul k3 (NfF C)).dot w < 0) : 0 ≤ (gF4 C) * ((L1 C)-(L2 C)) := by
  have hp0' := P.hp0
  have hs := P.hs; have ht := P.ht; have hf := P.hf; have hb := P.hb; have hp0 := P.hp0
  have hG6 := P.hG6; have hF4 := P.hF4; have hH6 := P.hH6; have hD4 := P.hD4
  by_contra hc
  apply h
  have e1 : (1:ℝ) * V3.det (NfH C) (NfG C) (NfF C) = C.s*(gF4 C)*(gF4 C) := by unf; ring
  have e2 : (1:ℝ) * V3.det (NfD C) (NfH C) (NfF C) = C.s*(gF4 C)*(gH6 C) := by unf; ring
  have e3 : (1:ℝ) * V3.det (NfD C) (NfG C) (NfH C) = (gF4 C)*(gH6 C) := by unf; ring
  have eD : (1:ℝ) * V3.det (NfD C) (NfG C) (NfF C) = (gF4 C) * ((L1 C)-(L2 C)) := by unf; ring
  have hc' : (gF4 C) * ((L1 C)-(L2 C)) < 0 := not_le.1 hc
  refine exists_w _ _ _ _ (1:ℝ) (Or.inl rfl) ?_ ?_ ?_ ?_
  · rw [det_smul3, show (1:ℝ) * (k0 * k2 * k3 * V3.det (NfH C) (NfG C) (NfF C)) =
      k0 * k2 * k3 * ((1:ℝ) * V3.det (NfH C) (NfG C) (NfF C)) by ring, e1]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k0 * k3 * V3.det (NfD C) (NfH C) (NfF C)) =
      k1 * k0 * k3 * ((1:ℝ) * V3.det (NfD C) (NfH C) (NfF C)) by ring, e2]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k2 * k0 * V3.det (NfD C) (NfG C) (NfH C)) =
      k1 * k2 * k0 * ((1:ℝ) * V3.det (NfD C) (NfG C) (NfH C)) by ring, e3]
    positivity
  · rw [det_smul3, show (1:ℝ) * (k1 * k2 * k3 * V3.det (NfD C) (NfG C) (NfF C)) =
      k1 * k2 * k3 * ((1:ℝ) * V3.det (NfD C) (NfG C) (NfF C)) by ring, eD]
    exact mul_neg_of_pos_of_neg (by positivity) hc'

theorem nc_D (P : Pos C) {k0 k1 k2 k3 : ℝ} (h0 : 0 < k0) (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3)
    (h : ¬ ∃ w : V3, 0 < (V3.smul k0 (NfD C)).dot w ∧ (V3.smul k1 (NfH C)).dot w < 0 ∧
      (V3.smul k2 (NfI C)).dot w < 0 ∧ (V3.smul k3 (NfC C)).dot w < 0) : 0 ≤ 1 * (-(V3.det (NfH C) (NfI C) (NfC C))) := by
  have hp0' := P.hp0
  have hs := P.hs; have ht := P.ht; have hf := P.hf; have hb := P.hb; have hp0 := P.hp0
  have hG6 := P.hG6; have hF4 := P.hF4; have hH6 := P.hH6; have hD4 := P.hD4
  by_contra hc
  apply h
  have e1 : (-1:ℝ) * V3.det (NfD C) (NfI C) (NfC C) = C.p*(gD4 C) := by unf; ring
  have e2 : (-1:ℝ) * V3.det (NfH C) (NfD C) (NfC C) = C.p*(gH6 C) := by unf; ring
  have e3 : (-1:ℝ) * V3.det (NfH C) (NfI C) (NfD C) = (gH6 C)*(gD4 C) := by unf; ring
  have eD : (-1:ℝ) * V3.det (NfH C) (NfI C) (NfC C) = 1 * (-(V3.det (NfH C) (NfI C) (NfC C))) := by unf; ring
  have hc' : 1 * (-(V3.det (NfH C) (NfI C) (NfC C))) < 0 := not_le.1 hc
  refine exists_w _ _ _ _ (-1:ℝ) (Or.inr rfl) ?_ ?_ ?_ ?_
  · rw [det_smul3, show (-1:ℝ) * (k0 * k2 * k3 * V3.det (NfD C) (NfI C) (NfC C)) =
      k0 * k2 * k3 * ((-1:ℝ) * V3.det (NfD C) (NfI C) (NfC C)) by ring, e1]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k0 * k3 * V3.det (NfH C) (NfD C) (NfC C)) =
      k1 * k0 * k3 * ((-1:ℝ) * V3.det (NfH C) (NfD C) (NfC C)) by ring, e2]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k2 * k0 * V3.det (NfH C) (NfI C) (NfD C)) =
      k1 * k2 * k0 * ((-1:ℝ) * V3.det (NfH C) (NfI C) (NfD C)) by ring, e3]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k2 * k3 * V3.det (NfH C) (NfI C) (NfC C)) =
      k1 * k2 * k3 * ((-1:ℝ) * V3.det (NfH C) (NfI C) (NfC C)) by ring, eD]
    exact mul_neg_of_pos_of_neg (by positivity) hc'

theorem nc_I (P : Pos C) {k0 k1 k2 k3 : ℝ} (h0 : 0 < k0) (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3)
    (h : ¬ ∃ w : V3, 0 < (V3.smul k0 (NfI C)).dot w ∧ (V3.smul k1 (NfG C)).dot w < 0 ∧
      (V3.smul k2 (NfE C)).dot w < 0 ∧ (V3.smul k3 (NfD C)).dot w < 0) : 0 ≤ (gG6 C) * ((L1p C)-(L2p C)) := by
  have hp0' := P.hp0
  have hs := P.hs; have ht := P.ht; have hf := P.hf; have hb := P.hb; have hp0 := P.hp0
  have hG6 := P.hG6; have hF4 := P.hF4; have hH6 := P.hH6; have hD4 := P.hD4
  by_contra hc
  apply h
  have e1 : (-1:ℝ) * V3.det (NfI C) (NfE C) (NfD C) = (gG6 C)*(gD4 C)*C.t := by unf; ring
  have e2 : (-1:ℝ) * V3.det (NfG C) (NfI C) (NfD C) = (gG6 C)*(gD4 C) := by unf; ring
  have e3 : (-1:ℝ) * V3.det (NfG C) (NfE C) (NfI C) = (gG6 C)*(C.t*(gG6 C)) := by unf; ring
  have eD : (-1:ℝ) * V3.det (NfG C) (NfE C) (NfD C) = (gG6 C) * ((L1p C)-(L2p C)) := by unf; ring
  have hc' : (gG6 C) * ((L1p C)-(L2p C)) < 0 := not_le.1 hc
  refine exists_w _ _ _ _ (-1:ℝ) (Or.inr rfl) ?_ ?_ ?_ ?_
  · rw [det_smul3, show (-1:ℝ) * (k0 * k2 * k3 * V3.det (NfI C) (NfE C) (NfD C)) =
      k0 * k2 * k3 * ((-1:ℝ) * V3.det (NfI C) (NfE C) (NfD C)) by ring, e1]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k0 * k3 * V3.det (NfG C) (NfI C) (NfD C)) =
      k1 * k0 * k3 * ((-1:ℝ) * V3.det (NfG C) (NfI C) (NfD C)) by ring, e2]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k2 * k0 * V3.det (NfG C) (NfE C) (NfI C)) =
      k1 * k2 * k0 * ((-1:ℝ) * V3.det (NfG C) (NfE C) (NfI C)) by ring, e3]
    positivity
  · rw [det_smul3, show (-1:ℝ) * (k1 * k2 * k3 * V3.det (NfG C) (NfE C) (NfD C)) =
      k1 * k2 * k3 * ((-1:ℝ) * V3.det (NfG C) (NfE C) (NfD C)) by ring, eD]
    exact mul_neg_of_pos_of_neg (by positivity) hc'

/-! ### bridge to `S0xFac` -/

variable {x : Fin 7 → ℝ³}

/-- the oblique coordinates at the frame points `0, 1, 2, 6`. -/
structure FrameVals (x : Fin 7 → ℝ³) : Prop where
  o00 : oblX0 x 0 = 1
  o02 : oblX2 x 0 = 0
  o06 : oblX6 x 0 = 0
  o10 : oblX0 x 1 = 0
  o12 : oblX2 x 1 = 0
  o16 : oblX6 x 1 = 0
  o20 : oblX0 x 2 = 0
  o22 : oblX2 x 2 = 1
  o26 : oblX6 x 2 = 0
  o60 : oblX0 x 6 = 0
  o62 : oblX2 x 6 = 0
  o66 : oblX6 x 6 = 1

theorem frameVals_of_fac (F : S0xFac 9 s0x_S24 x) : FrameVals x := by
  have hd : det24 x ≠ 0 := (type24OfFac F).det_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [oblX0]; exact div_self hd
  · simp only [oblX2, vol3]; ring
  · simp only [oblX6, vol3]; ring
  · simp [oblX0, vol3]
  · simp [oblX2, vol3]
  · simp [oblX6, vol3]
  · simp only [oblX0, vol3]; ring
  · simp only [oblX2]; exact div_self hd
  · simp only [oblX6, vol3]; ring
  · simp only [oblX0, vol3]; ring
  · simp only [oblX2, vol3]; ring
  · simp only [oblX6]; exact div_self hd

/-- the frame configuration of the shape `x`, with `x3 = x0 + s (x4 - x0) + t (x5 - x0)`. -/
noncomputable def cfgOf (x : Fin 7 → ℝ³) (s t : ℝ) : Cfg :=
  ⟨oblX0 x 4, oblX2 x 4, oblX6 x 4, oblX0 x 5, oblX2 x 5, oblX6 x 5, s, t⟩

/-- coordinates of `x3` (these follow from `hx3` by `Minimality.T24.TailHinge.frameY_hx3` / `coords3`). -/
structure Rel3 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop where
  r0 : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)
  r1 : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5
  r2 : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5

theorem Pt_eq (hf : FrameVals x) {s t : ℝ} (hr : Rel3 x s t) (v : Fin 7) :
    Pt (cfgOf x s t) v = ⟨oblX0 x v, oblX2 x v, oblX6 x v⟩ := by
  fin_cases v
  · simp [Pt_0, hf.o00, hf.o02, hf.o06]
  · simp [Pt_1, hf.o10, hf.o12, hf.o16]
  · simp [Pt_2, hf.o20, hf.o22, hf.o26]
  · simp only [Fin.isValue, Fin.reduceFinMk, Pt_3, Cfg.p, Cfg.q, Cfg.r, cfgOf, hr.r0, hr.r1, hr.r2]
  · rfl
  · rfl
  · simp [Pt_6, hf.o60, hf.o62, hf.o66]

/-- the normal of facet `k` in frame coordinates: `(f0 - f1, f2 - f1, f6 - f1)`. -/
noncomputable def mvec (F : S0xFac 9 s0x_S24 x) (k : Fin 9) : V3 :=
  ⟨F.f k (x 0) - F.f k (x 1), F.f k (x 2) - F.f k (x 1), F.f k (x 6) - F.f k (x 1)⟩

theorem mvec_dot (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x) {s t : ℝ} (hr : Rel3 x s t) (k : Fin 9)
    (j i : Fin 7) :
    V3.dot (mvec F k) (V3.sub (Pt (cfgOf x s t) j) (Pt (cfgOf x s t) i)) = F.f k (x j) - F.f k (x i) := by
  rw [Pt_eq hf hr, Pt_eq hf hr]
  have h1 := fac_eval F k j
  have h2 := fac_eval F k i
  simp only [mvec, V3.dot, V3.sub]
  linear_combination (-1 : ℝ) * h1 + h2

theorem normal_k (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x) {s t : ℝ} (hr : Rel3 x s t) (σ : ℝ)
    {k : Fin 9} {i j l v : Fin 7} (hi : i ∈ s0x_S24 k) (hj : j ∈ s0x_S24 k) (hl : l ∈ s0x_S24 k)
    (hv : v ∉ s0x_S24 k)
    (hgap : V3.dot (Nf σ i j l (Pt (cfgOf x s t))) (V3.sub (Pt (cfgOf x s t) v) (Pt (cfgOf x s t) i)) < 0) :
    ∃ κ : ℝ, 0 < κ ∧ mvec F k = V3.smul κ (Nf σ i j l (Pt (cfgOf x s t))) := by
  apply normal_of _ _ (V3.sub (Pt (cfgOf x s t) j) (Pt (cfgOf x s t) i))
    (V3.sub (Pt (cfgOf x s t) l) (Pt (cfgOf x s t) i)) (V3.sub (Pt (cfgOf x s t) v) (Pt (cfgOf x s t) i))
    (Nf_dot_e1 σ i j l _) (Nf_dot_e2 σ i j l _)
  · rw [mvec_dot F hf hr, F.zero k j hj, F.zero k i hi, sub_self]
  · rw [mvec_dot F hf hr, F.zero k l hl, F.zero k i hi, sub_self]
  · rw [mvec_dot F hf hr, F.zero k i hi, sub_zero]; exact F.neg k v hv
  · exact hgap
  · intro h0
    rw [Nf_dot, h0] at hgap
    simp at hgap

theorem normals (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x) {s t : ℝ} (hr : Rel3 x s t)
    (P : Pos (cfgOf x s t)) :
    (∃ κ, 0 < κ ∧ mvec F 0 = V3.smul κ (NfA (cfgOf x s t))) ∧
    (∃ κ, 0 < κ ∧ mvec F 1 = V3.smul κ (NfB (cfgOf x s t))) ∧
    (∃ κ, 0 < κ ∧ mvec F 2 = V3.smul κ (NfF (cfgOf x s t))) ∧
    (∃ κ, 0 < κ ∧ mvec F 3 = V3.smul κ (NfG (cfgOf x s t))) ∧
    (∃ κ, 0 < κ ∧ mvec F 4 = V3.smul κ (NfE (cfgOf x s t))) ∧
    (∃ κ, 0 < κ ∧ mvec F 5 = V3.smul κ (NfC (cfgOf x s t))) ∧
    (∃ κ, 0 < κ ∧ mvec F 6 = V3.smul κ (NfH (cfgOf x s t))) ∧
    (∃ κ, 0 < κ ∧ mvec F 7 = V3.smul κ (NfD (cfgOf x s t))) ∧
    (∃ κ, 0 < κ ∧ mvec F 8 = V3.smul κ (NfI (cfgOf x s t))) :=
  ⟨normal_k F hf hr 1 (k := 0) (i := 0) (j := 1) (l := 2) (v := 6) (by decide) (by decide) (by decide)
      (by decide) gap_A,
   normal_k F hf hr (-1) (k := 1) (i := 0) (j := 1) (l := 6) (v := 2) (by decide) (by decide) (by decide)
      (by decide) gap_B,
   normal_k F hf hr 1 (k := 2) (i := 0) (j := 2) (l := 5) (v := 1) (by decide) (by decide) (by decide)
      (by decide) (gap_F P),
   normal_k F hf hr (-1) (k := 3) (i := 0) (j := 4) (l := 5) (v := 6) (by decide) (by decide) (by decide)
      (by decide) (gap_G P),
   normal_k F hf hr 1 (k := 4) (i := 0) (j := 4) (l := 6) (v := 1) (by decide) (by decide) (by decide)
      (by decide) (gap_E P),
   normal_k F hf hr (-1) (k := 5) (i := 1) (j := 2) (l := 6) (v := 0) (by decide) (by decide) (by decide)
      (by decide) gap_C,
   normal_k F hf hr 1 (k := 6) (i := 2) (j := 3) (l := 5) (v := 6) (by decide) (by decide) (by decide)
      (by decide) (gap_H P),
   normal_k F hf hr (-1) (k := 7) (i := 2) (j := 3) (l := 6) (v := 4) (by decide) (by decide) (by decide)
      (by decide) (gap_D P),
   normal_k F hf hr (-1) (k := 8) (i := 3) (j := 4) (l := 6) (v := 0) (by decide) (by decide) (by decide)
      (by decide) (gap_I P)⟩

theorem facetCell_of_w (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (w : V3) (hk : 0 < V3.dot (mvec F k) w)
    (hn : ∀ s ∈ nb k, V3.dot (mvec F s) w < 0) : FacetCellF F := by
  have key : ∀ j, ⟪F.N j, w.c0 • (x 0 - x 1) + w.c1 • (x 2 - x 1) + w.c2 • (x 6 - x 1)⟫ =
      V3.dot (mvec F j) w := by
    intro j
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub, mvec, V3.dot]; ring
  exact ⟨k, w.c0 • (x 0 - x 1) + w.c1 • (x 2 - x 1) + w.c2 • (x 6 - x 1), by rw [key]; exact hk,
    fun s hs => by rw [key]; exact hn s hs⟩

theorem no_w (F : S0xFac 9 s0x_S24 x) {k n1 n2 n3 : Fin 9} (hnb : nb k = {n1, n2, n3})
    (h : ¬ FacetCellF F) :
    ¬ ∃ w : V3, 0 < V3.dot (mvec F k) w ∧ V3.dot (mvec F n1) w < 0 ∧ V3.dot (mvec F n2) w < 0 ∧
      V3.dot (mvec F n3) w < 0 := by
  rintro ⟨w, a0, a1, a2, a3⟩
  apply h
  refine facetCell_of_w F k w a0 ?_
  intro s hs
  rw [hnb] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

/-- (3) the bundle of the eight triangle inequalities, in frame polynomials. -/
def NoCellIneqs (C : Cfg) : Prop :=
  1 ≤ C.d + C.e ∧ 1 ≤ C.a + C.c ∧ 1 ≤ C.q + C.r ∧ C.b ≤ C.q ∧ C.f ≤ C.r ∧ L2 C ≤ L1 C ∧
    L2p C ≤ L1p C ∧ V3.det (NfH C) (NfI C) (NfC C) ≤ 0

theorem noCellIneqs_of_not_facetCell (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x) {s t : ℝ}
    (hr : Rel3 x s t) (P : Pos (cfgOf x s t)) (h : ¬ FacetCellF F) :
    NoCellIneqs (cfgOf x s t) := by
  obtain ⟨⟨kA, hkA, mA⟩, ⟨kB, hkB, mB⟩, ⟨kF, hkF, mF⟩, ⟨kG, hkG, mG⟩, ⟨kE, hkE, mE⟩, ⟨kC, hkC, mC⟩,
    ⟨kH, hkH, mH⟩, ⟨kD, hkD, mD⟩, ⟨kI, hkI, mI⟩⟩ := normals F hf hr P
  have hA := no_w F (k := 0) (n1 := 1) (n2 := 5) (n3 := 2) (by decide) h
  have hB := no_w F (k := 1) (n1 := 0) (n2 := 5) (n3 := 4) (by decide) h
  have hF := no_w F (k := 2) (n1 := 0) (n2 := 6) (n3 := 3) (by decide) h
  have hE := no_w F (k := 4) (n1 := 3) (n2 := 8) (n3 := 1) (by decide) h
  have hC := no_w F (k := 5) (n1 := 0) (n2 := 7) (n3 := 1) (by decide) h
  have hH := no_w F (k := 6) (n1 := 7) (n2 := 3) (n3 := 2) (by decide) h
  have hD := no_w F (k := 7) (n1 := 6) (n2 := 8) (n3 := 5) (by decide) h
  have hI := no_w F (k := 8) (n1 := 3) (n2 := 4) (n3 := 7) (by decide) h
  rw [mA, mB, mC, mF] at hA
  rw [mB, mA, mC, mE] at hB
  rw [mF, mA, mH, mG] at hF
  rw [mE, mG, mI, mB] at hE
  rw [mC, mA, mD, mB] at hC
  rw [mH, mD, mG, mF] at hH
  rw [mD, mH, mI, mC] at hD
  rw [mI, mG, mE, mD] at hI
  have rA := nc_A P hkA hkB hkC hkF hA
  have rB := nc_B P hkB hkA hkC hkE hB
  have rF := nc_F P hkF hkA hkH hkG hF
  have rE := nc_E P hkE hkG hkI hkB hE
  have rC := nc_C P hkC hkA hkD hkB hC
  have rH := nc_H P hkH hkD hkG hkF hH
  have rD := nc_D P hkD hkH hkI hkC hD
  have rI := nc_I P hkI hkG hkE hkD hI
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, by linarith⟩
  · have := (mul_nonneg_iff_of_pos_left P.hG6).1 rE; linarith
  · have := (mul_nonneg_iff_of_pos_left P.hF4).1 rF; linarith
  · have := (mul_nonneg_iff_of_pos_left P.hF4).1 rH; linarith
  · have := (mul_nonneg_iff_of_pos_left P.hG6).1 rI; linarith


/-- Carbon A277 (checked by `ring`): the 94-term `D_D = det[N_H, N_I, N_C]` collapses. -/
theorem detD_eq (C : Cfg) : V3.det (NfH C) (NfI C) (NfC C) =
    -((C.d * C.r - C.p * C.f) * (C.a * C.q - C.b * C.p) -
      (C.d * (C.q - 1) - C.p * (C.e - 1)) * (C.a * (C.r - 1) - C.p * (C.c - 1))) := by
  unf; ring

/-- short form of the last inequality of `NoCellIneqs`. -/
theorem NoCellIneqs.D_short {C : Cfg} (h : NoCellIneqs C) :
    (C.d * (C.q - 1) - C.p * (C.e - 1)) * (C.a * (C.r - 1) - C.p * (C.c - 1)) ≤
      (C.d * C.r - C.p * C.f) * (C.a * C.q - C.b * C.p) := by
  have := h.2.2.2.2.2.2.2
  rw [detD_eq] at this
  linarith

/-! ### adapters to the tree's `Facts` / `frameY` (these need the non-module files) -/

/-- the frame configuration read off `Y = frameY x 1 0 2 6`. -/
def cfgY (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Cfg := ⟨Y 4 0, Y 4 1, Y 4 2, Y 5 0, Y 5 1, Y 5 2, s, t⟩

theorem coords_of_facts {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) ∧ Y 3 1 = s * Y 4 1 + t * Y 5 1 ∧
      Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
  have e0 := congrFun H.hx3 0
  have e1 := congrFun H.hx3 1
  have e2 := congrFun H.hx3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at e0 e1 e2
  simp at e0 e1 e2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem pos_of_facts {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Pos (cfgY Y s t) := by
  have e0 := congrFun H.hx3 0
  have e1 := congrFun H.hx3 1
  have e2 := congrFun H.hx3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at e0 e1 e2
  simp at e0 e1 e2
  have hp : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by linarith
  have hq : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by linarith
  have hr : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by linarith
  have a6 := H.a6
  have c4 := H.c4
  have f6 := H.f6
  have d4 := H.d4
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6] at a6 c4 f6 d4
  simp at a6 c4 f6 d4
  rw [hp, hq, hr] at f6 d4
  refine ⟨H.hs, H.ht, H.p52, H.p41, ?_, ?_, ?_, ?_, ?_⟩
  · have := H.p30; simp only [cfgY, Cfg.p]; linarith
  · simp only [gG6, cfgY]; nlinarith [a6]
  · simp only [gF4, cfgY]; nlinarith [c4]
  · simp only [gH6, cfgY]; nlinarith [f6]
  · simp only [gD4, cfgY]; nlinarith [d4]

/-- **(2)+(3) in `frameY` coordinates**: `Y = frameY x 1 0 2 6`, `p q r = Y 3`, `(a..f) = Y 4, Y 5`. -/
theorem noCellIneqs_frameY {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : ¬ FacetCellF F) :
    NoCellIneqs (cfgY (frameY x 1 0 2 6) s t) := by
  have H := facts_of_fac F hs ht hx3
  have hE := frameE_det_ne_of_fac F
  have hc : cfgOf x s t = cfgY (frameY x 1 0 2 6) s t := by
    simp [cfgOf, cfgY, frameY_eq_obl hE]
  have c := coords_of_facts H
  simp only [frameY_eq_obl hE] at c
  simp at c
  have hr : Rel3 x s t := ⟨c.1, c.2.1, c.2.2⟩
  rw [← hc]
  exact noCellIneqs_of_not_facetCell F (frameVals_of_fac F) hr (by rw [hc]; exact pos_of_facts H) h

/-- satisfiability: a shape with `Pos` (and the inequalities `A..F, H, I`). -/
example : Pos (⟨9/4, 1, 9/4, 7/4, 2, 3/2, 7/4, 3/2⟩ : Cfg) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [gG6, gF4, gH6, gD4, Cfg.p]

/-! ### Quad facet `G = {0,3,4,5}`: Carbon A277 collapses and `QuadCond` -/

/-- Gap of vertex `k` to facet with outward normal `N` anchored at `v` (positive when `k` is strictly on the negative side). -/
def gapV (N : V3) (pt : Fin 7 → V3) (v k : Fin 7) : ℝ :=
  -V3.dot N (V3.sub (pt k) (pt v))

def gF3 (C : Cfg) : ℝ := gapV (NfF C) (Pt C) 0 3
def gH4 (C : Cfg) : ℝ := gapV (NfH C) (Pt C) 2 4
def gF6 (C : Cfg) : ℝ := gapV (NfF C) (Pt C) 0 6
def gE5 (C : Cfg) : ℝ := gapV (NfE C) (Pt C) 0 5
def gE2 (C : Cfg) : ℝ := gapV (NfE C) (Pt C) 0 2
def gI5 (C : Cfg) : ℝ := gapV (NfI C) (Pt C) 3 5
def gI2 (C : Cfg) : ℝ := gapV (NfI C) (Pt C) 3 2

theorem gF3_eq (C : Cfg) : gF3 C = C.s * gF4 C := by
  simp only [gF3, gapV]; unf; ring

/-- Carbon A277 §1.2 (checked by `ring`): `N_E × N_I = -t g_{G,6} (x4 - x6)`. -/
theorem cross_NE_NI (C : Cfg) :
    V3.cross (NfE C) (NfI C) = V3.smul (-(C.t * gG6 C)) (V3.sub (Pt C 4) (Pt C 6)) := by
  ext <;> simp only [V3.cross, V3.smul, V3.sub] <;> unf <;> ring

/-- Carbon A277 §1.2 (checked by `ring`): `D_EIH = g_{G,6} * t * (g_{H,4} - g_{H,6})`. -/
theorem det_EIH_eq (C : Cfg) :
    V3.det (NfE C) (NfI C) (NfH C) = gG6 C * C.t * (gH4 C - gH6 C) := by
  simp only [gH4, gapV]; unf; ring

/-- Carbon A277 §1.2 (checked by `ring`): `D_EIF = g_{G,6} * t * (g_{F,4} - g_{F,6})`. -/
theorem det_EIF_eq (C : Cfg) :
    V3.det (NfE C) (NfI C) (NfF C) = gG6 C * C.t * (gF4 C - gF6 C) := by
  simp only [gF6, gapV]; unf; ring

/-- Carbon A277 §1.2 (checked by `ring`): `D_EHF = g_{F,3} * (g_{E,5} - g_{E,2})`. -/
theorem det_EHF_eq (C : Cfg) :
    V3.det (NfE C) (NfH C) (NfF C) = gF3 C * (gE5 C - gE2 C) := by
  simp only [gF3, gE5, gE2, gapV]; unf; ring

/-- Carbon A277 §1.2 (checked by `ring`): `D_IHF = g_{F,3} * (g_{I,5} - g_{I,2})`. -/
theorem det_IHF_eq (C : Cfg) :
    V3.det (NfI C) (NfH C) (NfF C) = gF3 C * (gI5 C - gI2 C) := by
  simp only [gF3, gI5, gI2, gapV]; unf; ring

theorem no_w4 (F : S0xFac 9 s0x_S24 x) {k n1 n2 n3 n4 : Fin 9} (hnb : nb k = {n1, n2, n3, n4})
    (h : ¬ FacetCellF F) :
    ¬ ∃ w : V3, 0 < V3.dot (mvec F k) w ∧ V3.dot (mvec F n1) w < 0 ∧ V3.dot (mvec F n2) w < 0 ∧
      V3.dot (mvec F n3) w < 0 ∧ V3.dot (mvec F n4) w < 0 := by
  rintro ⟨w, a0, a1, a2, a3, a4⟩
  apply h
  refine facetCell_of_w F k w a0 ?_
  intro s hs
  rw [hnb] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> assumption

/-- Explicit Motzkin disjunction for quad facet `G` with neighbor determinants collapsed via Carbon A277. -/
def QuadCond (C : Cfg) : Prop :=
  QuadMotzkin (NfG C) (NfE C) (NfI C) (NfH C) (NfF C)

/-- Collapsed form of `ZeroInConv4 (NfE C) (NfI C) (NfH C) (NfF C)` using Carbon A277. -/
theorem zeroInConv4_G_iff (P : Pos C) :
    ZeroInConv4 (NfE C) (NfI C) (NfH C) (NfF C) ↔
      ((0 ≤ gI5 C - gI2 C ∧ 0 ≤ -(gE5 C - gE2 C) ∧ 0 ≤ gF4 C - gF6 C ∧ 0 ≤ -(gH4 C - gH6 C)) ∨
       (gI5 C - gI2 C ≤ 0 ∧ -(gE5 C - gE2 C) ≤ 0 ∧ gF4 C - gF6 C ≤ 0 ∧ -(gH4 C - gH6 C) ≤ 0)) := by
  have hGt : 0 < gG6 C * C.t := mul_pos P.hG6 P.ht
  have hF3 : 0 < gF3 C := by rw [gF3_eq]; exact mul_pos P.hs P.hF4
  rw [ZeroInConv4, det_IHF_eq, det_EHF_eq, det_EIF_eq, det_EIH_eq]
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · refine Or.inl ⟨(mul_nonneg_iff_of_pos_left hF3).1 h1, ?_,
        (mul_nonneg_iff_of_pos_left hGt).1 h3, ?_⟩
      · rw [← mul_neg] at h2; exact (mul_nonneg_iff_of_pos_left hF3).1 h2
      · rw [← mul_neg] at h4; exact (mul_nonneg_iff_of_pos_left hGt).1 h4
    · refine Or.inr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · refine Or.inl ⟨mul_nonneg hF3.le h1, ?_, mul_nonneg hGt.le h3, ?_⟩
      · rw [← mul_neg]; exact mul_nonneg hF3.le h2
      · rw [← mul_neg]; exact mul_nonneg hGt.le h4
    · refine Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hF3.le h1, ?_,
        mul_nonpos_of_nonneg_of_nonpos hGt.le h3, ?_⟩
      · rw [← mul_neg]; exact mul_nonpos_of_nonneg_of_nonpos hF3.le h2
      · rw [← mul_neg]; exact mul_nonpos_of_nonneg_of_nonpos hGt.le h4

theorem nc_G {kG kE kI kH kF : ℝ}
    (hG : 0 < kG) (hE : 0 < kE) (hI : 0 < kI) (hH : 0 < kH) (hF : 0 < kF)
    (h : ¬ ∃ w : V3, 0 < (V3.smul kG (NfG C)).dot w ∧ (V3.smul kE (NfE C)).dot w < 0 ∧
      (V3.smul kI (NfI C)).dot w < 0 ∧ (V3.smul kH (NfH C)).dot w < 0 ∧
      (V3.smul kF (NfF C)).dot w < 0) :
    QuadCond C :=
  quadMotzkin_smul hG hE hI hH hF (quadMotzkin_of_no_w _ _ _ _ _ h)

/-- Full 9-facet no-cell bundle: the 8 triangle inequalities plus `QuadCond`. -/
def NoCellIneqs9 (C : Cfg) : Prop :=
  NoCellIneqs C ∧ QuadCond C

theorem noCellIneqs9_of_not_facetCell (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x) {s t : ℝ}
    (hr : Rel3 x s t) (P : Pos (cfgOf x s t)) (h : ¬ FacetCellF F) :
    NoCellIneqs9 (cfgOf x s t) := by
  refine ⟨noCellIneqs_of_not_facetCell F hf hr P h, ?_⟩
  obtain ⟨_, _, ⟨kF, hkF, mF⟩, ⟨kG, hkG, mG⟩, ⟨kE, hkE, mE⟩, _, ⟨kH, hkH, mH⟩, _,
    ⟨kI, hkI, mI⟩⟩ := normals F hf hr P
  have hG := no_w4 F (k := 3) (n1 := 4) (n2 := 8) (n3 := 6) (n4 := 2) (by decide) h
  rw [mG, mE, mI, mH, mF] at hG
  exact nc_G hkG hkE hkI hkH hkF hG

/-- Satisfiability: exact point where `Pos` and all 9 conditions of `NoCellIneqs9` hold. -/
example : Pos (⟨9/4, 1, 9/4, 7/4, 2, 3/2, 7/4, 3/2⟩ : Cfg) ∧
    NoCellIneqs9 (⟨9/4, 1, 9/4, 7/4, 2, 3/2, 7/4, 3/2⟩ : Cfg) := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [gG6, gF4, gH6, gD4, Cfg.p]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [NfH, NfI, NfC, Nf, Pt_0, Pt_1, Pt_2, Pt_3, Pt_4, Pt_5, Pt_6,
        V3.det, V3.cross, V3.sub, V3.smul, L1, L2, L1p, L2p, Cfg.p, Cfg.q, Cfg.r]
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨by unf; norm_num, by unf; norm_num,
      by unf; norm_num, by unf; norm_num⟩))))

theorem noCellIneqs9_frameY {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : ¬ FacetCellF F) :
    NoCellIneqs9 (cfgY (frameY x 1 0 2 6) s t) := by
  have H := facts_of_fac F hs ht hx3
  have hE := frameE_det_ne_of_fac F
  have hc : cfgOf x s t = cfgY (frameY x 1 0 2 6) s t := by
    simp [cfgOf, cfgY, frameY_eq_obl hE]
  have c := coords_of_facts H
  simp only [frameY_eq_obl hE] at c
  simp at c
  have hr : Rel3 x s t := ⟨c.1, c.2.1, c.2.2⟩
  rw [← hc]
  exact noCellIneqs9_of_not_facetCell F (frameVals_of_fac F) hr (by rw [hc]; exact pos_of_facts H) h

end Minimality.NoCell24
