module

public import Minimality.TurnCone
public import Minimality.Type29StageGCells

@[expose] public section

/-!
# t29W2: DiagElim, the H29GenResid -> TurnCone bridge, and lemma L1

1. `diagElim`: positive combination of Gram rows with zero diagonal and positive off-diagonal sums, plus
   OB-signs, forces the three off-diagonal Gram entries to vanish (t29S1 sec. 3).
2. `turnCone_row` (signed TurnCone in `ℝ³`, any orientation `σ`), base-view helpers `convR3_of_edge`,
   `convR3_four`, `weak_of_conv`; bridges `h29g_seg_row` / `h29g_lin_row`: under `H29GenResid`, an enabled
   mask (Good + facings) at a leaf view gives `0 ≤ ⟪w, view⟫` for every `w` weakly in the rim's turn cone.
3. `l1_cell`: on `CellL1` (S > 0, s < 1, t < 1, b0 > 0 + the seg15 mask and the two WeakTurn conditions of
   the ray `x6 - x4`), `H29GenResid` and `OB6` force `Z29`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.RimCell Minimality.TurnCone

namespace Minimality.H29.W2

/-! ## 1. DiagElim -/

theorem three_zero {O1 O2 O3 g1 g2 g3 : ℝ} (h1 : 0 < O1) (h2 : 0 < O2) (h3 : 0 < O3)
    (k1 : g1 ≤ 0) (k2 : g2 ≤ 0) (k3 : g3 ≤ 0) (h : 0 ≤ O1 * g1 + O2 * g2 + O3 * g3) :
    g1 = 0 ∧ g2 = 0 ∧ g3 = 0 := by
  have p1 := mul_nonpos_of_nonneg_of_nonpos h1.le k1
  have p2 := mul_nonpos_of_nonneg_of_nonpos h2.le k2
  have p3 := mul_nonpos_of_nonneg_of_nonpos h3.le k3
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne; have := mul_neg_of_pos_of_neg h1 (lt_of_le_of_ne k1 hne); linarith
  · by_contra hne; have := mul_neg_of_pos_of_neg h2 (lt_of_le_of_ne k2 hne); linarith
  · by_contra hne; have := mul_neg_of_pos_of_neg h3 (lt_of_le_of_ne k3 hne); linarith

/-- **DiagElim** (generic, any real inner product space).  Rows `⟪w_j, v_j⟫ ≥ 0` in a frame `e`,
weights `c_j ≥ 0`, the weighted Hadamard diagonal vanishes, the weighted symmetrized off-diagonal
entries are positive, and the frame is pairwise non-acute: then the frame is orthogonal. -/
theorem diagElim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (w v : ι → Fin 3 → ℝ) (e : Fin 3 → E)
    (hc : ∀ j ∈ s, 0 ≤ c j)
    (hrow : ∀ j ∈ s, 0 ≤ ⟪∑ a, w j a • e a, ∑ b, v j b • e b⟫)
    (hdiag : ∀ a, ∑ j ∈ s, c j * (w j a * v j a) = 0)
    (h01 : 0 < ∑ j ∈ s, c j * (w j 0 * v j 1 + w j 1 * v j 0))
    (h02 : 0 < ∑ j ∈ s, c j * (w j 0 * v j 2 + w j 2 * v j 0))
    (h12 : 0 < ∑ j ∈ s, c j * (w j 1 * v j 2 + w j 2 * v j 1))
    (hOB : ⟪e 0, e 1⟫ ≤ 0 ∧ ⟪e 0, e 2⟫ ≤ 0 ∧ ⟪e 1, e 2⟫ ≤ 0) :
    ⟪e 0, e 1⟫ = 0 ∧ ⟪e 0, e 2⟫ = 0 ∧ ⟪e 1, e 2⟫ = 0 := by
  have key1 : ∀ j, c j * ⟪∑ a, w j a • e a, ∑ b, v j b • e b⟫ =
      ∑ a, ∑ b, c j * (w j a * v j b) * ⟪e a, e b⟫ := by
    intro j
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have key : ∑ j ∈ s, c j * ⟪∑ a, w j a • e a, ∑ b, v j b • e b⟫ =
      ∑ a, ∑ b, (∑ j ∈ s, c j * (w j a * v j b)) * ⟪e a, e b⟫ := by
    rw [Finset.sum_congr rfl (fun j _ => key1 j), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  have hnn : 0 ≤ ∑ j ∈ s, c j * ⟪∑ a, w j a • e a, ∑ b, v j b • e b⟫ :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hc j hj) (hrow j hj)
  rw [key] at hnn
  simp only [Fin.sum_univ_three] at hnn
  rw [hdiag 0, hdiag 1, hdiag 2, real_inner_comm (e 0) (e 1), real_inner_comm (e 0) (e 2),
    real_inner_comm (e 1) (e 2)] at hnn
  simp only [mul_add, Finset.sum_add_distrib] at h01 h02 h12
  refine three_zero h01 h02 h12 hOB.1 hOB.2.1 hOB.2.2 ?_
  linarith

/-! ## 2. Signed turn cone in `ℝ³` -/

theorem det3_smul_rightW2 (a b p : ℝ³) (σ : ℝ) : det3 a b (σ • p) = σ * det3 a b p := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

/-- `RobUni` is invariant under negating the depths (copy of `H20S.robUni_neg`, `Type20Leaf`, not imported
here). -/
theorem robUni_neg' {k : ℕ} {z : ZMod k → ℝ} (h : RobUni z) : RobUni (fun i => - z i) := by
  intro B b c d hb hbc hcd hd hh
  apply h (B + b) (c - b) (d - b) (k - b) (by omega) (by omega) (by omega) (by omega)
  have e1 : (B + (b : ZMod k)) + ((c - b : ℕ) : ZMod k) = B + c := by
    rw [Nat.cast_sub hbc.le]; ring
  have e2 : (B + (b : ZMod k)) + ((d - b : ℕ) : ZMod k) = B + d := by
    rw [Nat.cast_sub (by omega : b ≤ d)]; ring
  have e3 : (B + (b : ZMod k)) + ((k - b : ℕ) : ZMod k) = B := by
    rw [Nat.cast_sub (by omega : b ≤ k), ZMod.natCast_self]; ring
  rw [e1, e2, e3]
  simp only at hh
  obtain ⟨h1, h2, h3, h4⟩ := hh
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem robUni_of_smul {k : ℕ} {z : ZMod k → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (h : RobUni (fun i => σ * z i)) : RobUni z := by
  rcases lt_or_gt_of_ne hσ with hn | hp
  · have h1 := robUni_neg' h
    have h2 := robUni_smul29 h1 (κ := -σ⁻¹) (neg_pos.2 (inv_lt_zero.2 hn))
    have e : (fun i => -σ⁻¹ * -(σ * z i)) = z := by funext i; field_simp
    rwa [e] at h2
  · have h2 := robUni_smul29 h (κ := σ⁻¹) (inv_pos.2 hp)
    have e : (fun i => σ⁻¹ * (σ * z i)) = z := by funext i; field_simp
    rwa [e] at h2

/-- **Signed Lemma C.**  Rim `P`, orientation `σ` (either sign), base view `p` (every cyclic triple turns
strictly with sign `σ`), the view `v ≠ 0` and `w` weakly in the turn cone, `RobUni` failing on the depths
`⟪P i, v⟫`: then `0 ≤ ⟪w, v⟫`. -/
theorem turnCone_row {k : ℕ} [NeZero k] (hk : 3 ≤ k) (P : ZMod k → ℝ³) (σ : ℝ) {p v w : ℝ³}
    (hp : ∀ i j l : ZMod k, CycBetween i j l → 0 < σ * det3 (P j - P i) (P l - P i) p)
    (hv : ∀ i, 0 ≤ σ * det3 (P (i + 1) - P i) (P (i + 2) - P i) v) (hv0 : v ≠ 0)
    (hfail : ¬ RobUni (fun i => ⟪P i, v⟫))
    (hw : ∀ i, 0 ≤ σ * det3 (P (i + 1) - P i) (P (i + 2) - P i) w) : 0 ≤ ⟪w, v⟫ := by
  have hσ : σ ≠ 0 := by
    rintro rfl
    have hc := cycBetween_of_lt (0 : ZMod k) (show 0 < 1 by norm_num) (show 1 < 2 by norm_num)
      (show 2 < k by omega)
    have := hp _ _ _ hc
    rw [zero_mul] at this
    exact lt_irrefl 0 this
  have hσσ := mul_self_pos.2 hσ
  have hvv : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv0
  have key := turnCone_nonneg_R3 hk P (p := σ • p) (v := σ • v) (w := σ • w) (η := σ • v)
    (fun i j l h => by rw [det3_smul_rightW2]; exact hp i j l h)
    (fun i => by rw [det3_smul_rightW2]; exact hv i)
    (by rw [real_inner_smul_left, real_inner_smul_right]; nlinarith)
    (fun h => hfail (robUni_of_smul hσ (by
      have e : (fun i => ⟪σ • v, P i⟫) = fun i => σ * ⟪P i, v⟫ := by
        funext i; rw [real_inner_smul_left, real_inner_comm (P i) v]
      rwa [e] at h)))
    (fun i => by rw [det3_smul_rightW2]; exact hw i)
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm w v] at key
  by_contra hneg
  push Not at hneg
  nlinarith

/-- A base view is weakly in the turn cone. -/
theorem weak_of_conv {k : ℕ} [NeZero k] (hk : 3 ≤ k) (P : ZMod k → ℝ³) (σ : ℝ) {p : ℝ³}
    (hp : ∀ i j l : ZMod k, CycBetween i j l → 0 < σ * det3 (P j - P i) (P l - P i) p) :
    ∀ i, 0 ≤ σ * det3 (P (i + 1) - P i) (P (i + 2) - P i) p := by
  intro i
  have hc := cycBetween_of_lt i (show 0 < 1 by norm_num) (show 1 < 2 by norm_num)
    (show 2 < k by omega)
  have := hp _ _ _ hc
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at this
  exact this.le

/-- Base view from the edge form (every other rim vertex strictly on one side of each rim edge). -/
theorem convR3_of_edge {k : ℕ} [NeZero k] (hk : 3 ≤ k) (P : ZMod k → ℝ³) (σ : ℝ) (p : ℝ³)
    (hedge : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 → 0 < σ * det3 (P (i + 1) - P i) (P j - P i) p) :
    ∀ i j l : ZMod k, CycBetween i j l → 0 < σ * det3 (P j - P i) (P l - P i) p := by
  intro i j l h
  have := triples_of_edge hk (fun i => WithLp.ofLp (P i)) (WithLp.ofLp (σ • p))
    (fun i j h1 h2 => by
      have := hedge i j h1 h2
      rw [← det3_smul_rightW2, det3_eq_omega] at this
      simpa only [WithLp.ofLp_sub] using this) i j l h
  rw [← det3_smul_rightW2, det3_eq_omega]
  simpa only [WithLp.ofLp_sub] using this

/-- Base view of a quadrilateral: the four consecutive turns. -/
theorem convR3_four (P : ZMod 4 → ℝ³) (σ : ℝ) (p : ℝ³)
    (h : ∀ i, 0 < σ * det3 (P (i + 1) - P i) (P (i + 2) - P i) p) :
    ∀ i j l : ZMod 4, CycBetween i j l → 0 < σ * det3 (P j - P i) (P l - P i) p := by
  intro i j l hc
  have hm : WithLp.ofLp (σ • p) ∈ convSet (fun i => WithLp.ofLp (P i)) := by
    intro i
    have := h i
    rw [← det3_smul_rightW2, det3_eq_omega] at this
    simpa only [WithLp.ofLp_sub] using this
  have := convAlong_four _ hm i j l hc
  rw [← det3_smul_rightW2, det3_eq_omega]
  simpa only [WithLp.ofLp_sub] using this

/-! ## 3. Bridge: `H29GenResid` -> turn-cone rows -/

variable {x : Fin 7 → ℝ³}

/-- The facing part of `Cond` for a segment leaf. -/
def SegFac (T : Facets29 x) (i j : Fin 7) (pat : Fin 9 → Bool) : Prop :=
  ∀ t, i ∉ s0x_S29 t → j ∉ s0x_S29 t →
    (pat t = true → 0 < (s0x_fac29 T).f t (x j) - (s0x_fac29 T).f t (x i)) ∧
    (pat t = false → (s0x_fac29 T).f t (x j) - (s0x_fac29 T).f t (x i) < 0)

/-- The facing part of `Cond` for a line leaf. -/
def LinFac (T : Facets29 x) (X Y : Fin 9) (pat : Fin 9 → Bool) : Prop :=
  ∀ t, t ≠ X → t ≠ Y →
    (pat t = true → 0 < ⟪(s0x_fac29 T).N t, cross ((s0x_fac29 T).N X) ((s0x_fac29 T).N Y)⟫) ∧
    (pat t = false → ⟪(s0x_fac29 T).N t, cross ((s0x_fac29 T).N X) ((s0x_fac29 T).N Y)⟫ < 0)

theorem notRob_tr (pat : Fin 9 → Bool) {k : ℕ} (hk : h29g_k pat = k) (c : ZMod k → Fin 7)
    (hc : ∀ a : ZMod k, c a = (h29g_cyc pat).getD a.val 0) (u : ℝ³)
    (h : ¬ RobUni (fun a : ZMod (h29g_k pat) => ⟪x (h29g_c pat a), u⟫)) :
    ¬ RobUni (fun a : ZMod k => ⟪x (c a), u⟫) :=
  fun h' => h (h29g_robUni_tr pat hk c hc u h')

theorem seg_notRob (T : Facets29 x) (hres : H29GenResid T) {i j : Fin 7} {pat : Fin 9 → Bool}
    (hg : (h29g_seg i j pat).Good s0x_S29) (hfac : SegFac T i j pat) :
    ¬ RobUni (fun a : ZMod (h29g_k pat) => ⟪x (h29g_c pat a), x j - x i⟫) :=
  fun h => hres.1 i j pat ⟨hg, hfac, h⟩

theorem lin_notRob (T : Facets29 x) (hres : H29GenResid T) {X Y : Fin 9} {pat : Fin 9 → Bool}
    (hg : (h29g_lin X Y pat).Good s0x_S29) (hfac : LinFac T X Y pat) :
    ¬ RobUni (fun a : ZMod (h29g_k pat) =>
      ⟪x (h29g_c pat a), cross ((s0x_fac29 T).N X) ((s0x_fac29 T).N Y)⟫) :=
  fun h => hres.2 X Y pat ⟨hg, hfac, h⟩

/-- **Segment bridge.**  Under `H29GenResid`, a segment leaf `i j pat` with Good + facings, its cycle `c`
(length `k`), an orientation `σ`, a base view `p` and the view `x j - x i` weakly in the turn cone: every
`w` weakly in the turn cone has `0 ≤ ⟪w, x j - x i⟫`. -/
theorem h29g_seg_row (T : Facets29 x) (hres : H29GenResid T) {i j : Fin 7} {pat : Fin 9 → Bool}
    (hg : (h29g_seg i j pat).Good s0x_S29) (hfac : SegFac T i j pat)
    {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (hk : h29g_k pat = k) (c : ZMod k → Fin 7)
    (hc : ∀ a : ZMod k, c a = (h29g_cyc pat).getD a.val 0) (σ : ℝ) {p w : ℝ³}
    (hp : ∀ a b d : ZMod k, CycBetween a b d →
      0 < σ * det3 (x (c b) - x (c a)) (x (c d) - x (c a)) p)
    (hv : ∀ a : ZMod k, 0 ≤ σ * det3 (x (c (a + 1)) - x (c a)) (x (c (a + 2)) - x (c a)) (x j - x i))
    (hw : ∀ a : ZMod k, 0 ≤ σ * det3 (x (c (a + 1)) - x (c a)) (x (c (a + 2)) - x (c a)) w) :
    0 ≤ ⟪w, x j - x i⟫ :=
  turnCone_row hk3 (fun a => x (c a)) σ hp hv
    (fun h => hg.1 (T.inj (sub_eq_zero.1 h)).symm)
    (notRob_tr pat hk c hc _ (seg_notRob T hres hg hfac)) hw

/-- Segment bridge with the view itself as base view. -/
theorem h29g_seg_row_self (T : Facets29 x) (hres : H29GenResid T) {i j : Fin 7}
    {pat : Fin 9 → Bool} (hg : (h29g_seg i j pat).Good s0x_S29) (hfac : SegFac T i j pat)
    {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (hk : h29g_k pat = k) (c : ZMod k → Fin 7)
    (hc : ∀ a : ZMod k, c a = (h29g_cyc pat).getD a.val 0) (σ : ℝ) {w : ℝ³}
    (hp : ∀ a b d : ZMod k, CycBetween a b d →
      0 < σ * det3 (x (c b) - x (c a)) (x (c d) - x (c a)) (x j - x i))
    (hw : ∀ a : ZMod k, 0 ≤ σ * det3 (x (c (a + 1)) - x (c a)) (x (c (a + 2)) - x (c a)) w) :
    0 ≤ ⟪w, x j - x i⟫ :=
  h29g_seg_row T hres hg hfac hk3 hk c hc σ hp (weak_of_conv hk3 (fun a => x (c a)) σ hp) hw

/-- **Line bridge** (view `N_X × N_Y`). -/
theorem h29g_lin_row (T : Facets29 x) (hres : H29GenResid T) {X Y : Fin 9} {pat : Fin 9 → Bool}
    (hg : (h29g_lin X Y pat).Good s0x_S29) (hfac : LinFac T X Y pat)
    {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (hk : h29g_k pat = k) (c : ZMod k → Fin 7)
    (hc : ∀ a : ZMod k, c a = (h29g_cyc pat).getD a.val 0) (σ : ℝ) {p w : ℝ³}
    (hp : ∀ a b d : ZMod k, CycBetween a b d →
      0 < σ * det3 (x (c b) - x (c a)) (x (c d) - x (c a)) p)
    (hv : ∀ a : ZMod k, 0 ≤ σ * det3 (x (c (a + 1)) - x (c a)) (x (c (a + 2)) - x (c a))
      (cross ((s0x_fac29 T).N X) ((s0x_fac29 T).N Y)))
    (hw : ∀ a : ZMod k, 0 ≤ σ * det3 (x (c (a + 1)) - x (c a)) (x (c (a + 2)) - x (c a)) w) :
    0 ≤ ⟪w, cross ((s0x_fac29 T).N X) ((s0x_fac29 T).N Y)⟫ := by
  have hu0 : cross ((s0x_fac29 T).N X) ((s0x_fac29 T).N Y) ≠ 0 := by
    obtain ⟨-, -, -, -, t0, h0X, h0Y⟩ := hg
    intro h0
    obtain ⟨a, b⟩ := hfac t0 h0X h0Y
    rw [h0] at a b
    cases hpt : pat t0
    · have := b hpt; simp at this
    · have := a hpt; simp at this
  exact turnCone_row hk3 (fun a => x (c a)) σ hp hv hu0
    (notRob_tr pat hk c hc _ (lin_notRob T hres hg hfac)) hw

/-! ## 4. Lemma L1 (AXB: seg15 rim 0143 ray `x4 - x3`, seg13 rim 02465 ray `x6 - x4`) -/

open StageG

/-- Ray `x6 - x4`, turn at `(0,2,4)` of rim 02465 (coordinates; must be `≤ 0`). -/
def W0L1 (N : NF29 x) : ℝ :=
  N.a0 * N.h2 * N.t - N.a2 * N.h0 * N.t - N.b0 * N.h2 * N.s + N.b0 * N.h2 + N.b2 * N.h0 * N.s
    - N.b2 * N.h0 + N.h0 * N.t - N.h2 * N.t

/-- Ray `x6 - x4`, turn at `(5,0,2)` of rim 02465 (coordinates; must be `≤ 0`). -/
def W4L1 (N : NF29 x) : ℝ :=
  N.a0 * N.h2 * N.t - N.a2 * N.h0 * N.t - N.b0 * N.h2 * N.s + N.b0 * N.h2 + N.b2 * N.h0 * N.s
    - N.b2 * N.h0 - N.h0 * N.s + N.h0 + N.h2 * N.s - N.h2

/-- **Cell L1**: the AXB sign cell `S > 0, s < 1, t < 1`, `b0 > 0` (rim 0143 convex at `x5 - x1`, ray
`x4 - x3` weakly in its turn cone), the seg15 mask (`g5 > 0`: C down; `a2 + h2 < 1`: G down; `s < 1`: H up),
and the two non-trivial turn conditions `W0, W4 ≤ 0` of the ray `x6 - x4` on rim 02465. -/
def CellL1 (N : NF29 x) : Prop :=
  0 < S N ∧ N.s < 1 ∧ N.t < 1 ∧ 0 < N.b0 ∧ 0 < g5 N ∧ N.a2 + N.h2 < 1 ∧ W0L1 N ≤ 0 ∧ W4L1 N ≤ 0

/-- seg15 pattern `-+-+-+-++` (rim 0143). -/
def pat15 : Fin 9 → Bool := ![false, true, false, true, false, true, false, true, true]
/-- seg13 pattern `--++--+++` (rim 02465, all facings forced). -/
def pat13 : Fin 9 → Bool := ![false, false, true, true, false, false, true, true, true]

theorem good15 : (h29g_seg 1 5 pat15).Good s0x_S29 := by decide
theorem good13 : (h29g_seg 1 3 pat13).Good s0x_S29 := by decide
theorem k15 : h29g_k pat15 = 4 := by decide
theorem k13 : h29g_k pat13 = 5 := by decide
theorem c15 : ∀ a : ZMod 4, (![0, 1, 4, 3] : ZMod 4 → Fin 7) a = (h29g_cyc pat15).getD a.val 0 := by
  intro a; fin_cases a <;> decide
theorem c13 : ∀ a : ZMod 5, (![0, 2, 4, 6, 5] : ZMod 5 → Fin 7) a =
    (h29g_cyc pat13).getD a.val 0 := by
  intro a; fin_cases a <;> decide

theorem slk_pos (N : NF29 x) (t : Fin 9) (i : Fin 7) (h : i ∉ s0x_S29 t) : 0 < slk N t i := by
  unfold slk
  exact div_pos (neg_pos.2 ((s0x_fac29 N.facets).neg t i h)) (stageG_D2pos N)

theorem slk_C_51 (N : NF29 x) : slk N 2 5 - slk N 2 1 = g5 N := by
  rw [slk_023, slk_023]
  simp only [Matrix.cons_val, StageG.g5]
  ring

theorem slk_G_51 (N : NF29 x) : slk N 6 5 - slk N 6 1 = 1 - N.a2 - N.h2 := by
  rw [slk_234, slk_234]
  simp only [Matrix.cons_val]
  ring

theorem slk_H_51 (N : NF29 x) : slk N 7 5 - slk N 7 1 = N.s - 1 := by
  rw [slk_346, slk_346]
  simp only [Matrix.cons_val]
  ring

theorem fac15 (N : NF29 x) (hg5 : 0 < g5 N) (hah : N.a2 + N.h2 < 1) (hs1 : N.s < 1) :
    SegFac N.facets 1 5 pat15 := by
  have hD := stageG_D2pos N
  intro t hi hj
  have ht : t = 2 ∨ t = 6 ∨ t = 7 := by
    have H : ∀ t : Fin 9, (1 : Fin 7) ∉ s0x_S29 t → (5 : Fin 7) ∉ s0x_S29 t →
        t = 2 ∨ t = 6 ∨ t = 7 := by decide
    exact H t hi hj
  rcases ht with rfl | rfl | rfl
  · rw [stageG_fval, stageG_fval]
    have := slk_C_51 N
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD hg5]⟩
  · rw [stageG_fval, stageG_fval]
    have := slk_G_51 N
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD (show 0 < 1 - N.a2 - N.h2 by linarith)]⟩
  · rw [stageG_fval, stageG_fval]
    have := slk_H_51 N
    exact ⟨fun _ => by nlinarith [mul_pos hD (sub_pos.2 hs1)], fun h => absurd h (by decide)⟩

theorem fac13 (N : NF29 x) : SegFac N.facets 1 3 pat13 := by
  intro t hi hj
  have H : ∀ t : Fin 9, (1 : Fin 7) ∉ s0x_S29 t → (3 : Fin 7) ∉ s0x_S29 t → False := by decide
  exact (H t hi hj).elim

theorem dpos (N : NF29 x) {q : ℝ} (hq : 0 < q) : 0 < N.D * (q * det3 N.E₁ N.E₂ N.E₃) := by
  have := stageG_D2pos N
  unfold NF29.D at this ⊢
  nlinarith

theorem dnn (N : NF29 x) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ N.D * (q * det3 N.E₁ N.E₂ N.E₃) := by
  have := stageG_D2pos N
  unfold NF29.D at this ⊢
  nlinarith

theorem dneg (N : NF29 x) {q : ℝ} (hq : q < 0) : 0 < -N.D * (q * det3 N.E₁ N.E₂ N.E₃) := by
  have := stageG_D2pos N
  unfold NF29.D at this ⊢
  nlinarith

theorem dnp (N : NF29 x) {q : ℝ} (hq : q ≤ 0) : 0 ≤ -N.D * (q * det3 N.E₁ N.E₂ N.E₃) := by
  have := stageG_D2pos N
  unfold NF29.D at this ⊢
  nlinarith

theorem zmod4_forall {Q : ZMod 4 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) : ∀ a, Q a := by
  intro a; fin_cases a
  exacts [h0, h1, h2, h3]

theorem zmod5_forall {Q : ZMod 5 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) (h4 : Q 4) :
    ∀ a, Q a := by
  intro a; fin_cases a
  exacts [h0, h1, h2, h3, h4]

theorem zmod5_edge {Q : ZMod 5 → ZMod 5 → Prop}
    (q02 : Q 0 2) (q03 : Q 0 3) (q04 : Q 0 4) (q13 : Q 1 3) (q14 : Q 1 4) (q10 : Q 1 0)
    (q24 : Q 2 4) (q20 : Q 2 0) (q21 : Q 2 1) (q30 : Q 3 0) (q31 : Q 3 1) (q32 : Q 3 2)
    (q41 : Q 4 1) (q42 : Q 4 2) (q43 : Q 4 3) :
    ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 → Q i j := by
  intro i j h1 h2
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h1 | exact absurd rfl h2 | assumption

/-- Row 1 of L1: `⟪x4 - x3, x5 - x1⟫ ≥ 0`. -/
theorem l1_row1 (N : NF29 x) (hres : H29GenResid N.facets) (hb0 : 0 < N.b0) (hg5 : 0 < g5 N)
    (hah : N.a2 + N.h2 < 1) (hs1 : N.s < 1) : 0 ≤ ⟪x 4 - x 3, x 5 - x 1⟫ := by
  have e0 : 0 < N.D * det3 (x 1 - x 0) (x 4 - x 0) (x 5 - x 1) := by
    nf29_simp N; refine dpos N ?_; simp only [det3c]; nlinarith [N.hh0]
  have e1 : 0 < N.D * det3 (x 4 - x 1) (x 3 - x 1) (x 5 - x 1) := by
    nf29_simp N; refine dpos N ?_; simp only [det3c]; nlinarith
  have e2 : 0 < N.D * det3 (x 3 - x 4) (x 0 - x 4) (x 5 - x 1) := by
    nf29_simp N; refine dpos N ?_; simp only [det3c]; nlinarith [N.t345_0]
  have e3 : 0 < N.D * det3 (x 0 - x 3) (x 1 - x 3) (x 5 - x 1) := by
    nf29_simp N; refine dpos N ?_; simp only [det3c]; nlinarith [N.ha0]
  have f0 : 0 ≤ N.D * det3 (x 1 - x 0) (x 4 - x 0) (x 4 - x 3) := by
    nf29_simp N; refine dnn N ?_; simp only [det3c]; nlinarith
  have f1 : 0 ≤ N.D * det3 (x 4 - x 1) (x 3 - x 1) (x 4 - x 3) := by
    nf29_simp N; refine dnn N ?_; simp only [det3c]; nlinarith
  have f2 : 0 ≤ N.D * det3 (x 3 - x 4) (x 0 - x 4) (x 4 - x 3) := by
    nf29_simp N; refine dnn N ?_; simp only [det3c]; nlinarith
  have f3 : 0 ≤ N.D * det3 (x 0 - x 3) (x 1 - x 3) (x 4 - x 3) := by
    nf29_simp N; refine dnn N ?_; simp only [det3c]; nlinarith
  have hp := convR3_four (fun a : ZMod 4 => x ((![0, 1, 4, 3] : ZMod 4 → Fin 7) a)) N.D (x 5 - x 1)
    (zmod4_forall e0 e1 e2 e3)
  exact h29g_seg_row_self N.facets hres good15 (fac15 N hg5 hah hs1) (by norm_num) k15 _ c15 N.D
    hp (zmod4_forall f0 f1 f2 f3)

/-- Row 2 of L1: `⟪x6 - x4, x3 - x1⟫ ≥ 0`. -/
theorem l1_row2 (N : NF29 x) (hres : H29GenResid N.facets) (hS : 0 < S N) (hW0 : W0L1 N ≤ 0)
    (hW4 : W4L1 N ≤ 0) : 0 ≤ ⟪x 6 - x 4, x 3 - x 1⟫ := by
  have sH0 := slk_pos N 7 0 (by decide)
  rw [slk_346] at sH0; simp at sH0
  have sI2 := slk_pos N 8 2 (by decide)
  rw [slk_356] at sI2; simp at sI2
  -- base view `x3 - x1`, edge form (15 facts, orientation `-D`)
  have q02 : 0 < -N.D * det3 (x 2 - x 0) (x 4 - x 0) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [N.hDD, N.hb2, N.hF4, N.hF5, N.hE24]
  have q03 : 0 < -N.D * det3 (x 2 - x 0) (x 6 - x 0) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]
    nlinarith [mul_pos N.ht N.hF5, mul_pos N.hs N.hF4, N.d023]
  have q04 : 0 < -N.D * det3 (x 2 - x 0) (x 5 - x 0) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [N.hE35, N.hF5]
  have q13 : 0 < -N.D * det3 (x 4 - x 2) (x 6 - x 2) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [mul_pos N.hh2 N.ht, N.d234]
  have q14 : 0 < -N.D * det3 (x 4 - x 2) (x 5 - x 2) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [N.t345_2, N.hh2]
  have q10 : 0 < -N.D * det3 (x 4 - x 2) (x 0 - x 2) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [N.hDD, N.hb2, N.hF4, N.hF5, N.hE24]
  have q24 : 0 < -N.D * det3 (x 6 - x 4) (x 5 - x 4) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [N.hst]
  have q20 : 0 < -N.D * det3 (x 6 - x 4) (x 0 - x 4) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [sH0, mul_pos N.ht N.hh0]
  have q21 : 0 < -N.D * det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [mul_pos N.hh2 N.ht, N.d234]
  have q30 : 0 < -N.D * det3 (x 5 - x 6) (x 0 - x 6) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [N.d035, mul_pos N.hs N.hh0]
  have q31 : 0 < -N.D * det3 (x 5 - x 6) (x 2 - x 6) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [sI2, mul_pos N.hs N.hh2]
  have q32 : 0 < -N.D * det3 (x 5 - x 6) (x 4 - x 6) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [N.hst]
  have q41 : 0 < -N.D * det3 (x 0 - x 5) (x 2 - x 5) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [N.hE35, N.hF5]
  have q42 : 0 < -N.D * det3 (x 0 - x 5) (x 4 - x 5) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [N.t345_0, N.hh0]
  have q43 : 0 < -N.D * det3 (x 0 - x 5) (x 6 - x 5) (x 3 - x 1) := by
    nf29_simp N; refine dneg N ?_; simp only [det3c]; nlinarith [N.d035, mul_pos N.hs N.hh0]
  -- the ray `x6 - x4`
  have f0 : 0 ≤ -N.D * det3 (x 2 - x 0) (x 4 - x 0) (x 6 - x 4) := by
    nf29_simp N; refine dnp N ?_; simp only [det3c]; unfold W0L1 at hW0; linarith
  have f1 : 0 ≤ -N.D * det3 (x 4 - x 2) (x 6 - x 2) (x 6 - x 4) := by
    nf29_simp N; refine dnp N ?_; simp only [det3c]; linarith
  have f2 : 0 ≤ -N.D * det3 (x 6 - x 4) (x 5 - x 4) (x 6 - x 4) := by
    nf29_simp N; refine dnp N ?_; simp only [det3c]; linarith
  have f3 : 0 ≤ -N.D * det3 (x 5 - x 6) (x 0 - x 6) (x 6 - x 4) := by
    nf29_simp N; refine dnp N ?_; simp only [det3c]; unfold S at hS; nlinarith [mul_pos N.hh0 hS]
  have f4 : 0 ≤ -N.D * det3 (x 0 - x 5) (x 2 - x 5) (x 6 - x 4) := by
    nf29_simp N; refine dnp N ?_; simp only [det3c]; unfold W4L1 at hW4; linarith
  have hp := convR3_of_edge (by norm_num) (fun a : ZMod 5 => x ((![0, 2, 4, 6, 5] : ZMod 5 → Fin 7) a))
    (-N.D) (x 3 - x 1)
    (zmod5_edge q02 q03 q04 q13 q14 q10 q24 q20 q21 q30 q31 q32 q41 q42 q43)
  exact h29g_seg_row_self N.facets hres good13 (fac13 N) (by norm_num) k13 _ c13 (-N.D)
    hp (zmod5_forall f0 f1 f2 f3 f4)

/-- The AXB identity of L1 (t29S1 sec. 3). -/
theorem l1_identity (N : NF29 x) :
    S N * (⟪x 4 - x 3, x 5 - x 1⟫ + ⟪x 6 - x 4, x 3 - x 1⟫) =
      S N * ⟪x 4 - x 6, x 5 - x 6⟫ + (1 - N.t) * ⟪x 3 - x 6, x 4 - x 6⟫ +
        (1 - N.s) * ⟪x 3 - x 6, x 5 - x 6⟫ := by
  have a1 : x 4 - x 3 = N.E₁ + N.E₃ := by nf29_vec N
  have a2 : x 5 - x 1 = N.E₂ := by nf29_vec N
  have a3 : x 6 - x 4 = (N.s - 1) • N.E₁ + N.t • N.E₂ := by nf29_vec N
  have a4 : x 3 - x 1 = -N.E₃ := by nf29_vec N
  have a5 : x 4 - x 6 = (1 - N.s) • N.E₁ - N.t • N.E₂ := by nf29_vec N
  have a6 : x 5 - x 6 = -N.s • N.E₁ + (1 - N.t) • N.E₂ := by nf29_vec N
  have a7 : x 3 - x 6 = -N.s • N.E₁ - N.t • N.E₂ - N.E₃ := by nf29_vec N
  rw [a1, a2, a3, a4, a5, a6, a7]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm N.E₁ N.E₂,
    real_inner_comm N.E₁ N.E₃, real_inner_comm N.E₂ N.E₃]
  unfold S
  ring

/-- **Lemma L1.**  On `CellL1`, `H29GenResid` and `OB6` force the trirectangular corner `Z29`. -/
theorem l1_cell (N : NF29 x) (hC : CellL1 N) (hres : H29GenResid N.facets) (hOB : OB6 x) :
    Z29 x := by
  obtain ⟨hS, hs1, ht1, hb0, hg5, hah, hW0, hW4⟩ := hC
  have r1 := l1_row1 N hres hb0 hg5 hah hs1
  have r2 := l1_row2 N hres hS hW0 hW4
  have hid := l1_identity N
  have hsum : 0 ≤ (1 - N.t) * ⟪x 3 - x 6, x 4 - x 6⟫ + (1 - N.s) * ⟪x 3 - x 6, x 5 - x 6⟫ +
      S N * ⟪x 4 - x 6, x 5 - x 6⟫ := by
    nlinarith [mul_nonneg hS.le (add_nonneg r1 r2)]
  exact three_zero (sub_pos.2 ht1) (sub_pos.2 hs1) hS hOB.1 hOB.2.1 hOB.2.2 hsum

theorem l1_cell_false (N : NF29 x) (hC : CellL1 N) (hres : H29GenResid N.facets) (hOB : OB6 x)
    (hZ : ¬ Z29 x) : False :=
  hZ (l1_cell N hC hres hOB)

/-- Satisfiability: shape 1 of `t29T2/out/all.txt` (`c3`) satisfies every `NF29` inequality and `CellL1`. -/
theorem cellL1_sat : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ,
    0 < h0 ∧ 0 < h2 ∧ a0 < 0 ∧ b2 < 0 ∧ a0 + b0 + h0 < 1 ∧ a2 + b2 + h2 < 1 ∧
    0 < h2 * b0 - h0 * b2 ∧ 0 < h0 * a2 - h2 * a0 ∧ 0 < a0 * b2 - a2 * b0 ∧
    0 < a0 * b2 - a2 * b0 + (b0 * (1 - h2) - b2 * (1 - h0)) ∧
    0 < a0 * b2 - a2 * b0 + (a2 * (1 - h0) - a0 * (1 - h2)) ∧
    (b0 - 1 + h0) * a2 - a0 * b2 + a0 * (1 - h2) < 0 ∧
    0 < a0 * b2 + (1 - h2 - a2) * b0 - b2 * (1 - h0) ∧
    0 < s ∧ 0 < t ∧ 1 < s + t ∧
    0 < a0 * b2 - a2 * b0 + s * (b0 * (1 - h2) - b2 * (1 - h0)) + t * (a2 * (1 - h0) - a0 * (1 - h2)) ∧
    0 < -((b0 - 1 + h0) * s - a0 * t + a0) ∧ 0 < b2 * s + (1 - h2 - a2) * t - b2 ∧
    -- CellL1
    0 < s + t - 1 ∧ s < 1 ∧ t < 1 ∧ 0 < b0 ∧ 0 < a2 * (1 - h0) - a0 * (1 - h2) ∧ a2 + h2 < 1 ∧
    a0 * h2 * t - a2 * h0 * t - b0 * h2 * s + b0 * h2 + b2 * h0 * s - b2 * h0 + h0 * t - h2 * t ≤ 0 ∧
    a0 * h2 * t - a2 * h0 * t - b0 * h2 * s + b0 * h2 + b2 * h0 * s - b2 * h0 - h0 * s + h0 +
      h2 * s - h2 ≤ 0 :=
  ⟨-41/2048, 171/512, 5/1024, -41/4096, -5/1024, 411/2048, 3071/4096, 3081/4096, by norm_num⟩

end Minimality.H29.W2

/-! ### L1 ray turns from K1a (Sonnet t29W3): `W0 = t V - F4 S`, `W4 = (1 - s) V - F5 S` -/

namespace Minimality.H29.W2
open StageG
variable {x : Fin 7 → ℝ³}

/-- K1a: `V = h f - k d` with `d = 1 - a0 - b0 - h0`, `f = 1 - a2 - b2 - h2`, `h = h0`, `k = h2`. -/
noncomputable def V29 (N : NF29 x) : ℝ :=
  N.h0 * (1 - N.a2 - N.b2 - N.h2) - N.h2 * (1 - N.a0 - N.b0 - N.h0)

/-- Identity: `W0 = t V - F4 S`. -/
theorem w0_identity (N : NF29 x) :
    W0L1 N = N.t * V29 N - (N.h2 * N.b0 - N.h0 * N.b2) * (N.s + N.t - 1) := by
  unfold W0L1 V29; ring

/-- Identity: `W4 = (1-s) V - F5 S`. -/
theorem w4_identity (N : NF29 x) :
    W4L1 N = (1 - N.s) * V29 N - (N.h0 * N.a2 - N.h2 * N.a0) * (N.s + N.t - 1) := by
  unfold W4L1 V29; ring

/-- `W0L1 <= 0` from NF29 and K1a (`V < 0`; `V <= 0` suffices). -/
theorem w0_le (N : NF29 x) (hV : V29 N ≤ 0) : W0L1 N ≤ 0 := by
  have h1 := N.hF4; have h2 := N.hst; have h3 := N.ht
  rw [w0_identity]
  nlinarith [mul_nonneg h3.le (neg_nonneg.2 hV), mul_pos h1 (show 0 < N.s + N.t - 1 by linarith)]

/-- `W4L1 <= 0` from NF29, `s <= 1` and K1a. -/
theorem w4_le (N : NF29 x) (hs1 : N.s ≤ 1) (hV : V29 N ≤ 0) : W4L1 N ≤ 0 := by
  have h1 := N.hF5; have h2 := N.hst
  rw [w4_identity]
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hV), mul_pos h1 (show 0 < N.s + N.t - 1 by linarith)]

/-- Variant of `l1_cell` with `W0, W4 <= 0` replaced by K1a. -/
theorem l1_cell' (N : NF29 x) (hV : V29 N ≤ 0)
    (hC : 0 < S N ∧ N.s < 1 ∧ N.t < 1 ∧ 0 < N.b0 ∧ 0 < g5 N ∧ N.a2 + N.h2 < 1)
    (hres : H29GenResid N.facets) (hOB : OB6 x) : Z29 x :=
  l1_cell N ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2,
    w0_le N hV, w4_le N hC.2.1.le hV⟩ hres hOB


/-- `V29` is the bridge's `NF29.V` (K1a sign: `N.V < 0`). -/
theorem v29_eq (N : NF29 x) : V29 N = N.V := by
  unfold V29 NF29.V; ring

end Minimality.H29.W2
