module

public import Minimality.SplitEdgePlane

/-!
# Unimodal strict rims are depth-separated (generic case)

Proves the discrete intermediate-value theorem for strictly unimodal generic rims (Task FE1):
if `X : ZMod k → ℝ³` (`4 ≤ k`) is a strict ccw rim at `w` (`StrictRimCcw X w`) with pairwise
distinct depths `⟪X i, w⟫`, strictly unimodal along the cycle with unique minimum `m` and
maximum `M` (`StrictlyUnimodal X w m M`), and no two rim edges are parallel in projection
(`NoParallelRimEdges X w`), then there exists `(a, c)` such that `Split.IsDepthSeparatedAt X w a c`.

As a corollary (`edgePlaneAny_of_unimodal`), adding `HiddenInTriangles` and the non-degeneracy
condition `hnd` yields `Gen.EdgePlaneAny x` via `splitRows_of_isDepthSeparatedAt` and
`EV.epRows_of_splitRows`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.Split.UnimodalSplit

open scoped RealInnerProductSpace
open Finset

/-- `X : ZMod k → ℝ³` is a strict ccw rim at `w` (polygon-level form of `StrictRimN`). -/
def StrictRimCcw {k : ℕ} [NeZero k] (X : ZMod k → ℝ³) (w : ℝ³) : Prop :=
  ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 → 0 < det3 (X (i + 1) - X i) (X j - X i) w

/-- Strictly unimodal depths along the cycle `ZMod k`, with unique minimum `m` and maximum `M`. -/
def StrictlyUnimodal {k : ℕ} [NeZero k] (X : ZMod k → ℝ³) (w : ℝ³) (m M : ZMod k) : Prop :=
  m ≠ M ∧
    (∀ s : ℕ, s < (M - m).val → ⟪X (m + (s : ZMod k)), w⟫ < ⟪X (m + ((s + 1 : ℕ) : ZMod k)), w⟫) ∧
    (∀ s : ℕ, (M - m).val ≤ s → s < k →
      ⟪X (m + ((s + 1 : ℕ) : ZMod k)), w⟫ < ⟪X (m + (s : ZMod k)), w⟫)

private lemma det3_sub_right (a w b c : ℝ³) :
    det3 a w (b - c) = det3 a w b - det3 a w c := by
  simp only [det3, PiLp.sub_apply]; ring

private lemma det3_swap_mid (a b c : ℝ³) : det3 a b c = -det3 a c b := by
  simp only [det3]; ring

private lemma projP_isCcw {k : ℕ} [NeZero k] (hk : 3 ≤ k) (X : ZMod k → ℝ³) (w : ℝ³)
    (hrim : StrictRimCcw X w) (a : ZMod k) :
    let d := X (a + 1) - X a
    let N := cross d w
    0 < ⟪N, N⟫ ∧ Minimality.IsCcwPolygon (fun i => projP N w (X i)) := by
  intro d N
  have hj : ∃ j : ZMod k, j ≠ a ∧ j ≠ a + 1 := by
    refine ⟨a + 2, ?_, ?_⟩
    · have := Minimality.zmod_add_ne (k := k) (a := 0) (b := 2) (by omega) (by omega) (by decide) a
      simpa using this.symm
    · have := Minimality.zmod_add_ne (k := k) (a := 1) (b := 2) (by omega) (by omega) (by decide) a
      simpa using this.symm
  obtain ⟨j, hj1, hj2⟩ := hj
  have hrj := hrim a j hj1 hj2
  have hN0 : N ≠ 0 := by
    intro hN
    have h0 : det3 d (X j - X a) w = -⟪N, X j - X a⟫ := by
      rw [det3_swap_mid, det3_eq_inner]
    rw [hN, inner_zero_left, neg_zero] at h0
    linarith
  have hnn0 : 0 < ⟪N, N⟫ := (real_inner_self_nonneg (x := N)).lt_of_ne' (fun h => hN0 (inner_self_eq_zero.mp h))
  refine ⟨hnn0, hk, fun i l hli hl1 => ?_⟩
  rw [projP_sub, projP_sub, cross2_projP]
  exact mul_pos hnn0 (hrim i l hli hl1)

/-! ## Unimodal depth structure and discrete intermediate-value theorem -/

private lemma strictlyUnimodal_chain1_lt {k : ℕ} [NeZero k] {X : ZMod k → ℝ³} {w : ℝ³}
    {m M : ZMod k} (huni : StrictlyUnimodal X w m M) :
    ∀ s t : ℕ, s < t → t ≤ (M - m).val →
      ⟪X (m + (s : ZMod k)), w⟫ < ⟪X (m + (t : ZMod k)), w⟫ := by
  intro s t hst ht
  induction t with
  | zero => omega
  | succ t ih =>
    have hstep := huni.2.1 t (by omega)
    by_cases hst' : s < t
    · exact lt_trans (ih hst' (by omega)) hstep
    · have : s = t := by omega
      subst this; exact hstep

private lemma strictlyUnimodal_chain2_lt {k : ℕ} [NeZero k] {X : ZMod k → ℝ³} {w : ℝ³}
    {m M : ZMod k} (huni : StrictlyUnimodal X w m M) :
    ∀ s t : ℕ, (M - m).val ≤ s → s < t → t ≤ k →
      ⟪X (m + (t : ZMod k)), w⟫ < ⟪X (m + (s : ZMod k)), w⟫ := by
  intro s t hs hst ht
  induction t with
  | zero => omega
  | succ t ih =>
    have hstep := huni.2.2 t (by omega) (by omega)
    by_cases hst' : s < t
    · exact lt_trans hstep (ih hst' (by omega))
    · have : s = t := by omega
      subst this; exact hstep

private lemma strictlyUnimodal_min_max {k : ℕ} [NeZero k] {X : ZMod k → ℝ³} {w : ℝ³}
    {m M : ZMod k} (huni : StrictlyUnimodal X w m M) :
    (∀ i : ZMod k, i ≠ m → ⟪X m, w⟫ < ⟪X i, w⟫) ∧
    (∀ i : ZMod k, i ≠ M → ⟪X i, w⟫ < ⟪X M, w⟫) := by
  have hk_pos : 0 < k := NeZero.pos k
  have hL_pos : 0 < (M - m).val := by
    by_contra h0
    have hz : (M - m).val = 0 := by omega
    have : M - m = 0 := by rw [← ZMod.natCast_zmod_val (M - m), hz]; simp
    exact huni.1 (sub_eq_zero.mp this).symm
  have hL_lt : (M - m).val < k := ZMod.val_lt _
  have hm_eq : X (m + ((0 : ℕ) : ZMod k)) = X m := by simp
  have hM_eq : m + ((M - m).val : ZMod k) = M := by rw [ZMod.natCast_zmod_val]; ring
  have hk_eq : m + (k : ZMod k) = m := by simp
  refine ⟨fun i him => ?_, fun i hiM => ?_⟩
  · set s := (i - m).val
    have hs_lt : s < k := ZMod.val_lt _
    have hs_pos : 0 < s := by
      by_contra h0
      have hz_eq : s = 0 := by omega
      have hs_eq : (i - m : ZMod k) = 0 := by
        rw [← ZMod.natCast_zmod_val (i - m)]
        change ((s : ℕ) : ZMod k) = 0
        rw [hz_eq]; simp
      exact him (sub_eq_zero.mp hs_eq)
    have hi_eq : m + (s : ZMod k) = i := by rw [ZMod.natCast_zmod_val]; ring
    rw [← hi_eq]
    by_cases hsL : s ≤ (M - m).val
    · simpa using strictlyUnimodal_chain1_lt huni 0 s hs_pos hsL
    · have := strictlyUnimodal_chain2_lt huni s k (by omega) hs_lt le_rfl
      simpa [hk_eq] using this
  · set s := (i - m).val
    have hs_lt : s < k := ZMod.val_lt _
    have hs_ne : s ≠ (M - m).val := by
      intro h
      apply hiM
      have : i - m = M - m := by
        rw [← ZMod.natCast_zmod_val (i - m), ← ZMod.natCast_zmod_val (M - m)]
        change ((s : ℕ) : ZMod k) = _
        rw [h]
      linear_combination this
    have hi_eq : m + (s : ZMod k) = i := by rw [ZMod.natCast_zmod_val]; ring
    rw [← hi_eq, ← hM_eq]
    by_cases hsL : s < (M - m).val
    · exact strictlyUnimodal_chain1_lt huni s (M - m).val hsL le_rfl
    · exact strictlyUnimodal_chain2_lt huni (M - m).val s le_rfl (by omega) (by omega)

/-- Depth-separation arc condition at `(e2, c)` when `c` is on Chain 1 (`0 < (c - m).val < L`)
and `e2` is on Chain 2 (`L ≤ (e2 - m).val < k`) with `⟪X (e2 + 1), w⟫ < ⟪X c, w⟫ < ⟪X e2, w⟫`. -/
private lemma depthArcs_of_chain1 {k : ℕ} [NeZero k] {X : ZMod k → ℝ³} {w : ℝ³}
    {m M : ZMod k} (huni : StrictlyUnimodal X w m M) {c e2 : ZMod k}
    (_hc1 : 0 < (c - m).val) (hc2 : (c - m).val < (M - m).val)
    (he1 : (M - m).val ≤ (e2 - m).val) (he2 : (e2 - m).val < k)
    (hz1 : ⟪X (e2 + 1), w⟫ < ⟪X c, w⟫) (hz2 : ⟪X c, w⟫ < ⟪X e2, w⟫) :
    ((∀ s : ℕ, 0 < s → s ≤ (e2 - c).val → ⟪X c, w⟫ < ⟪X (c + (s : ZMod k)), w⟫) ∧
      ∀ s : ℕ, (e2 - c).val < s → s < k → ⟪X (c + (s : ZMod k)), w⟫ < ⟪X c, w⟫) ∨
    ((∀ s : ℕ, 0 < s → s ≤ (e2 - c).val → ⟪X (c + (s : ZMod k)), w⟫ < ⟪X c, w⟫) ∧
      ∀ s : ℕ, (e2 - c).val < s → s < k → ⟪X c, w⟫ < ⟪X (c + (s : ZMod k)), w⟫) := by
  left
  have hec : (e2 - c).val = (e2 - m).val - (c - m).val := by
    have hsum : (e2 - m) = (e2 - c) + (c - m) := by ring
    have hlt1 : (e2 - m).val < k := ZMod.val_lt _
    have hlt2 : (c - m).val < k := ZMod.val_lt _
    have hlt3 : (e2 - c).val < k := ZMod.val_lt _
    have hval := congrArg ZMod.val hsum
    rw [ZMod.val_add] at hval
    by_cases hsum_lt : (e2 - c).val + (c - m).val < k
    · rw [Nat.mod_eq_of_lt hsum_lt] at hval; omega
    · exfalso
      have : ((e2 - c).val + (c - m).val) % k = (e2 - c).val + (c - m).val - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨fun s hs1 hs2 => ?_, fun s hs1 hs2 => ?_⟩
  · have hc_s : c + (s : ZMod k) = m + (((c - m).val + s : ℕ) : ZMod k) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hc_s]
    by_cases hL : (c - m).val + s ≤ (M - m).val
    · have hc_eq : c = m + ((c - m).val : ZMod k) := by rw [ZMod.natCast_zmod_val]; ring
      conv_lhs => rw [hc_eq]
      exact strictlyUnimodal_chain1_lt huni (c - m).val ((c - m).val + s) (by omega) hL
    · have hle : (c - m).val + s ≤ (e2 - m).val := by omega
      have he2_eq : e2 = m + ((e2 - m).val : ZMod k) := by rw [ZMod.natCast_zmod_val]; ring
      by_cases heq : (c - m).val + s = (e2 - m).val
      · rw [heq, ← he2_eq]; exact hz2
      · have := strictlyUnimodal_chain2_lt huni ((c - m).val + s) (e2 - m).val (by omega) (by omega) (by omega)
        rw [← he2_eq] at this; exact lt_trans hz2 this
  · have hc_s : c + (s : ZMod k) = m + (((c - m).val + s : ℕ) : ZMod k) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hc_s]
    by_cases hlt_k : (c - m).val + s < k
    · have he1_pos : (e2 - m).val + 1 ≤ (c - m).val + s := by omega
      have he1_eq : e2 + 1 = m + (((e2 - m).val + 1 : ℕ) : ZMod k) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      by_cases heq : (e2 - m).val + 1 = (c - m).val + s
      · rw [← heq, ← he1_eq]; exact hz1
      · have := strictlyUnimodal_chain2_lt huni ((e2 - m).val + 1) ((c - m).val + s) (by omega) (by omega) (by omega)
        rw [← he1_eq] at this; exact lt_trans this hz1
    · have hmod : (((c - m).val + s : ℕ) : ZMod k) = (((c - m).val + s - k : ℕ) : ZMod k) := by
        have : (c - m).val + s = ((c - m).val + s - k) + k := by omega
        rw [this]; push_cast; simp
      rw [hmod]
      have hlt_c : (c - m).val + s - k < (c - m).val := by omega
      have hc_eq : c = m + ((c - m).val : ZMod k) := by rw [ZMod.natCast_zmod_val]; ring
      conv_rhs => rw [hc_eq]
      exact strictlyUnimodal_chain1_lt huni ((c - m).val + s - k) (c - m).val hlt_c (by omega)

/-- Depth-separation arc condition at `(e1, c)` when `c` is on Chain 2 (`L < (c - m).val < k`)
and `e1` is on Chain 1 (`(e1 - m).val < L`) with `⟪X e1, w⟫ < ⟪X c, w⟫ < ⟪X (e1 + 1), w⟫`. -/
private lemma depthArcs_of_chain2 {k : ℕ} [NeZero k] {X : ZMod k → ℝ³} {w : ℝ³}
    {m M : ZMod k} (huni : StrictlyUnimodal X w m M) {c e1 : ZMod k}
    (hc1 : (M - m).val < (c - m).val) (hc2 : (c - m).val < k)
    (he1 : (e1 - m).val < (M - m).val)
    (hz1 : ⟪X e1, w⟫ < ⟪X c, w⟫) (hz2 : ⟪X c, w⟫ < ⟪X (e1 + 1), w⟫) :
    ((∀ s : ℕ, 0 < s → s ≤ (e1 - c).val → ⟪X c, w⟫ < ⟪X (c + (s : ZMod k)), w⟫) ∧
      ∀ s : ℕ, (e1 - c).val < s → s < k → ⟪X (c + (s : ZMod k)), w⟫ < ⟪X c, w⟫) ∨
    ((∀ s : ℕ, 0 < s → s ≤ (e1 - c).val → ⟪X (c + (s : ZMod k)), w⟫ < ⟪X c, w⟫) ∧
      ∀ s : ℕ, (e1 - c).val < s → s < k → ⟪X c, w⟫ < ⟪X (c + (s : ZMod k)), w⟫) := by
  right
  have hec : (e1 - c).val = k - (c - m).val + (e1 - m).val := by
    have hsum : (e1 - c) + (c - m) = (e1 - m) := by ring
    have hlt1 : (e1 - m).val < k := ZMod.val_lt _
    have hlt2 : (c - m).val < k := ZMod.val_lt _
    have hlt3 : (e1 - c).val < k := ZMod.val_lt _
    have hval := congrArg ZMod.val hsum
    rw [ZMod.val_add] at hval
    by_cases hsum_lt : (e1 - c).val + (c - m).val < k
    · rw [Nat.mod_eq_of_lt hsum_lt] at hval; omega
    · have : ((e1 - c).val + (c - m).val) % k = (e1 - c).val + (c - m).val - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hval; omega
  refine ⟨fun s hs1 hs2 => ?_, fun s hs1 hs2 => ?_⟩
  · by_cases hlt_k : (c - m).val + s < k
    · have hc_s : c + (s : ZMod k) = m + (((c - m).val + s : ℕ) : ZMod k) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      have hc_eq : c = m + ((c - m).val : ZMod k) := by rw [ZMod.natCast_zmod_val]; ring
      rw [hc_s]; conv_rhs => rw [hc_eq]
      exact strictlyUnimodal_chain2_lt huni (c - m).val ((c - m).val + s) (by omega) (by omega) (by omega)
    · have hmod : c + (s : ZMod k) = m + (((c - m).val + s - k : ℕ) : ZMod k) := by
        have h1 : (c - m).val + s = ((c - m).val + s - k) + k := by omega
        have h2 : c + (s : ZMod k) = m + (((c - m).val + s : ℕ) : ZMod k) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [h2, h1]; push_cast; simp
      rw [hmod]
      have hle_e1 : (c - m).val + s - k ≤ (e1 - m).val := by omega
      have he1_eq : e1 = m + ((e1 - m).val : ZMod k) := by rw [ZMod.natCast_zmod_val]; ring
      by_cases heq : (c - m).val + s - k = (e1 - m).val
      · rw [heq, ← he1_eq]; exact hz1
      · have := strictlyUnimodal_chain1_lt huni ((c - m).val + s - k) (e1 - m).val (by omega) (by omega)
        rw [← he1_eq] at this; exact lt_trans this hz1
  · have hmod : c + (s : ZMod k) = m + (((c - m).val + s - k : ℕ) : ZMod k) := by
      have h1 : (c - m).val + s = ((c - m).val + s - k) + k := by omega
      have h2 : c + (s : ZMod k) = m + (((c - m).val + s : ℕ) : ZMod k) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [h2, h1]; push_cast; simp
    rw [hmod]
    have hge_e11 : (e1 - m).val + 1 ≤ (c - m).val + s - k := by omega
    have hlt_k' : (c - m).val + s - k < (c - m).val := by omega
    have he11_eq : e1 + 1 = m + (((e1 - m).val + 1 : ℕ) : ZMod k) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    by_cases hL : (c - m).val + s - k ≤ (M - m).val
    · by_cases heq : (e1 - m).val + 1 = (c - m).val + s - k
      · rw [← heq, ← he11_eq]; exact hz2
      · have := strictlyUnimodal_chain1_lt huni ((e1 - m).val + 1) ((c - m).val + s - k) (by omega) hL
        rw [← he11_eq] at this; exact lt_trans hz2 this
    · have := strictlyUnimodal_chain2_lt huni ((M - m).val) ((c - m).val + s - k) le_rfl (by omega) (by omega)
      have hM_eq : m + ((M - m).val : ZMod k) = M := by rw [ZMod.natCast_zmod_val]; ring
      rw [hM_eq] at this
      have hc_eq : c = m + ((c - m).val : ZMod k) := by rw [ZMod.natCast_zmod_val]; ring
      have h2 := strictlyUnimodal_chain2_lt huni ((c - m).val + s - k) (c - m).val (by omega) hlt_k' (by omega)
      rw [← hc_eq] at h2; exact h2

/-! ## Satisfiability example -/

end Minimality.Split.UnimodalSplit
