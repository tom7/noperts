module

public import Minimality.TailEVT

@[expose] public section

set_option autoImplicit false

/-!
# HT138 Part A: Tilt Form of Theorem 8.10 with Middles (`isRupert_rimTilt_withMiddles_torque`)

At an edge view `u` with rim `p : ZMod k → ℝ³`, axle end `w = p i₀ - h • u` (`h ≠ 0`), and
middles `M : Finset ℝ³`:
along a tilt `u + ε • e` (`ε > 0` small) that moves `w` (on its two tight edges `i₀`, `i₀ - 1`)
and every middle `m ∈ M` (on its tight edges `det3 ... u = 0`) strictly inside the rim,
`u + ε • e` has NO middles and `isRupert_rimTilt_torque` (`TorqueLeaves.lean`) applies directly
with `hW : ⟪Wv ..., u⟫ ≠ 0 ∨ ⟪Wv ..., e⟫ ≠ 0` (no `NoHDNRim` hypothesis).
-/

namespace Minimality.EdgeTiltMiddle

open scoped RealInnerProductSpace
open Filter Topology Minimality Minimality.H21

private lemma det3_add_right3 (a b u e : ℝ³) :
    det3 a b (u + e) = det3 a b u + det3 a b e := by
  simp [det3_expand]; ring

private lemma det3_smul_right3 (a b e : ℝ³) (ε : ℝ) :
    det3 a b (ε • e) = ε * det3 a b e := by
  simp [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

private lemma det3_sub_smul_mid (a b u : ℝ³) (c : ℝ) :
    det3 a (b - c • u) u = det3 a b u := by
  simp [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma ev_det3_pos_of_nonneg_tilt (a b u e : ℝ³)
    (h0 : 0 ≤ det3 a b u) (h1 : det3 a b u = 0 → 0 < det3 a b e) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 a b (u + ε • e) := by
  rcases lt_or_eq_of_le h0 with hpos | heq
  · have hc : ContinuousAt (fun ε : ℝ => det3 a b (u + ε • e)) 0 := by
      simp only [det3_add_right3, det3_smul_right3]
      fun_prop
    exact (hc.eventually (lt_mem_nhds (by simpa using hpos))).filter_mono nhdsWithin_le_nhds
  · have he : 0 < det3 a b e := h1 heq.symm
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [det3_add_right3, det3_smul_right3, ← heq, zero_add]
    exact mul_pos hε he

/-- **Tilt form of Theorem 8.10 with middles and axle end `w` (no `NoHDNRim`).**
Along `u + ε • e` (`ε > 0` small), `w` and every `m ∈ M` move strictly inside the rim `p`,
so `isRupert_rimTilt_torque` applies directly. -/
theorem isRupert_rimTilt_withMiddles_torque (V M : Finset ℝ³) {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (p : ZMod k → ℝ³) (i₀ : ZMod k) (w : ℝ³) (h : ℝ)
    {u e : ℝ³} (hu0 : u ≠ 0)
    (hwV : w ∈ V) (hw : w = p i₀ - h • u)
    (hpV : ∀ i, p i ∈ V)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) u)
    (hrest : ∀ v ∈ V, v ∉ M → v ≠ w → (∀ j, v ≠ p j) → ∀ i,
      0 < det3 (p (i + 1) - p i) (v - p i) u)
    (hw_tilt : ∀ i : ZMod k, i = i₀ ∨ i = i₀ - 1 → 0 < det3 (p (i + 1) - p i) (w - p i) e)
    (hm_nonneg : ∀ m ∈ M, ∀ i : ZMod k, 0 ≤ det3 (p (i + 1) - p i) (m - p i) u)
    (hm_tilt : ∀ m ∈ M, ∀ i : ZMod k,
      det3 (p (i + 1) - p i) (m - p i) u = 0 → 0 < det3 (p (i + 1) - p i) (m - p i) e)
    {a c : ZMod k}
    (hpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt p (u + ε • e) a c)
    (hz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DepthSepZ (fun i => ⟪p i, u + ε • e⟫) a c)
    (hW : ⟪Wv (p (a + 1) - p a) (p c - p a), u⟫ ≠ 0 ∨
      ⟪Wv (p (a + 1) - p a) (p c - p a), e⟫ ≠ 0) :
    IsRupert V := by
  have hcyc_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, j ≠ i → j ≠ i + 1 →
      0 < det3 (p (i + 1) - p i) (p j - p i) (u + ε • e) := by
    have h0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ (Finset.univ : Finset (ZMod k)),
        ∀ j ∈ (Finset.univ : Finset (ZMod k)), j ≠ i → j ≠ i + 1 →
          0 < det3 (p (i + 1) - p i) (p j - p i) (u + ε • e) := by
      refine (eventually_all_finset Finset.univ).2 fun i _ =>
        (eventually_all_finset Finset.univ).2 fun j _ => ?_
      by_cases hne : j ≠ i ∧ j ≠ i + 1
      · have hev := ev_det3_pos_of_nonneg_tilt (p (i + 1) - p i) (p j - p i) u e
          (hcyc i j hne.1 hne.2).le (fun hz0 => absurd hz0 (hcyc i j hne.1 hne.2).ne')
        filter_upwards [hev] with ε hε _ _
        exact hε
      · filter_upwards with ε hi1 hi2
        exact absurd ⟨hi1, hi2⟩ hne
    filter_upwards [h0] with ε hε i j h1 h2
    exact hε i (Finset.mem_univ i) j (Finset.mem_univ j) h1 h2
  have hw_nonneg : ∀ i : ZMod k, 0 ≤ det3 (p (i + 1) - p i) (w - p i) u := by
    intro i
    rw [hw, show p i₀ - h • u - p i = (p i₀ - p i) - h • u by abel, det3_sub_smul_mid]
    by_cases h1 : i₀ = i
    · subst h1; simp [det3_expand]
    by_cases h2 : i₀ = i + 1
    · subst h2; simp [det3_expand]; ring_nf; exact le_rfl
    exact (hcyc i i₀ h1 h2).le
  have hw_zero_imp : ∀ i : ZMod k, det3 (p (i + 1) - p i) (w - p i) u = 0 →
      i = i₀ ∨ i = i₀ - 1 := by
    intro i h0
    by_contra hnot
    push Not at hnot
    have h1 : i₀ ≠ i := hnot.1.symm
    have h2 : i₀ ≠ i + 1 := fun heq => hnot.2 (by linear_combination -heq)
    have hpos := hcyc i i₀ h1 h2
    rw [hw, show p i₀ - h • u - p i = (p i₀ - p i) - h • u by abel, det3_sub_smul_mid] at h0
    linarith
  have hrest_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ V, (∀ j, v ≠ p j) → ∀ i,
      0 < det3 (p (i + 1) - p i) (v - p i) (u + ε • e) := by
    have h0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ V, ∀ i ∈ (Finset.univ : Finset (ZMod k)),
        (∀ j, v ≠ p j) → 0 < det3 (p (i + 1) - p i) (v - p i) (u + ε • e) := by
      refine (eventually_all_finset V).2 fun v hv =>
        (eventually_all_finset Finset.univ).2 fun i _ => ?_
      by_cases hvp : ∀ j, v ≠ p j
      · by_cases hvM : v ∈ M
        · have hev := ev_det3_pos_of_nonneg_tilt (p (i + 1) - p i) (v - p i) u e
            (hm_nonneg v hvM i) (hm_tilt v hvM i)
          filter_upwards [hev] with ε hε _
          exact hε
        · by_cases hvw : v = w
          · subst hvw
            have hev := ev_det3_pos_of_nonneg_tilt (p (i + 1) - p i) (v - p i) u e
              (hw_nonneg i) (fun hz0 => hw_tilt i (hw_zero_imp i hz0))
            filter_upwards [hev] with ε hε _
            exact hε
          · have hev := ev_det3_pos_of_nonneg_tilt (p (i + 1) - p i) (v - p i) u e
              (hrest v hv hvM hvw hvp i).le
              (fun hz0 => absurd hz0 (hrest v hv hvM hvw hvp i).ne')
            filter_upwards [hev] with ε hε _
            exact hε
      · filter_upwards with ε hvp'
        exact absurd hvp' hvp
    filter_upwards [h0] with ε hε v hv hvp i
    exact hε v hv i (Finset.mem_univ i) hvp
  exact isRupert_rimTilt_torque V hk p hpV hu0 hpp hz hcyc_ev hrest_ev hW

end Minimality.EdgeTiltMiddle

#print axioms Minimality.EdgeTiltMiddle.isRupert_rimTilt_withMiddles_torque
