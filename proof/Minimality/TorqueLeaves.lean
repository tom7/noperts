module

public import Minimality.FaceCircle
public import Minimality.CaseC18Step4
public import Minimality.LeafB24b
import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
open scoped RealInnerProductSpace
open Filter Topology

/-! # Torque forms of the face-circle leaf, Leaf A and Leaf B

`hasInwardMotion_of_chordView_torque` (CaseC18Step4) with `M = ∅`: the no-HDN hypothesis `NoHDNRim` is
replaced by `pairTorque ≠ 0` of the single depth-separated pair, which is `⟪W, u⟫ ≠ 0` for
`W = ⟪V,E⟫ E - |E|² V` (`E` the pair edge, `V` the far corner from its start). -/

namespace Minimality
open LeafB24 FaceCircle

/-- The torque vector of a pair (edge `E`, corner `V` from the edge start): the pair torque at the
view `u` is `⟪Wv E V, u⟫ / ⟪E, u⟫`. -/
noncomputable def Wv (E V : ℝ³) : ℝ³ := ⟪V, E⟫ • E - ⟪E, E⟫ • V

private theorem inner_Wv (E V u : ℝ³) : ⟪Wv E V, u⟫ = ⟪V, E⟫ * ⟪E, u⟫ - ⟪E, E⟫ * ⟪V, u⟫ := by
  simp only [Wv, inner_sub_left, real_inner_smul_left]

/-- **Bridge**: `torque3 · ⟪E,u⟫ = ⟪W, u⟫`. -/
private theorem torque3_mul_inner {k : ℕ} (x : ZMod k → ℝ³) (u : ℝ³) (a c : ZMod k)
    (hden : ⟪x (a + 1) - x a, u⟫ ≠ 0) :
    torque3 x u a c * ⟪x (a + 1) - x a, u⟫ = ⟪Wv (x (a + 1) - x a) (x c - x a), u⟫ := by
  unfold torque3
  rw [inner_Wv]
  set E := x (a + 1) - x a
  set V := x c - x a
  have e : x c - (x a + (⟪V, u⟫ / ⟪E, u⟫) • E) = V - (⟪V, u⟫ / ⟪E, u⟫) • E := by
    simp only [V]; abel
  rw [e, inner_sub_left, real_inner_smul_left]
  field_simp

/-- A depth-separated pair has a nonconstant edge depth. -/
private theorem inner_edge_ne_of_depthSepAt {k : ℕ} [NeZero k] (hk : 3 ≤ k) {x : ZMod k → ℝ³} {u : ℝ³} {a c : ZMod k}
    (hds : DepthSepAt x u a c) : ⟪x (a + 1) - x a, u⟫ ≠ 0 := by
  obtain ⟨hn, hz⟩ := hds
  have hc1 : c + 1 ≠ c := by
    intro h
    have h1 : c + 1 - c = c - c := by rw [h]
    simp at h1
    have : Fact (1 < k) := ⟨by omega⟩
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_one, ZMod.val_zero] at h2; omega
  have hca : c ≠ a := by
    rintro rfl
    have := hn (c + 1) hc1
    rw [sub_self, show det3 (x (c + 1) - x c) 0 u = 0 by simp [det3_expand], mul_zero] at this
    exact lt_irrefl _ this
  have hca1 : c ≠ a + 1 := by
    rintro rfl
    have := hn (a + 1 + 1) hc1
    rw [show det3 (x (a + 1) - x a) (x (a + 1) - x a) u = 0 by simp only [det3_expand]; ring,
      mul_zero] at this
    exact lt_irrefl _ this
  have hv0 : (a - c).val ≠ 0 := by
    intro h; exact hca (by have := (ZMod.val_eq_zero _).1 h; exact (sub_eq_zero.1 this).symm)
  have hlt : (a - c).val + 1 < k := by
    have h1 := ZMod.val_lt (a - c)
    by_contra hge
    have : (a - c).val + 1 = k := by omega
    apply hca1
    have h2 : ((a - c).val : ZMod k) + 1 = 0 := by
      have := congrArg (fun n : ℕ => (n : ZMod k)) this
      simpa using this
    rw [ZMod.natCast_zmod_val] at h2
    linear_combination -h2
  have e1 : c + (((a - c).val : ℕ) : ZMod k) = a := by
    rw [ZMod.natCast_zmod_val]; ring
  have e2 : c + (((a - c).val + 1 : ℕ) : ZMod k) = a + 1 := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  intro h0
  have h3 : ⟪x a, u⟫ = ⟪x (a + 1), u⟫ := by
    rw [inner_sub_left] at h0; linarith
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a1 := h1 _ (Nat.pos_of_ne_zero hv0) le_rfl
    have a2 := h2 _ (Nat.lt_succ_self _) hlt
    rw [e1] at a1; rw [e2] at a2; linarith
  · have a1 := h1 _ (Nat.pos_of_ne_zero hv0) le_rfl
    have a2 := h2 _ (Nat.lt_succ_self _) hlt
    rw [e1] at a1; rw [e2] at a2; linarith

/-- **Theorem 8.10 at a rim view, torque form** (`M = ∅`): a depth-separated pair whose torque
vector `W` is not orthogonal to `u`; no horizontal-double-normal hypothesis. -/
theorem hasInwardMotion_of_rimView_depthSeparated_torque (V : Finset ℝ³) (u : ℝ³) (hu : u ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (p : ZMod k → ℝ³) (hpV : ∀ i, p i ∈ V)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) u)
    (hrest : ∀ v ∈ V, (∀ j, v ≠ p j) → ∀ i, 0 < det3 (p (i + 1) - p i) (v - p i) u)
    {a c : ZMod k} (hds : DepthSepAt p u a c)
    (hW : ⟪Wv (p (a + 1) - p a) (p c - p a), u⟫ ≠ 0) : HasInwardMotion V := by
  have hden := inner_edge_ne_of_depthSepAt hk hds
  refine hasInwardMotion_of_chordView_torque V ∅ u hu p hpV (fun i => Finset.notMem_empty _) hk hcyc
    (fun y hy _ hyp i => hrest y hy hyp i) hds ?_ (fun m hm => absurd hm (Finset.notMem_empty _))
  intro h0
  apply hW
  rw [← torque3_mul_inner p u a c hden, h0, zero_mul]

theorem ev_Wv_ne {E V u e : ℝ³} (h : ⟪Wv E V, u⟫ ≠ 0 ∨ ⟪Wv E V, e⟫ ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪Wv E V, u + ε • e⟫ ≠ 0 := by
  by_cases h0 : ⟪Wv E V, u⟫ = 0
  · have he : ⟪Wv E V, e⟫ ≠ 0 := h.resolve_left (not_not.2 h0)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [inner_add_right, real_inner_smul_right, h0, zero_add]
    exact mul_ne_zero (ne_of_gt hε) he
  · have hc : ContinuousAt (fun ε : ℝ => ⟪Wv E V, u + ε • e⟫) 0 := by fun_prop
    have := hc.eventually_ne (by simpa using h0)
    exact this.filter_mono nhdsWithin_le_nhds

/-! ### Face circle -/

namespace FaceCircle

/-! ### Type 24, Leaf A: rim `0 4 6 1 2 5` -/

end FaceCircle

end Minimality
