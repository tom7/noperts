module

public import Minimality.LeafB24b

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
open scoped RealInnerProductSpace
open Filter Topology

namespace Minimality
open LeafB24

namespace FaceCircle

theorem det3_faceCircle {n a u w : ℝ³} (ha : ⟪n, a⟫ = 0) (hu : ⟪n, u⟫ = 0) :
    det3 a w u * ⟪n, n⟫ = ⟪n, w⟫ * det3 a n u := by
  simp only [det3_expand] at *
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at *
  simp at *
  linear_combination (-(w 0 * (n 1 * u 2 - n 2 * u 1)) - w 1 * (n 2 * u 0 - n 0 * u 2) - w 2 * (n 0 * u 1 - n 1 * u 0)) * ha + (w 0 * (n 1 * a 2 - n 2 * a 1) + w 1 * (n 2 * a 0 - n 0 * a 2) + w 2 * (n 0 * a 1 - n 1 * a 0)) * hu

/-- **Far corner from the plane distance** (LEAFA 1.1, ParPairAt form). -/
theorem parPairAt_of_faceCircle {k : ℕ} [NeZero k] (hk : 3 ≤ k) {p : ZMod k → ℝ³} {u n : ℝ³}
    {a c : ZMod k} (hA : ⟪n, p (a + 1) - p a⟫ = 0) (hu : ⟪n, u⟫ = 0)
    (hD : det3 (p (a + 1) - p a) n u ≠ 0)
    (hfar : ∀ j, j ≠ c → ⟪n, p c⟫ < ⟪n, p j⟫) : ParPairAt p u a c := by
  have hn : 0 < ⟪n, n⟫ := by
    apply real_inner_self_pos.2
    rintro rfl
    apply hD; simp only [det3_expand]; simp
  have hne : a + 1 ≠ a := by
    intro h
    have : (1 : ZMod k) = 0 := by simpa using h
    have h1 := congrArg ZMod.val this
    have : Fact (1 < k) := ⟨by omega⟩
    rw [ZMod.val_one, ZMod.val_zero] at h1; omega
  have hca : c ≠ a := by
    intro h
    have h1 := hfar (a + 1) (by rw [h]; exact hne)
    rw [h] at h1
    rw [inner_sub_right] at hA
    linarith
  have hneg : ⟪n, p c - p a⟫ < 0 := by
    rw [inner_sub_right]; linarith [hfar a (Ne.symm hca)]
  intro j hj
  have hpos : 0 < ⟪n, p j - p c⟫ := by
    rw [inner_sub_right]; linarith [hfar j hj]
  have e1 := det3_faceCircle (w := p j - p c) hA hu
  have e2 := det3_faceCircle (w := p c - p a) hA hu
  set D := det3 (p (a + 1) - p a) n u
  have hD2 : 0 < D * D := mul_self_pos.2 hD
  have : det3 (p (a + 1) - p a) (p j - p c) u * det3 (p (a + 1) - p a) (p c - p a) u * (⟪n, n⟫ * ⟪n, n⟫)
      = (D * D) * (⟪n, p j - p c⟫ * ⟪n, p c - p a⟫) := by
    calc _ = (det3 (p (a + 1) - p a) (p j - p c) u * ⟪n, n⟫) * (det3 (p (a + 1) - p a) (p c - p a) u * ⟪n, n⟫) := by ring
      _ = _ := by rw [e1, e2]; ring
  have hlt : (D * D) * (⟪n, p j - p c⟫ * ⟪n, p c - p a⟫) < 0 :=
    mul_neg_of_pos_of_neg hD2 (mul_neg_of_pos_of_neg hpos hneg)
  rw [← this] at hlt
  by_contra hge
  push Not at hge
  exact absurd hlt (not_lt.2 (mul_nonneg hge (mul_self_nonneg _)))

/-! ### Persistence along the tilt `u + ε e` -/

theorem ev_parPairAt {k : ℕ} [NeZero k] {p : ZMod k → ℝ³} {u : ℝ³} (e : ℝ³) {a c : ZMod k}
    (h : ParPairAt p u a c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt p (u + ε • e) a c := by
  refine Filter.eventually_all.2 fun j => ev_imp fun hj => ?_
  have hc : ContinuousAt (fun ε : ℝ =>
      det3 (p (a + 1) - p a) (p j - p c) (u + ε • e) * det3 (p (a + 1) - p a) (p c - p a) (u + ε • e)) 0 := by
    simp only [det3_add_smul]; fun_prop
  have := hc.eventually_lt (continuousAt_const (y := (0 : ℝ))) (by simpa [det3_add_smul] using h j hj)
  exact this.filter_mono nhdsWithin_le_nhds

theorem ev_depthSepZ {k : ℕ} [NeZero k] {p : ZMod k → ℝ³} {u : ℝ³} (e : ℝ³) {a c : ZMod k}
    (h : DepthSepZ (fun i => ⟪p i, u⟫) a c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), DepthSepZ (fun i => ⟪p i, u + ε • e⟫) a c := by
  unfold DepthSepZ at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := (Filter.eventually_all_finset (Finset.range k)).2 fun s _ =>
      (ev_imp fun h3 => ev_imp fun h4 => ev_inner_lt (a := p c) (b := p (c + s)) (u := u) e (Or.inl (h1 s h3 h4))).and
        (ev_imp fun h3 => ev_imp fun h4 => ev_inner_lt (a := p (c + s)) (b := p c) (u := u) e (Or.inl (h2 s h3 h4)))
    filter_upwards [this] with ε hε
    left
    exact ⟨fun s hs1 hs2 => (hε s (Finset.mem_range.2 (lt_of_le_of_lt hs2 (ZMod.val_lt _)))).1 hs1 hs2,
      fun s hs1 hs2 => (hε s (Finset.mem_range.2 hs2)).2 hs1 hs2⟩
  · have := (Filter.eventually_all_finset (Finset.range k)).2 fun s _ =>
      (ev_imp fun h3 => ev_imp fun h4 => ev_inner_lt (a := p (c + s)) (b := p c) (u := u) e (Or.inl (h1 s h3 h4))).and
        (ev_imp fun h3 => ev_imp fun h4 => ev_inner_lt (a := p c) (b := p (c + s)) (u := u) e (Or.inl (h2 s h3 h4)))
    filter_upwards [this] with ε hε
    right
    exact ⟨fun s hs1 hs2 => (hε s (Finset.mem_range.2 (lt_of_le_of_lt hs2 (ZMod.val_lt _)))).1 hs1 hs2,
      fun s hs1 hs2 => (hε s (Finset.mem_range.2 hs2)).2 hs1 hs2⟩

/-- **Theorem 8.10 at a small tilt of an edge-on view** (face-circle lemma; LEAFA 1.4), eventual form:
the chain `hz` only has to hold eventually along the tilt (lex ties). -/
theorem isRupert_faceCircle_ev (V : Finset ℝ³) {k : ℕ} [NeZero k] (hk : 3 ≤ k) (p : ZMod k → ℝ³)
    (hpV : ∀ i, p i ∈ V) {u e n : ℝ³} (hu0 : u ≠ 0) (hu : ⟪n, u⟫ = 0) {a c : ZMod k}
    (hA : ⟪n, p (a + 1) - p a⟫ = 0) (hD : det3 (p (a + 1) - p a) n u ≠ 0)
    (hfar : ∀ j, j ≠ c → ⟪n, p c⟫ < ⟪n, p j⟫)
    (hz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DepthSepZ (fun i => ⟪p i, u + ε • e⟫) a c)
    (hcyc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, j ≠ i → j ≠ i + 1 →
      0 < det3 (p (i + 1) - p i) (p j - p i) (u + ε • e))
    (hrest : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ V, (∀ j, v ≠ p j) → ∀ i,
      0 < det3 (p (i + 1) - p i) (v - p i) (u + ε • e))
    (hnd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), NoHDNRim p (u + ε • e)) : IsRupert V := by
  have hpp := ev_parPairAt (a := a) (c := c) e (parPairAt_of_faceCircle hk hA hu hD hfar)
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u + ε • e ≠ 0 := by
    have hc : ContinuousAt (fun ε : ℝ => u + ε • e) 0 := by fun_prop
    exact (ContinuousAt.eventually_ne hc (by simpa using hu0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, h0, h1, h2, h3, h4, h5⟩ := (hne.and (hpp.and (hz.and (hcyc.and (hrest.and hnd))))).exists
  exact isRupert_of_rimView_depthSeparated_rim V _ h0 hk p hpV h3 h4 (depthSepAt_of h1 h2) h5

/-- **Theorem 8.10 at a small tilt of an edge-on view**, strict chain at `u`. -/
theorem isRupert_faceCircle (V : Finset ℝ³) {k : ℕ} [NeZero k] (hk : 3 ≤ k) (p : ZMod k → ℝ³)
    (hpV : ∀ i, p i ∈ V) {u e n : ℝ³} (hu0 : u ≠ 0) (hu : ⟪n, u⟫ = 0) {a c : ZMod k}
    (hA : ⟪n, p (a + 1) - p a⟫ = 0) (hD : det3 (p (a + 1) - p a) n u ≠ 0)
    (hfar : ∀ j, j ≠ c → ⟪n, p c⟫ < ⟪n, p j⟫)
    (hz : DepthSepZ (fun i => ⟪p i, u⟫) a c)
    (hcyc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, j ≠ i → j ≠ i + 1 →
      0 < det3 (p (i + 1) - p i) (p j - p i) (u + ε • e))
    (hrest : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ V, (∀ j, v ≠ p j) → ∀ i,
      0 < det3 (p (i + 1) - p i) (v - p i) (u + ε • e))
    (hnd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), NoHDNRim p (u + ε • e)) : IsRupert V :=
  isRupert_faceCircle_ev V hk p hpV hu0 hu hA hD hfar (ev_depthSepZ e hz) hcyc hrest hnd

/-! ### Type 24, Leaf A: rim `0 4 6 1 2 5` -/

/-- The rim `0 4 6 1 2 5`. -/
def rimA : ZMod 6 → Fin 7 := ![0, 4, 6, 1, 2, 5]

end FaceCircle
end Minimality
