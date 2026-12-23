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

/-! ### Type 24, Leaf A: rim `0 4 6 1 2 5` -/

end FaceCircle
end Minimality
