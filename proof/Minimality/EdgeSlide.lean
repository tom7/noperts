module
public import Minimality.SlideE
public import Minimality.Sector
public import Minimality.EdgeConf

@[expose] public section

/-!
# One realizing circle: the slide of `K_v` (`FEWER-FACES-PROOFS.md` §22.1, §22.3)

In an `EdgeConf` whose closing is realized on `F_a`'s circle (`RealB`: the middles of `F_b` lie
on `w`'s side of the chord `b v`), the views `u + t h (v − a)` (`t → 0⁺`) stay in `F_a`'s plane:
`F_a` stays edge-on with `w` and its middles over the open side `(v, a)`, and the middles of
`F_b` are hidden at first order (Lemma 22.1).  With distinct depths and `K_v` unimodal at `u`,
the set is Rupert unless the rim has a double normal in space perpendicular to `F_a`
(`NoPersistHDN`, Lemma 22.3: only class `H_a` is left).

* `EdgeConf.isRupert_slideA` (Lemma 22.3).
* `strictUnimodal_of_cyclic`, `EdgeConf.strict_of_NWS4`: unimodality forms.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

theorem strictUnimodal_of_cyclic {k : ℕ} [NeZero k] (hk : 2 ≤ k) {z : ZMod k → ℝ}
    (h : IsCyclicUnimodal z) : StrictUnimodal z :=
  ⟨fun i e => zmod_ne_add_one hk i (h.1 e), h.2⟩

/-- Eventually along `t → 0⁺`, an affine function of `t` positive at `0` stays in `(0, 1)` if
its value at `0` is. -/
theorem eventually_mem_Ioo_affine {s₀ B : ℝ} (h0 : 0 < s₀) (h1 : s₀ < 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < s₀ + t * B ∧ s₀ + t * B < 1 := by
  filter_upwards [eventually_pos_affine (A := s₀) (B := B) (Or.inl h0),
    eventually_pos_affine (A := 1 - s₀) (B := -B) (Or.inl (by linarith))] with t ht1 ht2
  exact ⟨ht1, by linarith⟩

namespace EdgeConf

variable {V : Finset ℝ³} {u v w a b c : ℝ³} {h : ℝ} {Na Nb : ℝ³} {κa κb : ℝ}
  {Ma Mb : Finset ℝ³}

end EdgeConf

end Minimality

end
