module

public import Minimality.EdgeConf
public import Minimality.Type16NF

@[expose] public section

/-!
# A vertex view with a quadrilateral and a triangle (`FEWER-FACES-PROOFS.md` §22.0, §22.9)

The setting of §22 for a vertex crossing at the limit shape (Lemmas 22.9, 22.10): the view `u`
along the line of the planes of two faces through their common vertex `v`; the face
`F_a ∋ v, a, p, q` is a quadrilateral whose vertices `v` and `a` (its far end) are opposite, so
its middles `p`, `q` lie on opposite sides of the chord `v a` (`p` above, `q` below in the
orientation of `u`); the face `F_b ∋ v, b, n` is a triangle (far end `b`, middle `n`); the
closing has the four-corner rim `v a c b` (counterclockwise at `u`, every point weakly inside).
(G1) at `u` (`G1At`, and no two points over one point, `NoParAt`) makes the rim strictly convex.
The closing is realized on `F_a`'s circle only (Lemma 22.1).

* `VtxConf`: the data.
* `VtxConf.det_a_pos`, `VtxConf.det_b_pos`, `VtxConf.det_ac_pos`, `VtxConf.det_cb_pos`: the
  screen tests of the rim.
* `VtxConf.p_coords`, `VtxConf.q_coords`, `VtxConf.n_coords`: the middles over their sides.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-- **A vertex view with a quadrilateral and a triangle, and a four-corner closing** (at the
limit shape).  The view `u` lies in the planes of the faces `F_a` (`⟪N_a, ·⟫ = κ_a` exactly at
`v, a, p, q`, below elsewhere) and `F_b` (exactly at `v, b, n`); `p` lies above and `q` below
the chord `v a` along `u`; the rim `v a c b` has every point weakly left of its sides at `u`;
no two points lie over one point (`NoParAt`); and (G1) at `u`. -/
structure VtxConf (V : Finset ℝ³) (u v a c b p q n Na Nb : ℝ³) (κa κb : ℝ) : Prop where
  hu : u ≠ 0
  hv : v ∈ V
  ha : a ∈ V
  hb : b ∈ V
  hc : c ∈ V
  hp : p ∈ V
  hq : q ∈ V
  hn : n ∈ V
  faceA : ∀ z ∈ V, (z = v ∨ z = a ∨ z = p ∨ z = q) ↔ ⟪Na, z⟫ = κa
  faceA_le : ∀ z ∈ V, ⟪Na, z⟫ ≤ κa
  faceB : ∀ z ∈ V, (z = v ∨ z = b ∨ z = n) ↔ ⟪Nb, z⟫ = κb
  faceB_le : ∀ z ∈ V, ⟪Nb, z⟫ ≤ κb
  Na_u : ⟪Na, u⟫ = 0
  Nb_u : ⟪Nb, u⟫ = 0
  nodup : [v, a, c, b, p, q, n].Nodup
  left : ∀ z ∈ V, 0 ≤ det3 (a - v) (z - v) u ∧ 0 ≤ det3 (c - a) (z - a) u ∧
    0 ≤ det3 (b - c) (z - c) u ∧ 0 ≤ det3 (v - b) (z - b) u
  par : NoParAt V u
  g1 : G1At V u {v, a, p, q} {v, b, n}
  noSeg : ∀ p' ∈ V, ∀ q' ∈ V, ∀ y ∈ V, y ≠ p' → y ≠ q' → ∀ s : ℝ, 0 < s → s < 1 →
    y ≠ p' + s • (q' - p')
  supp : ∀ z ∈ V, SuppIn u (quad v a c b) z
  hpu : ∃ s δ : ℝ, 0 < δ ∧ p = v + s • (a - v) + δ • u
  hqu : ∃ s δ : ℝ, δ < 0 ∧ q = v + s • (a - v) + δ • u

namespace VtxConf

variable {V : Finset ℝ³} {u v a c b p q n Na Nb : ℝ³} {κa κb : ℝ}

end VtxConf

end Minimality

end
