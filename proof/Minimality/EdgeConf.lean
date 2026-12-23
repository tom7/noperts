module

public import Minimality.SlideE
public import Minimality.Sector

@[expose] public section

/-!
# An edge view with two faces and a four-corner closing (`FEWER-FACES-PROOFS.md` §22.0–22.2)

The setting of §22 for an edge crossing at the limit shape: the view `u` along the axle
(`w = v + h u`), the faces `F_a ∋ v, w, a` and `F_b ∋ v, w, b` (facets, with their other vertices
`M_a`, `M_b`: the *middles*), and the closing `K_v` with the four-corner rim `v a c b`
(counterclockwise at `u`, every point weakly inside).  At the limit the rim is only weakly
convex; (G1) at `u` (`G1At`: every point over a support line lies on a face with the line's
ends, and only the axle is seen end-on, `ParOnly`) makes it strictly convex.

* `G1At`, `EdgeConf`: the data.
* `EdgeConf.det_a`, `EdgeConf.det_b`: the screen tests along the sides on the faces are
  multiples of the face functionals, so a point is over the side `v a` (`b v`) iff it lies on
  `F_a` (`F_b`).
* `EdgeConf.mid_coords`: a middle of `F_a` is `v + s (a − v) + δ u` with `0 < s < 1`.
* `EdgeConf.strict`: the eight tests of the rim are strict.
* `EdgeConf.isRupert_twoCircle` (**Proposition 22.2** for this closing): if the closing is
  realized on both circles (the middles of each face lie on the side of `w` of the chord), a
  robustly unimodal `K_v` makes the set Rupert, whatever its horizontal double normals.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-- **(G1) at the view `u` with two faces `SA`, `SB`** (point sets): every point of `V` over a
support line `pq` of the shadow, other than `p` and `q`, lies with `p` and `q` on one of the
faces. -/
def G1At (V : Finset ℝ³) (u : ℝ³) (SA SB : Finset ℝ³) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V, ∀ y ∈ V, cross (q - p) u ≠ 0 → (∀ z ∈ V, 0 ≤ det3 (q - p) (z - p) u) →
    det3 (q - p) (y - p) u = 0 → y ≠ p → y ≠ q →
      (p ∈ SA ∧ q ∈ SA ∧ y ∈ SA) ∨ (p ∈ SB ∧ q ∈ SB ∧ y ∈ SB)

/-- **An edge view with two faces and a four-corner closing** (at the limit shape).  The view
`u` is along the axle `w = v + h u`; the faces `F_a` (`⟪N_a, ·⟫ = κ_a` exactly at `v, w, a` and
the middles `M_a`, below elsewhere) and `F_b`; the rim `v a c b` with every point weakly left of
its sides at `u`; only the axle seen end-on (`ParOnly`); and (G1) at `u`. -/
structure EdgeConf (V : Finset ℝ³) (u v w a b c : ℝ³) (h : ℝ) (Na Nb : ℝ³) (κa κb : ℝ)
    (Ma Mb : Finset ℝ³) : Prop where
  hu : u ≠ 0
  hh : h ≠ 0
  hw : w = v + h • u
  hv : v ∈ V
  hwV : w ∈ V
  ha : a ∈ V
  hb : b ∈ V
  hc : c ∈ V
  hMa : Ma ⊆ V
  hMb : Mb ⊆ V
  faceA : ∀ z ∈ V, (z = v ∨ z = w ∨ z = a ∨ z ∈ Ma) ↔ ⟪Na, z⟫ = κa
  faceA_le : ∀ z ∈ V, ⟪Na, z⟫ ≤ κa
  faceB : ∀ z ∈ V, (z = v ∨ z = w ∨ z = b ∨ z ∈ Mb) ↔ ⟪Nb, z⟫ = κb
  faceB_le : ∀ z ∈ V, ⟪Nb, z⟫ ≤ κb
  hbA : b ≠ v ∧ b ≠ w ∧ b ≠ a ∧ b ∉ Ma
  hcA : c ≠ v ∧ c ≠ w ∧ c ≠ a ∧ c ∉ Ma
  haB : a ≠ v ∧ a ≠ w ∧ a ∉ Mb
  hcB : c ≠ b ∧ c ∉ Mb
  hMa' : ∀ m ∈ Ma, m ≠ v ∧ m ≠ w ∧ m ≠ a
  hMb' : ∀ m ∈ Mb, m ≠ v ∧ m ≠ w ∧ m ≠ b
  left : ∀ z ∈ V, 0 ≤ det3 (a - v) (z - v) u ∧ 0 ≤ det3 (c - a) (z - a) u ∧
    0 ≤ det3 (b - c) (z - c) u ∧ 0 ≤ det3 (v - b) (z - b) u
  par : ParOnly V u v w
  g1 : G1At V u (insert v (insert w (insert a Ma))) (insert v (insert w (insert b Mb)))
  noSeg : ∀ p ∈ V, ∀ q ∈ V, ∀ y ∈ V, y ≠ p → y ≠ q → ∀ s : ℝ, 0 < s → s < 1 →
    y ≠ p + s • (q - p)
  supp : ∀ z ∈ V, SuppIn u (quad v a c b) z

namespace EdgeConf

variable {V : Finset ℝ³} {u v w a b c : ℝ³} {h : ℝ} {Na Nb : ℝ³} {κa κb : ℝ}
  {Ma Mb : Finset ℝ³}

/-! ### Symmetries: the mirror (exchange the faces) and the swap (exchange the axle ends) -/

end EdgeConf

end Minimality

end
