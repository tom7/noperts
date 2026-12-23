module

public import Minimality.EdgePair
public import Minimality.OctAxis
public import Minimality.Type24
public import Minimality.UniformTilt

@[expose] public section

/-!
# Type 24 near the cube corner: the cap-edge crossings and the planar quad (§17)

`FEWER-FACES-PROOFS.md` §17 and its addendum, the statements that hold at every metric (here: the
inner product of `ℝ³`, i.e. at `K`'s own metric).

* **Lemma C (Theorem 17.10, the cap-edge dichotomy).**  At the view `u = x_x − x_1` along a cap
  edge, the closing `K_1` has the rim `(1, y, R, w)`; the depth of a point with oblique
  coordinates `(X_x, X_y, X_w)` at `1` is `⟪x 1, u⟫ + X_x ‖u‖² + X_y ⟪e_y, u⟫ + X_w ⟪e_w, u⟫`.
  Along the far path, each step keeps the sign of `ΔX_x` while
  `|ΔX_y ⟪e_y, u⟫ + ΔX_w ⟪e_w, u⟫| < ‖u‖² |ΔX_x|` (`capStep_pos`, `capStep_neg`), which holds when
  both cosines at `1` are below `δ` and `δ (L_y |ΔX_y| + L_w |ΔX_w|) ≤ L_x |ΔX_x|` for every step
  (`capStep_of_cos`: `δ_x` is the largest such `δ`).  If the far path has no interior local
  minimum of `X_x` (17.9's `(H-cap)`), the depths along it rise and then fall (`exists_arch`), and
  the cycle is unimodal as soon as `1` is not a local maximum, i.e. `⟪e_y, u⟫ > 0` or
  `⟪e_w, u⟫ > 0` (`isCyclicUnimodal_of_arch`).  The frame form is `capEdge_unimodal`, the Rupert
  form (Theorem 8.9 with Theorem 7.3, the axis vertex a double over `1`) `isRupert_capEdge`.
  For type 24, with the rim data `CapRim` (`isRupert_capEdge_frame`): `isRupert_type24_E2`,
  `isRupert_type24_E6` and the dichotomy
  `isRupert_type24_capEdge` (`E_2` or `E_6` certifies `K` unless all three inner products at `1`
  are `≤ 0`).  17.9's `(H-cap)` from "3 is the middle corner" and the planar quad
  (`noInteriorMin_of_mid3`, `Type24.hcap2`, `Type24.hcap6`).
* **Lemma Q and Remark Q′ (17.4, 17.19).**  If `c = y + s (a − y) + t (b − y)` with `s, t > 0`,
  `s + t > 1` (the planar quad `(y, a, c, b)` with `c` opposite `y`), the diagonals of the 4-cycle
  `(y, a, c, b)` are never weakly depth-separated, unless all four depths are equal
  (`planarQuad_fails4`); so with distinct depths the cycle is unimodal at every view
  (`planarQuad_unimodal`), and any crossing test with this rim certifies `K`
  (`isRupert_planarQuad`, through the 4-corner wrapper `isRupert_quadView`).
* **Lemma 17.15 (Proposition 8.8 for two faces without a common vertex).**  `isRupert_of_chords`
  needs no face structure; the determinant form is `isRupert_disjointFaces`.

`Fails4` is the closed failure condition of a 4-corner rim (two interleaved pairs weakly
depth-separated); `DepthSep` (strict) implies it.

Not formalized: the geometric half of 17.9 (that `K_1`'s rim is `(1, y, R, w)` with `R ⊂ {3, 4,
5}` and `3` in the middle when `|R| = 3`; taken as hypotheses), the third cap edge, Theorem 17.12's
neighbourhoods `N_I` beyond the cap edges.
-/

namespace Minimality

open Finset
open scoped RealInnerProductSpace

/-! ### Sequences that rise and then fall -/

/-! ### Lemma C: one step of the far path -/

/-! ### Lemma C: the frame form -/

/-! ### Lemma C for type 24 -/

namespace Type24

variable {x : Fin 7 → ℝ³}

theorem oblX2_comb {v a b : Fin 7} {s t : ℝ} (h : x v = x 0 + s • (x a - x 0) + t • (x b - x 0)) :
    oblX2 x v = (1 - s - t) * oblX2 x 0 + s * oblX2 x a + t * oblX2 x b := by
  simp only [oblX2, h]
  have e : vol3 (x 0 - x 1) (x 0 + s • (x a - x 0) + t • (x b - x 0) - x 1) (x 6 - x 1) =
      (1 - s - t) * vol3 (x 0 - x 1) (x 0 - x 1) (x 6 - x 1) +
        s * vol3 (x 0 - x 1) (x a - x 1) (x 6 - x 1) +
        t * vol3 (x 0 - x 1) (x b - x 1) (x 6 - x 1) := by
    simp only [vol3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]; ring

theorem oblX6_comb {v a b : Fin 7} {s t : ℝ} (h : x v = x 0 + s • (x a - x 0) + t • (x b - x 0)) :
    oblX6 x v = (1 - s - t) * oblX6 x 0 + s * oblX6 x a + t * oblX6 x b := by
  simp only [oblX6, h]
  have e : vol3 (x 0 - x 1) (x 2 - x 1) (x 0 + s • (x a - x 0) + t • (x b - x 0) - x 1) =
      (1 - s - t) * vol3 (x 0 - x 1) (x 2 - x 1) (x 0 - x 1) +
        s * vol3 (x 0 - x 1) (x 2 - x 1) (x a - x 1) +
        t * vol3 (x 0 - x 1) (x 2 - x 1) (x b - x 1) := by
    simp only [vol3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]; ring

theorem oblX2_zero : oblX2 x 0 = 0 := by
  simp only [oblX2, vol3]; ring_nf

theorem oblX6_zero : oblX6 x 0 = 0 := by
  simp only [oblX6, vol3]; ring_nf

theorem oblX6_two : oblX6 x 2 = 0 := by
  simp only [oblX6, vol3]; ring_nf

end Type24

/-! ### Lemma Q and Remark Q′: the planar quad (17.4, 17.19) -/

/-! ### Lemma 17.15: Proposition 8.8 for two faces without a common vertex -/

end Minimality

end
