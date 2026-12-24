module

public import Minimality.ZModLemmas
public import Minimality.CaseC18Vertex
public import Minimality.CaseC20Bridge
public import Minimality.DepthSepTorque
public import Minimality.SlideDS

@[expose] public section

/-!
# Type 18: `V` on the hyperplane `ClassH`, Theorem 27.41 Step 4 (stage M6)

The summary and the open special position are in the comment at the end.

Setting.  Labels `(v, xa, m1+, m1-, xb, m2+, m2-) = (5, 3, 0, 6, 4, 1, 2)`.  On `ClassH` the
perpendicular from `xb` to the line `m1+ m1-` is horizontal at `uV`, so `F1`'s circle has a persistent
double normal.  Step 4 slides along `Δ = 014`'s circle instead: `u_η = uV + η eD`,
`eD = m1+ - xb` (the sign that shows `v`, hides `xa`).  `m2+` is `Δ`'s middle, hidden, exactly:
`m2+ = (1 - s') m1+ + s' xb - u_η`, `s' = sp - η`.  The rim of `conv(V - {m2+})` at `u_η` is
`(m1+, v, m1-, m2-, xb)` (rim `N4`, `D2p < 0`) or `(m1+, v, m1-, xb)` (rim `Nt`, `D2p > 0`).
At `η = 0` the antipodal corner `xb` and the edge `e` of the chain `m1+, v, m1-` that crosses the
level of `xb` form a depth-separated pair; by `isRupert_of_chordView_torque` it suffices that the
torque of this pair is nonzero for small `η`.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Generic part (space form of the torque) -/

/-- The torque of the parallel pair `(e, c)`, `e = [x a, x (a+1)]`, at the view `u`, in space:
`⟪x c - q, d_e⟫`, `d_e = x (a+1) - x a`, `q` the point of `e` at depth `⟪·, u⟫ = ⟪x c, u⟫`.  Invariant
under `u ↦ r u` (`r ≠ 0`). -/
noncomputable def torque3 {k : ℕ} (x : ZMod k → ℝ³) (u : ℝ³) (a c : ZMod k) : ℝ :=
  ⟪x c - (x a + (⟪x c - x a, u⟫ / ⟪x (a + 1) - x a, u⟫) • (x (a + 1) - x a)), x (a + 1) - x a⟫

/-- The screen torque of the rotated polygon is `torque3` (a rotation preserves inner products;
the vertical component of `R (x c - q)` is `⟪x c - q, u⟫ / r = 0`). -/
private theorem pairTorque_rot_eq {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) {u : ℝ³} {r : ℝ}
    (hr : 0 < r) (hRu : R.toEuclideanLin u = r • ez) {k : ℕ} (x : ZMod k → ℝ³) (a c : ZMod k)
    (hden : ⟪x (a + 1) - x a, u⟫ ≠ 0) :
    pairTorque (fun i => proj_xy (R.toEuclideanLin (x i))) (fun i => (R.toEuclideanLin (x i)) 2) a c
      = torque3 x u a c := by
  have hdepth := depth_rot hR hr.ne' hRu
  set d := x (a + 1) - x a with hd
  set t : ℝ := ⟪x c - x a, u⟫ / ⟪d, u⟫ with ht
  have htd : t * ⟪d, u⟫ = ⟪x c - x a, u⟫ := by rw [ht]; field_simp
  have hz : ((R.toEuclideanLin (x c)) 2 - (R.toEuclideanLin (x a)) 2) /
      ((R.toEuclideanLin (x (a + 1))) 2 - (R.toEuclideanLin (x a)) 2) = t := by
    simp only [hdepth]
    have : r⁻¹ * ⟪x (a + 1), u⟫ - r⁻¹ * ⟪x a, u⟫ = r⁻¹ * ⟪d, u⟫ := by
      rw [hd, inner_sub_left]; ring
    have h2 : r⁻¹ * ⟪x c, u⟫ - r⁻¹ * ⟪x a, u⟫ = r⁻¹ * ⟪x c - x a, u⟫ := by
      rw [inner_sub_left]; ring
    rw [this, h2, ht]
    field_simp
  unfold pairTorque torque3
  rw [hz]
  set w := x c - (x a + t • d) with hw
  have hproj : proj_xy (R.toEuclideanLin w) =
      proj_xy (R.toEuclideanLin (x c)) - (proj_xy (R.toEuclideanLin (x a)) +
        t • (proj_xy (R.toEuclideanLin (x (a + 1))) - proj_xy (R.toEuclideanLin (x a)))) := by
    rw [hw, hd]
    simp only [map_sub, map_add, map_smul, proj_xy_sub', proj_xy_add', proj_xy_smul']
  have hprojd : proj_xy (R.toEuclideanLin d) =
      proj_xy (R.toEuclideanLin (x (a + 1))) - proj_xy (R.toEuclideanLin (x a)) := by
    rw [hd]; simp only [map_sub, proj_xy_sub']
  rw [← hproj, ← hprojd]
  have hw2 : (R.toEuclideanLin w) 2 = 0 := by
    rw [hdepth, hw, inner_sub_left, inner_add_left, real_inner_smul_left]
    have : ⟪x c - x a, u⟫ = ⟪x c, u⟫ - ⟪x a, u⟫ := inner_sub_left _ _ _
    rw [← htd] at this
    rw [show ⟪x c, u⟫ - (⟪x a, u⟫ + t * ⟪d, u⟫) = 0 by linarith]; simp
  rw [← inner_toEuclideanLin_SO3 hR]
  have := inner_proj_xy_of_horizontal hw2 (R.toEuclideanLin d)
  exact this

/-- `DepthSepAt` (the first conjunct, `c` strictly farthest from the line of `e`) gives
`PairInterior` of the screen polygon: both neighbours of `c` have `⟪n_e, ·⟫` larger. -/
private theorem pairInterior_of_depthSepAt {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) {u : ℝ³} {r : ℝ}
    (hr : 0 < r) (hRu : R.toEuclideanLin u = r • ez) {k : ℕ} [NeZero k] (x : ZMod k → ℝ³)
    (hk : 3 ≤ k)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (x (i + 1) - x i) (x j - x i) u)
    {a c : ZMod k} (hds : DepthSepAt x u a c) :
    PairInterior (fun i => proj_xy (R.toEuclideanLin (x i))) a c := by
  classical
  obtain ⟨hn, hz⟩ := hds
  have hc1 : c + 1 ≠ c := by
    intro h
    have : Fact (1 < k) := ⟨by omega⟩
    have h1 : c + 1 - c = c - c := by rw [h]
    simp at h1
  have hc2 : c - 1 ≠ c := by
    intro h
    have : Fact (1 < k) := ⟨by omega⟩
    have h1 : c - 1 - c = c - c := by rw [h]
    simp at h1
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
  have hpos := hcyc a c hca hca1
  have key : ∀ j, j ≠ c → 0 < ⟪outNormal (proj_xy (R.toEuclideanLin (x a)))
      (proj_xy (R.toEuclideanLin (x (a + 1)))),
      proj_xy (R.toEuclideanLin (x j)) - proj_xy (R.toEuclideanLin (x c))⟫ := by
    intro j hj
    have h1 := hn j hj
    have hneg : det3 (x (a + 1) - x a) (x j - x c) u < 0 := neg_of_mul_neg_left h1 hpos.le
    rw [inner_outNormal, proj_rot_sub, proj_rot_sub]
    have e := cross2_proj_rot hR hRu (x (a + 1) - x a) (x j - x c)
    rw [← proj_rot_sub, ← proj_rot_sub] at e
    have : cross2 (proj_xy (R.toEuclideanLin (x (a + 1))) - proj_xy (R.toEuclideanLin (x a)))
        (proj_xy (R.toEuclideanLin (x j)) - proj_xy (R.toEuclideanLin (x c))) < 0 := by
      by_contra hh; push Not at hh
      nlinarith [mul_nonneg hr.le hh]
    rw [proj_rot_sub, proj_rot_sub] at this
    linarith
  exact ⟨key _ hc1, key _ hc2⟩

/-- **Proposition 8.8 at a view, depth-separated with nonzero torque** (no `pairDirs`/`NoFeet`
hypothesis: `isRupert_of_chordViewG` with the `DepthSepAt` branch and `hnd` replaced by the torque).
Proof: `exists_rotation_to_ez_pos`, `isDepthSeparatedPair_of_depthSepAt`, `pairInterior_of_depthSepAt`
(below), `pairTorque_rot_eq` (below), `isRupert_of_chords_depthSeparated_torque`; the first five
hypotheses are those of `isRupert_of_chordViewG` (~80 lines of copy). -/
theorem isRupert_of_chordView_torque (V M : Finset ℝ³) (u : ℝ³) (hu : u ≠ 0) {k : ℕ} [NeZero k]
    (x : ZMod k → ℝ³) (hxV : ∀ i, x i ∈ V) (hxM : ∀ i, x i ∉ M) (hk : 3 ≤ k)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (x (i + 1) - x i) (x j - x i) u)
    (hrest : ∀ y ∈ V, y ∉ M → (∀ j, y ≠ x j) → ∀ i, 0 < det3 (x (i + 1) - x i) (y - x i) u)
    {a c : ZMod k} (hds : DepthSepAt x u a c) (hτ : torque3 x u a c ≠ 0)
    (hM : ∀ m ∈ M, ∃ i : ZMod k, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      m = x i + s • (x (i + 1) - x i) + δ • u) : IsRupert V := by
  classical
  obtain ⟨R, hR, r, hr, hRu⟩ := exists_rotation_to_ez_pos u hu
  have hp : IsCcwPolygon (fun i => proj_xy (R.toEuclideanLin (x i))) := by
    refine ⟨hk, fun i j hi hj => ?_⟩
    simp only [proj_rot_sub]
    exact cross2_proj_rot_pos hR hr hRu (hcyc i j hi hj)
  have hdepth := depth_rot hR hr.ne' hRu
  have hin : ∀ v ∈ V, v ∉ M → (∀ i, v ≠ x i) → proj_xy (R.toEuclideanLin v) ∈
      interior (convexHull ℝ (Set.range fun i => proj_xy (R.toEuclideanLin (x i)))) := by
    intro y hy hyM hyx
    refine hp.mem_interior_of_left fun i => ?_
    simp only [proj_rot_sub]
    exact cross2_proj_rot_pos hR hr hRu (hrest y hy hyM hyx i)
  have hds' := isDepthSeparatedPair_of_depthSepAt hR hr hRu x hk hcyc hds
  have hint := pairInterior_of_depthSepAt hR hr hRu x hk hcyc hds
  have hden : ⟪x (a + 1) - x a, u⟫ ≠ 0 := by
    intro h0
    have hz := hint.depth_between hds'
    simp only [hdepth] at hz
    rw [inner_sub_left] at h0
    have e : ⟪x (a + 1), u⟫ = ⟪x a, u⟫ := by linarith
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [e] at h2 <;> linarith
  have hτ' : pairTorque (fun i => proj_xy (R.toEuclideanLin (x i)))
      (fun i => (R.toEuclideanLin (x i)) 2) a c ≠ 0 := by
    rw [pairTorque_rot_eq hR hr hRu x a c hden]; exact hτ
  exact isRupert_of_chords_depthSeparated_torque V M R hR hr hRu x hxV hxM hp hin hds' hint hτ' hM

end Minimality

/-! ### Frame form of the view theorem -/

namespace Minimality.CaseC18

open Finset Filter Minimality.CaseC09 Minimality.CaseC20
open scoped RealInnerProductSpace Topology

namespace Frame7
variable {x : Fin 7 → ℝ³} (F : Frame7 x)

end Frame7

/-! ### Type 18: the slide on `Δ`'s circle -/

section pent
variable {α : Type*} (c0 c1 c2 c3 c4 : α)
end pent

namespace Shape18
variable (S : Shape18)

/-- The slide direction on `Δ = 014`'s circle: `m1+ - xb`, in frame coordinates.  This sign shows `v`
and hides `xa`: for the edge `[m1+, v]` and the corner `m1-` the test is
`Dc (v - m1+) (m1- - m1+) eD = (hp tm + tp hm)` (> 0), and for `xa` it is `hp > 0`. -/
def eD : C3 := ⟨S.tp, -1, S.hp⟩

end Shape18

namespace Shape18
variable (S : Shape18)

end Shape18

namespace Shape18
variable (S : Shape18)

end Shape18

namespace Shape18
variable (S : Shape18)

end Shape18

namespace Frame7
variable {x : Fin 7 → ℝ³} (F : Frame7 x)

end Frame7

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

/-! The triangle rim `Nt` (`D2p > 0`): on `Δ`'s circle the rim of `conv(V - {m2+})` is the
4-cycle `(m1+, v, m1-, xb) = (0, 5, 6, 4)`; `m2-` (vertex 2) and `xa` (vertex 3) are interior. -/

end Frame18

end Minimality.CaseC18

/-!
## Summary

Paper: FEWER-FACES-PROOFS.md Theorem 27.41 Step 4 (~16932), Lemma 22.4, Theorem D.

* Generic: `torque3` (the pair's torque in space), `pairTorque_rot_eq`, `pairInterior_of_depthSepAt`,
  `eventually_torque3_ne_zero`, `isRupert_of_chordView_torque` (Proposition 8.8 at a view with a
  depth-separated pair of nonzero torque; no hypothesis on other double normals).
* `Frame7.rupert_vertex_torque`: the frame form (`rupert_vertex_or_rim` with `DepthSepAt` and the
  torque instead of robust unimodality and `NoHDNRim`), `depthSepAt_of_frame`, `torque3_frame`.
* The slide is `u_η = uV + η eD`, `eD = m1+ - xb` (it shows `v`, hides `xa`; `m2+` is hidden exactly,
  `mid_m2p_D`).  Tests: `N4D_cyc_ev`/`N4D_rest_ev` (pentagon `(m1+, v, m1-, m2-, xb)`),
  `NtD_cyc_ev`/`NtD_rest_ev` (4-cycle `(m1+, v, m1-, xb)`); at `η = 0` exactly the tests with `v` (or `xa`)
  collinear with the chord vanish, with derivative `hp tm + tp hm`, `hm tp + tm hp`, `hp`, `hm`.
* `classH_depth_trichotomy`: on `ClassH`, `(hp + hm)(dV 0 - dV 4) = hp B`, `(hp + hm)(dV 4 - dV 6) = hm B`
  with `B = A11 tp (1 - sp)(tp - tm) + g (hp + hm)(hp (1 - sp) - kp)`.  `N4D_pair`/`NtD_pair`: the pair
  (`c = xb`; `e = [m1+, v]` if `B > 0`, `e = [v, m1-]` if `B < 0`) is depth-separated at `uV` and its torque
  satisfies `torque * G(D, uV) = -a12 g hp tp kp` resp. `-a12 g hm Vp` (an identity; `ClassH` is used only
  for the depth order).  `z(m2-)` vs `z(xb)` comes from `vN4_A` and `hB`.
* `vN4_classH_rupert`, `vNt_classH_rupert`, `Vside_classH`.  The final `CaseC18Special'` and
  `Frame18.isRupert_of_not_special'` are in `CaseC18M.lean` (the section 35 versions were removed).

## The level chord

`ClassH` with `dV 0 = dV 6` (the chord `m1+ m1-` level at `uV`, hence also `xb`): there `xb` is not
strictly between `m1+` and `m1-`, `DepthSepAt` fails at `η = 0`.  For the 4-cycle rim `hA ∧ hB` exclude
it.  For the triangle rim this slide cannot remove it (the depths split at first order by
`G(·, eD)`, `G(m1- - xb, eD) = a11 tm tp - a12 (tm + tp) + a22 - g hm hp`, and `xb` need not lie between).
It is closed by Theorem LC in `CaseC18Level.lean` (`vNt_level_rupert`, a tilt along `F1`'s circle plus
`e_y`), which gives `Vside_classH_any` without the `hlev` hypothesis.
-/

end
