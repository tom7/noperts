module

public import MinimalityExtra.PentagonAlongAnApexEdge
public import MinimalityExtra.HeightsInAFacePlane
public import MinimalityExtra.FourWalls
public import MinimalityExtra.LeverPentagon
public import MinimalityExtra.TwoWalls
public import MinimalityExtra.PentagonOutline
public import MinimalityExtra.PentagonalBipyramid.Statements2

/-!
# A bipyramid over a pentagon with a stopped wall

Proof of `BipyramidRingRowsFromTheApices`, `BipyramidStoppedWallRow` and `BipyramidWithAStoppedWallLocally`.

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`.

- `Ring`: the ten faces and the three equations with nine numbers. `Ring.pos`: what the faces say about the numbers.
- `outline_of`: an outline from the visible and hidden face at each edge. `exists_view`: a view with strict signs next to a view.
- `ring_rows`, `row_apices`: two rows in every view of the closed ring cone, for `k > J m`.
- `Label`, `heights`: the numbers of the faces at the edge `01`; the heights along the edge `36`, and the two rows of the view along `01`.
- `face_values`, `wall`: the stopped wall. If `b s₀ = H + m`, the row of the wall is a hypothesis (`eqrow`), as it comes from another view.
- `Margin`, `last`, `solid_of_rows`, `solid`: the inequality in two variables and the theorem for one solid.
- `exX`, `ex_isLocallyRupert`: an example that satisfies all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace StoppedWall

open Minimality.TricappedViews (on off off')
open PlaneThroughTwoEdges (Bip)
open EdgeViewOfABipyramid (adjoint_inner)
open AnglesOfABipyramid (bip_of)
open PentagonAlongAnApexEdge (support independent)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 : ℝ}

/-- The ten faces and the three equations. -/
structure Ring (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k : ℝ) : Prop where
  a0 : IsOuterNormal x {0, 1, 5} (U 0)
  a1 : IsOuterNormal x {1, 2, 5} (U 1)
  a2 : IsOuterNormal x {2, 3, 5} (U 2)
  a3 : IsOuterNormal x {3, 4, 5} (U 3)
  a4 : IsOuterNormal x {0, 4, 5} (U 4)
  b0 : IsOuterNormal x {0, 1, 6} (V 0)
  b1 : IsOuterNormal x {1, 2, 6} (V 1)
  b2 : IsOuterNormal x {2, 3, 6} (V 2)
  b3 : IsOuterNormal x {3, 4, 6} (V 3)
  b4 : IsOuterNormal x {0, 4, 6} (V 4)
  hm : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3)
  hA : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3)
  hB : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3)
  c0 : 0 < c
  d0 : 0 < d
  iJ : i < J
  J1 : J < 1

theorem Ring.ev (W : Ring x U V a b m i d f J c k) (n : ℝ³) :
    ⟪n, x 5 - x 3⟫ = a * ⟪n, x 2 - x 3⟫ + b * ⟪n, x 4 - x 3⟫ - m * ⟪n, x 6 - x 3⟫ ∧
      ⟪n, x 0 - x 3⟫ = J * ⟪n, x 5 - x 3⟫ + c * ⟪n, x 4 - x 3⟫ + k * ⟪n, x 6 - x 3⟫ ∧ ⟪n, x 1 - x 3⟫ = i * ⟪n, x 5 - x 3⟫ - d * ⟪n, x 4 - x 3⟫ + f * ⟪n, x 6 - x 3⟫ := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [W.hm]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  · conv_lhs => rw [W.hA]
    simp only [inner_add_right, real_inner_smul_right]
  · conv_lhs => rw [W.hB]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]

theorem Ring.map (W : Ring x U V a b m i d f J c k) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Ring (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) a b m i d f J c k := by
  have n : ∀ {t n}, IsOuterNormal x t n → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) n) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  exact
    { a0 := n W.a0, a1 := n W.a1, a2 := n W.a2, a3 := n W.a3, a4 := n W.a4, b0 := n W.b0, b1 := n W.b1, b2 := n W.b2, b3 := n W.b3, b4 := n W.b4
      hm := by simp only [← map_sub, ← map_smul, ← map_add]; rw [← W.hm]
      hA := by simp only [← map_sub, ← map_smul, ← map_add]; rw [← W.hA]
      hB := by simp only [← map_sub, ← map_smul, ← map_add]; rw [← W.hB]
      c0 := W.c0, d0 := W.d0, iJ := W.iJ, J1 := W.J1 }

/-- What the faces say about the numbers, and the independence of `p`, `e`, `g`. -/
theorem Ring.pos (W : Ring x U V a b m i d f J c k) :
    0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < k ∧ 0 < i ∧ d < i * b ∧ 0 < b * f - d * m ∧ det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := by
  have d0 := W.d0
  have ev := W.ev
  have V3p : ⟪V 3, x 5 - x 3⟫ < 0 := off W.b3 5 3
  have V3e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
  have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  have V3C : ⟪V 3, x 2 - x 3⟫ < 0 := off W.b3 2 3
  have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
  have U3e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
  have U3g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
  have U3C : ⟪U 3, x 2 - x 3⟫ < 0 := off W.a3 2 3
  have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
  have U2C : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
  have U2e : ⟪U 2, x 4 - x 3⟫ < 0 := off W.a2 4 3
  have U2g : ⟪U 2, x 6 - x 3⟫ < 0 := off W.a2 6 3
  have U2m : b * ⟪U 2, x 4 - x 3⟫ = m * ⟪U 2, x 6 - x 3⟫ := by
    have e := (ev (U 2)).1
    rw [U2p, U2C] at e; linarith
  have a0 : 0 < a := by
    have e := (ev (V 3)).1
    rw [V3e, V3g] at e
    exact pos_of_mul_neg_left (b := ⟪V 3, x 2 - x 3⟫) (by linarith) V3C.le
  have m0 : 0 < m := by
    have e := (ev (U 3)).1
    rw [U3p, U3e] at e
    refine pos_of_mul_neg_left (b := ⟪U 3, x 6 - x 3⟫) ?_ U3g.le
    linarith [mul_neg_of_pos_of_neg a0 U3C]
  have b0 : 0 < b := pos_of_mul_neg_left (b := ⟪U 2, x 4 - x 3⟫) (U2m ▸ mul_neg_of_pos_of_neg m0 U2g) U2e.le
  have k0 : 0 < k := by
    have e := (ev (U 3)).2.1
    rw [U3p, U3e] at e
    have h1 : ⟪U 3, x 0 - x 3⟫ < 0 := off W.a3 0 3
    exact pos_of_mul_neg_left (b := ⟪U 3, x 6 - x 3⟫) (by linarith) U3g.le
  have L0 : 0 < b * f - d * m := by
    have e := (ev (U 2)).2.2
    rw [U2p] at e
    have h1 : ⟪U 2, x 1 - x 3⟫ < 0 := off W.a2 1 3
    have e' : (b * f - d * m) * ⟪U 2, x 6 - x 3⟫ = b * ⟪U 2, x 1 - x 3⟫ := by linear_combination -b * e + d * U2m
    exact pos_of_mul_neg_left (b := ⟪U 2, x 6 - x 3⟫) (e' ▸ mul_neg_of_pos_of_neg b0 h1) U2g.le
  have di : d < i * b := by
    have V2g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
    have V2e : ⟪V 2, x 4 - x 3⟫ < 0 := off W.b2 4 3
    have V2C : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
    have V2p : ⟪V 2, x 5 - x 3⟫ = b * ⟪V 2, x 4 - x 3⟫ := by
      have e := (ev (V 2)).1
      rw [V2C, V2g] at e; linarith
    have h1 : ⟪V 2, x 1 - x 3⟫ < 0 := off W.b2 1 3
    rw [(ev (V 2)).2.2, V2p, V2g] at h1
    have h2 : (i * b - d) * ⟪V 2, x 4 - x 3⟫ < 0 := by linarith
    exact sub_pos.1 (pos_of_mul_neg_left h2 V2e.le)
  have i0 : 0 < i := pos_of_mul_pos_left (d0.trans di) b0.le
  have Δ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 :=
    independent (n1 := V 3) (n2 := U 2) (n3 := U 3) V3p.ne V3e V3g U2p U2e.ne U3p U3e U3g.ne
  exact ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩

/-- The ten faces in one list: `U 0 … U 4`, `V 0 … V 4`. -/
def ringFaces : Fin 10 → Finset (Fin 7) := ![{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}]

/-- An outline, from a visible and a hidden face at each of its edges. -/
theorem outline_of (W : Ring x U V a b m i d f J c k) {u : ℝ³} (u0 : u ≠ 0) {l : ℕ} (r : Fin (l + 1) → Fin 7) (vis hid : Fin (l + 1) → Fin 10)
    (hv : ∀ j, 0 < ⟪![U 0, U 1, U 2, U 3, U 4, V 0, V 1, V 2, V 3, V 4] (vis j), u⟫) (hh : ∀ j, ⟪![U 0, U 1, U 2, U 3, U 4, V 0, V 1, V 2, V 3, V 4] (hid j), u⟫ < 0)
    (comb : ∀ q, r q ∈ ringFaces (vis q) ∧ r q ∈ ringFaces (hid q) ∧ r (q + 1) ∈ ringFaces (vis q) ∧ r (q + 1) ∈ ringFaces (hid q) ∧ ∀ j, j ≠ r q → j ≠ r (q + 1) → j ∉ ringFaces (vis q) ∨ j ∉ ringFaces (hid q)) :
    HasOutline x u r := by
  have hn : ∀ t, IsOuterNormal x (ringFaces t) (![U 0, U 1, U 2, U 3, U 4, V 0, V 1, V 2, V 3, V 4] t) := by
    intro t
    fin_cases t
    exacts [W.a0, W.a1, W.a2, W.a3, W.a4, W.b0, W.b1, W.b2, W.b3, W.b4]
  refine ⟨u0, fun q => ?_⟩
  obtain ⟨m1, m2, m3, m4, hj⟩ := comb q
  have v := hv q
  have h := hh q
  have h1 := hn (vis q)
  have h2 := hn (hid q)
  generalize (![U 0, U 1, U 2, U 3, U 4, V 0, V 1, V 2, V 3, V 4] : Fin 10 → ℝ³) (vis q) = n1 at v h1
  generalize (![U 0, U 1, U 2, U 3, U 4, V 0, V 1, V 2, V 3, V 4] : Fin 10 → ℝ³) (hid q) = n2 at h h2
  refine ⟨(-⟪n2, u⟫) • n1 + ⟪n1, u⟫ • n2, ?_, ?_, fun j j1 j2 => support h1 h2 (neg_pos.2 h).le v.le _ _ m1 m2 ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, on h1 _ _ m3 m1, on h2 _ _ m4 m2, mul_zero, mul_zero, add_zero]
  · exact (hj j j1 j2).imp (fun e => ⟨neg_pos.2 h, e⟩) fun e => ⟨v, e⟩

/-- Next to the view `u` there is a view in which all the products are positive, if each of them is positive at `u`, or zero at `u` and positive in the direction `v`. -/
theorem exists_view {N : ℕ} (y : Fin N → ℝ³) (u v : ℝ³) (hu : ∀ j, 0 < ⟪y j, u⟫ ∨ ⟪y j, u⟫ = 0 ∧ 0 < ⟪y j, v⟫) {O : Set ℝ³} (oO : IsOpen O) (uO : u ∈ O) : ∃ w ∈ O, ∀ j, 0 < ⟪y j, w⟫ := by
  have h : u ∈ closure {w | ∀ j, 0 < ⟪y j, w⟫} := TwoWalls.near y u v hu fun w hw => hw
  exact mem_closure_iff.1 h O oO uO

set_option maxHeartbeats 1000000

/-- The faces at `6` are visible in the view from `5` to `1`. -/
theorem apices_v (W : Ring x U V a b m i d f J c k) (fd : (1 - i) * (1 - c - k) < J * (f - d)) (n : Fin 5) : 0 < ⟪V n, x 1 - x 5⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have d0 := W.d0
  have i1 : i < 1 := W.iJ.trans W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have ev := W.ev
  have split : ∀ n : ℝ³, ⟪n, x 1 - x 5⟫ = ⟪n, x 1 - x 3⟫ - ⟪n, x 5 - x 3⟫ := fun n => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have V0p : 0 < ⟪V 0, x 1 - x 5⟫ := by
    have : ⟪V 0, x 5 - x 1⟫ < 0 := off W.b0 5 1
    rw [← neg_sub, inner_neg_right] at this; linarith
  have V1p : 0 < ⟪V 1, x 1 - x 5⟫ := by
    have : ⟪V 1, x 5 - x 1⟫ < 0 := off W.b1 5 1
    rw [← neg_sub, inner_neg_right] at this; linarith
  have V2p : 0 < ⟪V 2, x 1 - x 5⟫ := by
    have V2g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
    have V2e : ⟪V 2, x 4 - x 3⟫ < 0 := off W.b2 4 3
    have V2C : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
    have e5 : ⟪V 2, x 5 - x 3⟫ = b * ⟪V 2, x 4 - x 3⟫ := by
      have e := (ev (V 2)).1
      rw [V2C, V2g] at e; linarith
    rw [split, (ev (V 2)).2.2, e5, V2g]
    have h1 := mul_neg_of_pos_of_neg (add_pos (mul_pos b0 (sub_pos.2 i1)) d0) V2e
    linarith
  have V3p : 0 < ⟪V 3, x 1 - x 5⟫ := by
    have V3e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
    have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
    have V3p : ⟪V 3, x 5 - x 3⟫ < 0 := off W.b3 5 3
    rw [split, (ev (V 3)).2.2, V3e, V3g]
    have h1 := mul_neg_of_pos_of_neg (sub_pos.2 i1) V3p
    linarith
  have V4p : 0 < ⟪V 4, x 1 - x 5⟫ := by
    obtain ⟨q, hq⟩ : ∃ y, y = ⟪V 4, x 6 - x 3⟫ := ⟨_, rfl⟩
    have q0 : 0 < q := hq ▸ off' W.b4 6 3
    have eE : ⟪V 4, x 4 - x 3⟫ = q := by
      have := on W.b4 4 6
      rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
    have eA' : ⟪V 4, x 0 - x 3⟫ = q := by
      have := on W.b4 0 6
      rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
    have e2 := (ev (V 4)).2.1
    rw [eA', eE, ← hq] at e2
    rw [split, (ev (V 4)).2.2, eE, ← hq]
    have key : J * ((i - 1) * ⟪V 4, x 5 - x 3⟫ - d * q + f * q) = (J * (f - d) - (1 - i) * (1 - c - k)) * q := by
      linear_combination (1 - i) * e2
    have h1 := mul_pos (sub_pos.2 fd) q0
    have h2 : 0 < (i - 1) * ⟪V 4, x 5 - x 3⟫ - d * q + f * q := pos_of_mul_pos_right (key ▸ h1) J0.le
    linarith
  fin_cases n
  exacts [V0p, V1p, V2p, V3p, V4p]

/-! ### The rows of the ring `0 1 2 3 4` -/

/-- **Two rows in every view of the closed ring cone.** Suppose that `k > J m`. In every view in which no face at `5` is visible and no face at `6` is hidden, weakly, `3` is at least as high as `2`, and
`1` is at least as high as `0`. No inequality between lengths or angles is used.
Why: The corners `1 … 4`, `0` of the ring satisfy `x 1 + a γ x 2 + λ x 4 = α x 0 + (1 + a γ + λ - α) x 3` with `α = (f - i m) / (k - J m) > 1`, so `PentagonalOutlineInequalities` applies. The view from `5` to `1` is in the cone. -/
theorem ring_rows (W : Ring x U V a b m i d f J c k) (La : 0 < (1 - J) * f - (1 - i) * k) (km : J * m < k) (Jc : 1 ≤ J + c) (bJ : 1 ≤ b * J + c) (fd : (1 - i) * (1 - c - k) < J * (f - d))
    (hL : ¬ IsLocallyRupert (univ.image x)) {w : ℝ³} (hU : ∀ n, ⟪U n, w⟫ ≤ 0) (hV : ∀ n, 0 ≤ ⟪V n, w⟫) : (0 ≤ ⟪w, x 3 - x 2⟫ ∧ 0 ≤ ⟪w, x 1 - x 0⟫) := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have i1 : i < 1 := iJ.trans J1
  have J0 : 0 < J := i0.trans iJ
  have ev := W.ev
  obtain ⟨σ, hσ⟩ : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
  -- `f > k` and `J f > i k`
  have fk : k < f := by
    refine lt_of_mul_lt_mul_left (a := 1 - J) ?_ (sub_pos.2 J1).le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) k0.le) (sub_pos.1 La)
  have hg : i * k < J * f := (mul_lt_mul_of_pos_left fk i0).trans_le (mul_le_mul_of_nonneg_right iJ.le (k0.trans fk).le)
  have al : 0 < (f - i * m) - (k - J * m) := by linarith [mul_pos (sub_pos.2 iJ) m0]
  obtain ⟨al', hal⟩ : ∃ z : ℝ, z = (f - i * m) / (k - J * m) := ⟨_, rfl⟩
  have km0 : 0 < k - J * m := sub_pos.2 km
  have al1 : 1 < al' := by rw [hal, one_lt_div km0]; linarith
  have al0 : 0 < al' := one_pos.trans al1
  have eal : al' * (k - J * m) = f - i * m := by rw [hal, div_mul_cancel₀ _ km0.ne']
  obtain ⟨ga, hga⟩ : ∃ z : ℝ, z = al' * J - i := ⟨_, rfl⟩
  have ga0 : 0 < ga := by
    refine pos_of_mul_pos_left (b := k - J * m) ?_ km0.le
    have e : ga * (k - J * m) = J * f - i * k := by rw [hga]; linear_combination J * eal
    rw [e]; exact sub_pos.2 hg
  obtain ⟨de, hde⟩ : ∃ z : ℝ, z = al' * c + d + b * ga := ⟨_, rfl⟩
  have de0 : 0 < de := hde ▸ add_pos (add_pos (mul_pos al0 c0) d0) (mul_pos b0 ga0)
  have κ : 0 < 1 + de - al' := by
    have h1 : 0 ≤ b * J + c - 1 := by linarith
    have h2 : i ≤ al' * J := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 h1
    have h4 : J * (i * b) - i * (1 - c) ≤ J * (al' * (b * J + c - 1)) := by
      have h7 : J * (i * (b * J + c - 1)) ≤ J * (J * (al' * (b * J + c - 1))) := by
        refine (mul_le_mul_of_nonneg_left h3 J0.le).trans_eq ?_; ring
      have h8 := le_of_mul_le_mul_left h7 J0
      linear_combination h8
    have h5 : 0 < J * (1 + d) - i * (1 - c) := by
      have h6 : i * (1 - c) ≤ i * J := mul_le_mul_of_nonneg_left (by linarith) i0.le
      have h7 := mul_lt_mul_of_pos_right (iJ.trans J1) J0
      linarith [mul_pos J0 d0]
    have e : J * (1 + de - al') = J * (1 + d) - J * (i * b) + J * (al' * (b * J + c - 1)) := by rw [hde, hga]; ring
    exact pos_of_mul_pos_right (a := J) (by linarith) J0.le
  have eC : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
    rw [eq_inv_smul_iff₀ a0.ne']
    conv_rhs => rw [W.hm]
    module
  have rel0 : (x 1 - x 3) + (a * ga) • (x 2 - x 3) + de • (x 4 - x 3) = al' • (x 0 - x 3) := by
    have ek : al' * k = f + m * ga := by rw [hga]; linear_combination eal
    rw [eC, W.hA, W.hB, hde]
    have a1 := a0.ne'
    generalize x 5 - x 3 = p
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    match_scalars
    · field_simp; rw [hga]; ring
    · field_simp; ring
    · field_simp; linear_combination -ek
  have eA : x 0 - x 3 = al'⁻¹ • ((x 1 - x 3) + (a * ga) • (x 2 - x 3) + de • (x 4 - x 3)) := by rw [rel0, inv_smul_smul₀ al0.ne']
  have rel : ((1 + a * ga + de - al') / de) • x (![1, 2, 3, 4, 0] 2) + (al' / de) • x (![1, 2, 3, 4, 0] 4) =
      (1 / de) • x (![1, 2, 3, 4, 0] 0) + (a * ga / de) • x (![1, 2, 3, 4, 0] 1) + x (![1, 2, 3, 4, 0] 3) := by
    change ((1 + a * ga + de - al') / de) • x 3 + (al' / de) • x 0 = (1 / de) • x 1 + (a * ga / de) • x 2 + x 4
    have e0 : x 0 = x 3 + (x 0 - x 3) := by abel
    have e1 : x 1 = x 3 + (x 1 - x 3) := by abel
    have e2 : x 2 = x 3 + (x 2 - x 3) := by abel
    have e4 : x 4 = x 3 + (x 4 - x 3) := by abel
    conv_lhs => rw [e0, eA]
    conv_rhs => rw [e1, e2, e4]
    have l1 := de0.ne'
    have m1 := al0.ne'
    match_scalars <;> field_simp
    ring
  have P := pentagonalOutlineInequalities 7 x ![1, 2, 3, 4, 0] (1 / de) (a * ga / de) ((1 + a * ga + de - al') / de) (al' / de)
    (by decide) (div_nonneg zero_le_one de0.le) (div_nonneg (mul_pos a0 ga0).le de0.le) (by field_simp; ring) rel hL
  have κ1 : al' / de - 1 / de ≤ 1 := by rw [← sub_div, div_le_one de0]; linarith
  have κ0 : 0 ≤ al' / de - 1 / de := by rw [← sub_div]; exact div_nonneg (by linarith) de0.le
  obtain ⟨O, hO⟩ : ∃ O : Set ℝ³, O = {u | HasOutline x u ![1, 2, 3, 4, 0] ∧ ∃ y ∈ segment ℝ (x 1) (x 4), ∃ z ∈ segment ℝ (x 2) (x 0), ∃ t : ℝ, 0 < t ∧ y - z = t • u} := ⟨_, rfl⟩
  obtain ⟨Δ0, hΔ⟩ : ∃ z, z = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ³ → ℝ, F = fun v => det3 (x 2 - x 1) (x 3 - x 1) v * Δ0 := ⟨_, rfl⟩
  have Flin : ∀ (s t : ℝ) (v v' : ℝ³), F (s • v + t • v') = s * F v + t * F v' := fun s t v v' => by
    simp only [hF, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e21 : x 2 - x 1 = (x 2 - x 3) - (x 1 - x 3) := by abel
  have e31 : x 3 - x 1 = -(x 1 - x 3) := by abel
  have e41 : x 4 - x 1 = (x 4 - x 3) - (x 1 - x 3) := by abel
  have e01 : x 0 - x 1 = (x 0 - x 3) - (x 1 - x 3) := by abel
  have e15 : x 1 - x 5 = (x 1 - x 3) - (x 5 - x 3) := by abel
  have d1 : det3 (x 2 - x 1) (x 3 - x 1) (x 1 - x 5) = -((b * f - d * m) / a) * Δ0 := by
    rw [e21, e31, e15, W.hB, eC, hΔ]; simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
  have d2 : PentagonOutline.vol (x 1) (x 2) (x 4) (x 0) = ((1 + a * ga + de - al') * (f - i * m) / (al' * a)) * Δ0 := by
    unfold PentagonOutline.vol
    rw [e21, e41, e01, eA, W.hB, eC, hΔ]
    have a1 := a0.ne'
    have a2 := al0.ne'
    simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
  -- the strict cone
  have outline : ∀ v : ℝ³, (∀ n, ⟪U n, v⟫ < 0) → (∀ n, 0 < ⟪V n, v⟫) → HasOutline x v ![1, 2, 3, 4, 0] := fun v u z => by
    have v0 : v ≠ 0 := by
      rintro rfl
      have := z 0
      rw [inner_zero_right] at this
      exact lt_irrefl _ this
    refine outline_of W v0 _ ![6, 7, 8, 9, 5] ![1, 2, 3, 4, 0] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [z 1, z 2, z 3, z 4, z 0]
    · fin_cases j
      exacts [u 1, u 2, u 3, u 4, u 0]
  have neg : ∀ {n v : ℝ³}, 0 < ⟪-n, v⟫ → ⟪n, v⟫ < 0 := fun h => TwoWalls.neg_side' h
  have U0z : ⟪U 0, x 1 - x 5⟫ = 0 := on W.a0 1 5
  have U1z : ⟪U 1, x 1 - x 5⟫ = 0 := on W.a1 1 5
  have U2n : ⟪U 2, x 1 - x 5⟫ < 0 := off W.a2 1 5
  have U3n : ⟪U 3, x 1 - x 5⟫ < 0 := off W.a3 1 5
  have U4n : ⟪U 4, x 1 - x 5⟫ < 0 := off W.a4 1 5
  have Vp := apices_v W fd
  -- a view in the strict cone, next to the view from `5` to `1`
  obtain ⟨w0, hw0, u0, z0⟩ : ∃ v, F v < 0 ∧ (∀ n, ⟪U n, v⟫ < 0) ∧ (∀ n, 0 < ⟪V n, v⟫) := by
    have U0t : ⟪U 0, x 3 - x 5⟫ < 0 := off W.a0 3 5
    have U1t : ⟪U 1, x 3 - x 5⟫ < 0 := off W.a1 3 5
    have oN : IsOpen {v | F v < 0} := by
      rw [hF]; unfold det3
      exact isOpen_lt (by fun_prop) (by fun_prop)
    have wN : F (x 1 - x 5) < 0 := by
      rw [hF]; change _ * _ < 0
      rw [d1, mul_assoc]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos L0 a0)) (mul_self_pos.2 (hΔ ▸ Δ))
    obtain ⟨v, vN, hv⟩ := exists_view ![-U 0, -U 1, -U 2, -U 3, -U 4, V 0, V 1, V 2, V 3, V 4] (x 1 - x 5) (x 3 - x 5)
      (by
        intro j
        fin_cases j
        exacts [TwoWalls.neg_side (.inr ⟨U0z, U0t⟩), TwoWalls.neg_side (.inr ⟨U1z, U1t⟩), TwoWalls.neg_side (.inl U2n), TwoWalls.neg_side (.inl U3n), TwoWalls.neg_side (.inl U4n),
          .inl (Vp 0), .inl (Vp 1), .inl (Vp 2), .inl (Vp 3), .inl (Vp 4)])
      oN wN
    refine ⟨v, vN, fun n => ?_, fun n => ?_⟩
    · fin_cases n
      exacts [neg (hv 0), neg (hv 1), neg (hv 2), neg (hv 3), neg (hv 4)]
    · fin_cases n
      exacts [hv 5, hv 6, hv 7, hv 8, hv 9]
  have inO : ∀ v : ℝ³, (∀ n, ⟪U n, v⟫ < 0) → (∀ n, 0 < ⟪V n, v⟫) → v ∈ O := fun v u z => by
    have ho := outline v u z
    have hr : Function.Injective (![1, 2, 3, 4, 0] : Fin 5 → Fin 7) := by decide
    -- the orientation is the same in the whole cone
    have Fv : F v < 0 := by
      by_contra! h
      have den : 0 < F v - F w0 := by linarith
      obtain ⟨t, ht⟩ : ∃ t, t = -F w0 / (F v - F w0) := ⟨_, rfl⟩
      have t0 : 0 < t := ht ▸ div_pos (neg_pos.2 hw0) den
      have t1 : t ≤ 1 := by rw [ht, div_le_one den]; linarith
      have mix : ∀ n : ℝ³, ⟪n, (1 - t) • w0 + t • v⟫ = (1 - t) * ⟪n, w0⟫ + t * ⟪n, v⟫ := fun n => by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have ho' := outline ((1 - t) • w0 + t • v)
        (fun n => by
          rw [mix]
          exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 t1) (u0 n).le) (mul_neg_of_pos_of_neg t0 (u n)))
        (fun n => by
          rw [mix]
          exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t1) (z0 n).le) (mul_pos t0 (z n)))
      have F0 : F ((1 - t) • w0 + t • v) = 0 := by
        rw [Flin, ht]; field_simp; ring
      obtain ⟨s, hs⟩ := PentagonOutline.turns_of_outline (by decide) hr ho'
      have A := PentagonOutline.areas hr hs 0 1 2 (by decide) (by decide)
      change 0 < s * det3 (x 2 - x 1) (x 3 - x 1) ((1 - t) • w0 + t • v) at A
      rw [hF] at F0
      rcases mul_eq_zero.1 F0 with h0 | h0
      · change det3 (x 2 - x 1) (x 3 - x 1) ((1 - t) • w0 + t • v) = 0 at h0
        rw [h0, mul_zero] at A
        exact lt_irrefl _ A
      · exact (hΔ ▸ Δ) h0
    rw [hO]
    refine ⟨ho, ?_⟩
    obtain ⟨s, hs⟩ := PentagonOutline.turns_of_outline (by decide) hr ho
    have A := PentagonOutline.areas hr hs
    refine PentagonOutline.crossing (s := s) (A 0 1 3 (by decide) (by decide)) (A 0 3 4 (by decide) (by decide)) (A 0 1 4 (by decide) (by decide)) (A 1 3 4 (by decide) (by decide)) ?_
    have h1 : 0 < s * det3 (x 2 - x 1) (x 3 - x 1) v := A 0 1 2 (by decide) (by decide)
    rw [hF] at Fv
    change det3 (x 2 - x 1) (x 3 - x 1) v * Δ0 < 0 at Fv
    have h2 : s * Δ0 < 0 := by
      have h3 := mul_neg_of_pos_of_neg h1 Fv
      have h4 : (s * Δ0) * det3 (x 2 - x 1) (x 3 - x 1) v ^ 2 < 0 := by linarith
      exact neg_of_mul_neg_left h4 (sq_nonneg _)
    change s * PentagonOutline.vol (x 1) (x 2) (x 4) (x 0) < 0
    rw [d2]
    have al2 : 0 < f - i * m := by linarith
    have h5 : 0 < (1 + a * ga + de - al') * (f - i * m) / (al' * a) := div_pos (mul_pos (by linarith [mul_pos a0 ga0]) al2) (mul_pos al0 a0)
    have := mul_neg_of_pos_of_neg h5 h2
    linarith
  have hw : w ∈ closure O := by
    have t : Tendsto (fun ε : ℝ => w + ε • w0) (𝓝[>] 0) (𝓝 w) := by
      have c : Continuous fun ε : ℝ => w + ε • w0 := by fun_prop
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    refine mem_closure_of_tendsto t (eventually_nhdsWithin_of_forall fun ε (ε0 : 0 < ε) => inO _ (fun n => ?_) fun n => ?_)
    · rw [inner_add_right, real_inner_smul_right]; exact add_neg_of_nonpos_of_neg (hU n) (mul_neg_of_pos_of_neg ε0 (u0 n))
    · rw [inner_add_right, real_inner_smul_right]; exact add_pos_of_nonneg_of_pos (hV n) (mul_pos ε0 (z0 n))
  rw [hO] at hw
  exact ⟨(P _ (.inr (.inl ⟨κ1, rfl⟩))).2 _ hw, (P _ (.inr (.inr (.inl ⟨κ0, rfl⟩)))).2 _ hw⟩

/-- **The row at the view from `5` to `1`.** `1 - 5` rises from `2` to `3`. -/
theorem row_apices (W : Ring x U V a b m i d f J c k) (La : 0 < (1 - J) * f - (1 - i) * k) (km : J * m < k) (Jc : 1 ≤ J + c) (b1 : 1 ≤ b) (fd : (1 - i) * (1 - c - k) < J * (f - d))
    (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪x 1 - x 5, x 3 - x 2⟫ := by
  have U0z : ⟪U 0, x 1 - x 5⟫ = 0 := on W.a0 1 5
  have U1z : ⟪U 1, x 1 - x 5⟫ = 0 := on W.a1 1 5
  have U2n : ⟪U 2, x 1 - x 5⟫ < 0 := off W.a2 1 5
  have U3n : ⟪U 3, x 1 - x 5⟫ < 0 := off W.a3 1 5
  have U4n : ⟪U 4, x 1 - x 5⟫ < 0 := off W.a4 1 5
  refine (ring_rows W La km Jc (by linarith [mul_le_mul_of_nonneg_right b1 (W.pos.2.2.2.2.1.trans W.iJ).le]) fd hL (fun n => ?_) fun n => (apices_v W fd n).le).1
  fin_cases n
  exacts [U0z.le, U1z.le, U2n.le, U3n.le, U4n.le]

/-! ### The label and the heights -/

/-- The numbers `H`, `s0` of the face `016`, the number `s1` of the face `015`, and four inequalities. -/
structure Label (a b m i d f J c k H s0 s1 : ℝ) : Prop where
  e1 : J * H + c * s0 + k = 1
  e2 : i * H - d * s0 + f = 1
  es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  La : 0 < (1 - J) * f - (1 - i) * k
  mb : b * s1 < m
  v1 : 1 - f - i * (a - m) < (i * b - d) * s1
  b1 : 1 ≤ b
  Jc : 1 ≤ J + c
  K : 0 < b * (1 - i) - d * (a - 1)

/-- **The heights.** `X`, `Z`, `S` are the coordinates of `5`, `2`, `4` along the edge `36`. -/
theorem heights (W : Ring x U V a b m i d f J c k) (Lb : Label a b m i d f J c k H s0 s1) (hL : ¬ IsLocallyRupert (univ.image x)) {X Z S : ℝ}
    (hX : ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫) (hZ : ⟪x 2 - x 3, x 6 - x 3⟫ = Z * ⟪x 6 - x 3, x 6 - x 3⟫) (hS : ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫) :
    (0 ≤ X ∧ X ≤ Z ∧ 0 < Z ∧ s1 ≤ S ∧ S ≤ s0 ∧ ⟪x 4 - x 3, x 5 - x 3⟫ ≤ S * ⟪x 5 - x 3, x 6 - x 3⟫) ∧
    (1 - c - k + J * m < J * b → b * (J + c + k - 1) < c * (a - 1 + b - m) → b * s0 ≤ H + m → 2 < b + J + c →
      0 ≤ ⟪x 2 - x 3, (x 6 - x 3) - (x 2 - x 3)⟫ ∧ 0 ≤ ⟪x 2 - x 3, (x 5 - x 3) - (x 2 - x 3)⟫) := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have i1 : i < 1 := iJ.trans J1
  have ev := W.ev
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  -- the numbers of the face `015`
  obtain ⟨p0, hp0⟩ : ∃ y, y = ⟪U 0, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P0 : 0 < p0 := hp0 ▸ off' W.a0 5 3
  obtain ⟨t, ht⟩ : ∃ t, ⟪U 0, x 4 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  obtain ⟨g, hg⟩ : ∃ t, ⟪U 0, x 6 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  have lv : ∀ j : Fin 7, j ∈ ({0, 1, 5} : Finset (Fin 7)) → ⟪U 0, x j - x 3⟫ = p0 := fun j hj => by
    have := on W.a0 j 5 hj
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hp0] at this; linarith
  have A1 : J + c * t + k * g = 1 := by
    have e := (ev (U 0)).2.1
    rw [lv 0 (by decide), ← hp0, ht, hg] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have B1 : i - d * t + f * g = 1 := by
    have e := (ev (U 0)).2.2
    rw [lv 1 (by decide), ← hp0, ht, hg] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have N0 : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
  have eg : g * (c * f + d * k) = c * (1 - i) + d * (1 - J) := by linear_combination d * A1 + c * B1
  have et : t * (c * f + d * k) = (1 - J) * f - (1 - i) * k := by linear_combination f * A1 - k * B1
  have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1))
  have g0 : 0 < g := pos_of_mul_pos_left (b := c * f + d * k) (eg ▸ D0) N0.le
  have ts : t = s1 * g := by
    refine mul_right_cancel₀ N0.ne' ?_
    linear_combination et - Lb.es - s1 * eg
  have s10 : 0 < s1 := pos_of_mul_pos_left (b := c * (1 - i) + d * (1 - J)) (Lb.es ▸ Lb.La) D0.le
  -- the faces `016`, `126`
  obtain ⟨q0, hq0⟩ : ∃ y, y = ⟪V 0, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q0 : 0 < q0 := hq0 ▸ off' W.b0 6 3
  obtain ⟨H', hH⟩ : ∃ t, ⟪V 0, x 5 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  obtain ⟨s', hs'⟩ : ∃ t, ⟪V 0, x 4 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  have lw : ∀ j : Fin 7, j ∈ ({0, 1, 6} : Finset (Fin 7)) → ⟪V 0, x j - x 3⟫ = q0 := fun j hj => by
    have := on W.b0 j 6 hj
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq0] at this; linarith
  have A2 : J * H' + c * s' + k = 1 := by
    have e := (ev (V 0)).2.1
    rw [lw 0 (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have B2 : i * H' - d * s' + f = 1 := by
    have e := (ev (V 0)).2.2
    rw [lw 1 (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have J0 : 0 < J := i0.trans iJ
  have es0 : s' = s0 := by
    have h : (s' - s0) * (J * d + c * i) = 0 := by linear_combination i * A2 - i * Lb.e1 - J * B2 + J * Lb.e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (add_pos (mul_pos J0 d0) (mul_pos c0 i0)).ne')
  obtain ⟨q1, hq1⟩ : ∃ y, y = ⟪V 1, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q1 : 0 < q1 := hq1 ▸ off' W.b1 6 3
  obtain ⟨N, hN⟩ : ∃ t, ⟪V 1, x 5 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  obtain ⟨v, hv⟩ : ∃ t, ⟪V 1, x 4 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  have lz : ∀ j : Fin 7, j ∈ ({1, 2, 6} : Finset (Fin 7)) → ⟪V 1, x j - x 3⟫ = q1 := fun j hj => by
    have := on W.b1 j 6 hj
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq1] at this; linarith
  have C3 : N = a + b * v - m := by
    have e := (ev (V 1)).1
    rw [lz 2 (by decide), ← hq1, hv, hN] at e
    exact mul_right_cancel₀ Q1.ne' (by linear_combination e)
  have B3 : i * N - d * v + f = 1 := by
    have e := (ev (V 1)).2.2
    rw [lz 1 (by decide), ← hq1, hv, hN] at e
    exact mul_right_cancel₀ Q1.ne' (by linear_combination -e)
  have vs : v < s1 := by
    have e : (i * b - d) * v = 1 - f - i * (a - m) := by rw [C3] at B3; linear_combination B3
    exact lt_of_mul_lt_mul_left (e ▸ Lb.v1) (sub_pos.2 di).le
  -- the numbering of `HeightsInTheViewsInAFacePlane`
  obtain ⟨y, hy⟩ : ∃ y : Fin 7 → ℝ³, y = x ∘ ![2, 3, 4, 0, 1, 6, 5] := ⟨_, rfl⟩
  have img : univ.image y = univ.image x := by
    have h : univ.image (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) = univ := by decide
    rw [hy, ← Finset.image_image, h]
  have perm : ∀ {t t' : Finset (Fin 7)} {n}, IsOuterNormal x t n → t'.image (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) = t → IsOuterNormal y t' n := by
    intro t t' n h e j hj l
    have inj : Function.Injective (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) := by decide
    have mem : ∀ l, (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) l ∈ t ↔ l ∈ t' := fun l => by rw [← e]; exact inj.mem_finset_image
    have := h _ ((mem j).2 hj) ((![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) l)
    simp only [mem] at this
    rw [hy]; exact this
  have y0 : y 0 = x 2 := by rw [hy]; rfl
  have y1 : y 1 = x 3 := by rw [hy]; rfl
  have y2 : y 2 = x 4 := by rw [hy]; rfl
  have y3 : y 3 = x 0 := by rw [hy]; rfl
  have y4 : y 4 = x 1 := by rw [hy]; rfl
  have y5 : y 5 = x 6 := by rw [hy]; rfl
  have y6 : y 6 = x 5 := by rw [hy]; rfl
  have c0' : IsOuterNormal y {0, 1, 5} (V 2) := perm W.b2 (by decide)
  have c1 : IsOuterNormal y {1, 2, 5} (V 3) := perm W.b3 (by decide)
  have c2 : IsOuterNormal y {2, 3, 5} (V 4) := perm W.b4 (by decide)
  have c3 : IsOuterNormal y {3, 4, 5} (V 0) := perm W.b0 (by decide)
  have c4 : IsOuterNormal y {0, 4, 5} (V 1) := perm W.b1 (by decide)
  have d0' : IsOuterNormal y {0, 1, 6} (U 2) := perm W.a2 (by decide)
  have d1 : IsOuterNormal y {1, 2, 6} (U 3) := perm W.a3 (by decide)
  have d2 : IsOuterNormal y {2, 3, 6} (U 4) := perm W.a4 (by decide)
  have d3 : IsOuterNormal y {3, 4, 6} (U 0) := perm W.a0 (by decide)
  have d4 : IsOuterNormal y {0, 4, 6} (U 1) := perm W.a1 (by decide)
  have h3 : 0 < det3 (y 2 - y 1) (y 5 - y 1) (y 6 - y 1) * det3 (y 3 - y 1) (y 5 - y 1) (y 6 - y 1) := by
    have e : det3 (x 0 - x 3) (x 6 - x 3) (x 5 - x 3) = c * det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) := by
      rw [W.hA]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e' : det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by simp only [det3]; ring
    rw [y1, y2, y3, y5, y6, e, e']
    have := mul_pos c0 (mul_self_pos.2 Δ)
    linarith
  have h4 : det3 (y 2 - y 1) (y 5 - y 1) (y 6 - y 1) * det3 (y 4 - y 1) (y 5 - y 1) (y 6 - y 1) < 0 := by
    have e : det3 (x 1 - x 3) (x 6 - x 3) (x 5 - x 3) = -d * det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) := by
      rw [W.hB]; simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e' : det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by simp only [det3]; ring
    rw [y1, y2, y4, y5, y6, e, e']
    have := mul_pos d0 (mul_self_pos.2 Δ)
    linarith
  have vw : ∀ (n : ℝ³) (r : ℝ), ⟪n, r • (y 5 - y 1) - (y 2 - y 1)⟫ = r * ⟪n, x 6 - x 3⟫ - ⟪n, x 4 - x 3⟫ := fun n r => by
    rw [y1, y2, y5, inner_sub_right, real_inner_smul_right]
  have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  have V3e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
  have hu3 : ⟪V 0, s1 • (y 5 - y 1) - (y 2 - y 1)⟫ < 0 := by
    have s10' : s1 < s0 := by
      have g1 : g < 1 := by
        have h1 : ⟪U 0, x 6 - x 5⟫ < 0 := off W.a0 6 5
        rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), hg, ← hp0] at h1
        exact lt_of_mul_lt_mul_right (a := p0) (by linarith) P0.le
      have e : (i * c + J * d) * (s0 - s1) * g = (J - i) * (1 - g) := by
        linear_combination (-J * g) * Lb.e2 + (i * g) * Lb.e1 + J * B1 - i * A1 + (i * c + J * d) * ts
      have h1 : 0 < (i * c + J * d) * (s0 - s1) * g := e ▸ mul_pos (sub_pos.2 iJ) (sub_pos.2 g1)
      have h2 := pos_of_mul_pos_left h1 g0.le
      exact sub_pos.1 (pos_of_mul_pos_right h2 (add_pos (mul_pos i0 c0) (mul_pos J0 d0)).le)
    rw [vw, ← hq0, hs', es0, ← sub_mul]
    exact mul_neg_of_neg_of_pos (sub_neg.2 s10') Q0
  have hv3 : ⟪U 0, s1 • (y 5 - y 1) - (y 2 - y 1)⟫ = 0 := by rw [vw, hg, ht, ts]; ring
  have hu4 : 0 < ⟪V 1, s1 • (y 5 - y 1) - (y 2 - y 1)⟫ := by
    rw [vw, ← hq1, hv, ← sub_mul]
    exact mul_pos (sub_pos.2 vs) Q1
  have hv0 : 0 < ⟪U 2, s1 • (y 5 - y 1) - (y 2 - y 1)⟫ := by
    have U2g : ⟪U 2, x 6 - x 3⟫ < 0 := off W.a2 6 3
    have U2m : b * ⟪U 2, x 4 - x 3⟫ = m * ⟪U 2, x 6 - x 3⟫ := by
      have e := (ev (U 2)).1
      have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
      have U2C : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
      rw [U2p, U2C] at e; linarith
    rw [vw]
    have h1 := mul_pos_of_neg_of_neg (sub_neg.2 Lb.mb) U2g
    have e : b * (s1 * ⟪U 2, x 6 - x 3⟫ - ⟪U 2, x 4 - x 3⟫) = (b * s1 - m) * ⟪U 2, x 6 - x 3⟫ := by linear_combination -U2m
    exact pos_of_mul_pos_right (e ▸ h1) b0.le
  have v3n : ⟪U 0, y 1 - y 5⟫ < 0 := by
    rw [y1, y5, ← neg_sub, inner_neg_right, hg]
    exact neg_neg_of_pos (mul_pos g0 P0)
  have v4n : ⟪U 1, y 1 - y 5⟫ < 0 := by
    obtain ⟨p1, hp1⟩ : ∃ y, y = ⟪U 1, x 5 - x 3⟫ := ⟨_, rfl⟩
    have P1 : 0 < p1 := hp1 ▸ off' W.a1 5 3
    obtain ⟨s2, hs2⟩ : ∃ t, ⟪U 1, x 4 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
    obtain ⟨g1, hg1⟩ : ∃ t, ⟪U 1, x 6 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
    have l1 : ∀ j : Fin 7, j ∈ ({1, 2, 5} : Finset (Fin 7)) → ⟪U 1, x j - x 3⟫ = p1 := fun j hj => by
      have := on W.a1 j 5 hj
      rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hp1] at this; linarith
    have C4 : a = 1 - b * s2 + m * g1 := by
      have e := (ev (U 1)).1
      rw [l1 2 (by decide), ← hp1, hs2, hg1] at e
      exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
    have B4 : i - d * s2 + f * g1 = 1 := by
      have e := (ev (U 1)).2.2
      rw [l1 1 (by decide), ← hp1, hs2, hg1] at e
      exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
    have eK : b * (1 - i) - d * (a - 1) = (b * f - d * m) * g1 := by linear_combination -d * C4 - b * B4
    have g10 : 0 < g1 := pos_of_mul_pos_right (eK ▸ Lb.K) L0.le
    rw [y1, y5, ← neg_sub, inner_neg_right, hg1]
    exact neg_neg_of_pos (mul_pos g10 P1)
  obtain ⟨α, E⟩ := HeightsInAFacePlane.early_of (x := y) (U := ![V 2, V 3, V 4, V 0, V 1]) (V := ![U 2, U 3, U 4, U 0, U 1]) (r := s1) c0' c1 c2 c3 c4 d0' d1 d2 d3 d4 h3 h4 s10
    (by rw [← HeightsInAFacePlane.view_eq]; exact hv3) (by rw [← HeightsInAFacePlane.view_eq]; exact hu3) (by rw [← HeightsInAFacePlane.view_eq]; exact hu4) (by rw [← HeightsInAFacePlane.view_eq]; exact hv0) v3n
  obtain ⟨σ, B⟩ : ∃ s, Bip y s 5 6 ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1] := bip_of c0' c1 c2 c3 c4 d0' d1 d2 d3 d4
  have hLy : ¬ IsLocallyRupert (univ.image y) := img.symm ▸ hL
  have vS : TwoWalls.view y (1 - S) = S • (x 6 - x 3) - (x 4 - x 3) := by
    rw [← HeightsInAFacePlane.view_eq, y1, y2, y5]
  have ht' : ⟪TwoWalls.view y (1 - S), y 1 - y 5⟫ = 0 := by
    rw [vS, y1, y5, ← neg_sub (x 6), inner_neg_right, inner_sub_left, real_inner_smul_left, hS, sub_self, neg_zero]
  obtain ⟨-, F⟩ := E.foot B hLy ht'
  have v0t := HeightsInAFacePlane.visible E B hLy v4n ht'
  obtain ⟨at', h6⟩ := F v0t
  obtain ⟨z0, zx⟩ := HeightsInAFacePlane.heights B hLy E.v3n v4n (HeightsInAFacePlane.acute B ht' (lt_of_le_of_lt (E.foot B hLy ht').1 E.hb))
  have x0 := HeightsInAFacePlane.nonneg_6 E B hLy ht' h6
  rw [y0, y1, y5] at z0
  rw [y0, y5, y1, y6] at zx
  rw [y6, y1, y5] at x0
  rw [y6, y5, vS] at h6
  have s1S : s1 ≤ S := by
    have h := (MinimalityExtra.heightsInTheViewsInAFacePlane y ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1] s1 c0' c1 c2 c3 c4 d0' d1 d2 d3 d4 h3 h4 s10 hv3 hu3 hu4 hv0 v3n (LinearEquiv.refl ℝ ℝ³) (by simpa using hLy)).1
    simp only [LinearEquiv.refl_apply] at h
    rw [y1, y2, y5, inner_sub_left, real_inner_smul_left, hS] at h
    exact le_of_mul_le_mul_right (by linarith) G0
  have Ss : S ≤ s0 := by
    have h : ⟪V 0, TwoWalls.view y α⟫ = 0 := E.u3a
    have hα : TwoWalls.view y α = (1 - α) • (x 6 - x 3) - (x 4 - x 3) := by
      rw [← y1, ← y2, ← y5, HeightsInAFacePlane.view_eq, sub_sub_cancel]
    rw [hα, inner_sub_right, real_inner_smul_right, ← hq0, hs', es0, ← sub_mul] at h
    have := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right Q0.ne')
    linarith
  have zx' : X ≤ Z := by
    have e : x 2 - x 5 = (x 2 - x 3) - (x 5 - x 3) := by abel
    rw [e, inner_sub_left, hZ, hX] at zx
    exact le_of_mul_le_mul_right (by linarith) G0
  have side : 1 - c - k + J * m < J * b → b * (J + c + k - 1) < c * (a - 1 + b - m) → b * s0 ≤ H + m → 2 < b + J + c →
      0 ≤ ⟪x 2 - x 3, (x 6 - x 3) - (x 2 - x 3)⟫ ∧ 0 ≤ ⟪x 2 - x 3, (x 5 - x 3) - (x 2 - x 3)⟫ := by
    intro Im fr S38 deg
    have HH : H' = H := by
      have h : J * (H' - H) = 0 := by rw [es0] at A2; linear_combination A2 - Lb.e1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left J0.ne')
    have vC : ⟪V 0, x 2 - x 3⟫ * a = (H - b * s0 + m) * q0 := by
      have e := (ev (V 0)).1
      rw [hs', es0, hH, HH, ← hq0] at e
      linear_combination -e
    have V0C : 0 ≤ ⟪V 0, x 2 - x 3⟫ :=
      nonneg_of_mul_nonneg_left (vC ▸ mul_nonneg (by linarith : 0 ≤ H - b * s0 + m) Q0.le) a0
    have V4C : ⟪V 4, x 2 - x 3⟫ < 0 := by
      obtain ⟨q, hq⟩ : ∃ y, y = ⟪V 4, x 6 - x 3⟫ := ⟨_, rfl⟩
      have q0' : 0 < q := hq ▸ off' W.b4 6 3
      have eE : ⟪V 4, x 4 - x 3⟫ = q := by
        have := on W.b4 4 6
        rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
      have eA' : ⟪V 4, x 0 - x 3⟫ = q := by
        have := on W.b4 0 6
        rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
      have e1 := (ev (V 4)).1
      have e2 := (ev (V 4)).2.1
      rw [eE, ← hq] at e1
      rw [eA', eE, ← hq] at e2
      have key : J * a * ⟪V 4, x 2 - x 3⟫ = -((J * b - (1 - c - k + J * m)) * q) := by linear_combination -J * e1 - e2
      have h1 := mul_pos (sub_pos.2 Im) q0'
      exact neg_of_mul_neg_right (a := J * a) (by linarith) (mul_pos J0 a0).le
    have U4C : ⟪U 4, x 2 - x 3⟫ < 0 := by
      obtain ⟨q, hq⟩ : ∃ y, y = ⟪U 4, x 5 - x 3⟫ := ⟨_, rfl⟩
      have q0' : 0 < q := hq ▸ off' W.a4 5 3
      have eE : ⟪U 4, x 4 - x 3⟫ = q := by
        have := on W.a4 4 5
        rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
      have eA' : ⟪U 4, x 0 - x 3⟫ = q := by
        have := on W.a4 0 5
        rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
      have e1 := (ev (U 4)).1
      have e2 := (ev (U 4)).2.1
      rw [eE, ← hq] at e1
      rw [eA', eE, ← hq] at e2
      have key : k * a * ⟪U 4, x 2 - x 3⟫ = -((b - 1) * k * q) - m * (J + c - 1) * q := by linear_combination -k * e1 - m * e2
      have h1 := mul_nonneg (mul_nonneg (sub_nonneg.2 Lb.b1) k0.le) q0'.le
      have h2 := mul_nonneg (mul_nonneg m0.le (sub_nonneg.2 Lb.Jc)) q0'.le
      have h3 : 0 < ((b - 1) * k + m * (J + c - 1)) * q := by
        refine mul_pos ?_ q0'
        rcases lt_or_ge 1 b with h | h
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) k0) (mul_nonneg m0.le (sub_nonneg.2 Lb.Jc))
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 Lb.b1) k0.le) (mul_pos m0 (by linarith))
      exact neg_of_mul_neg_right (a := k * a) (by linarith) (mul_pos k0 a0).le
    have eC : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
      rw [eq_inv_smul_iff₀ a0.ne']
      conv_rhs => rw [W.hm]
      module
    have o : 0 < det3 (y 1 - y 0) (y 5 - y 0) (y 6 - y 0) * det3 (y 3 - y 0) (y 5 - y 0) (y 6 - y 0) := by
      have s : ∀ u v : ℝ³, u - v = (u - x 3) - (v - x 3) := fun u v => (sub_sub_sub_cancel_right _ _ _).symm
      have d1 : det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) = b / a * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
        have e : x 3 - x 2 = -(x 2 - x 3) := by abel
        rw [e, s (x 6) (x 2), s (x 5) (x 2), eC]
        simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
      have d2 : det3 (x 0 - x 2) (x 6 - x 2) (x 5 - x 2) = (c * (a - 1 + b - m) - b * (J + c + k - 1)) / a * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
        rw [s (x 0) (x 2), s (x 6) (x 2), s (x 5) (x 2), W.hA, eC]
        simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
      rw [y0, y1, y3, y5, y6, d1, d2]
      have h1 := mul_pos (div_pos b0 a0) (div_pos (sub_pos.2 fr) a0)
      have := mul_pos h1 (mul_self_pos.2 Δ)
      linarith
    have sd : FourWalls.side y 0 = x 2 - x 3 := by rw [FourWalls.side, zero_smul, add_zero, y0, y1]
    have C : FourWalls.Cell y ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1] (FourWalls.side y 0) := by
      rw [sd]
      exact .inl ⟨V4C, U4C, V0C, o⟩
    have R := E.row_side B v4n le_rfl C hLy
    rw [sd, y0, y5, y6] at R
    have s : ∀ u : ℝ³, u - x 2 = (u - x 3) - (x 2 - x 3) := fun u => (sub_sub_sub_cancel_right _ _ _).symm
    rwa [s (x 6), s (x 5)] at R
  refine ⟨⟨?_, zx', ?_, s1S, Ss, ?_⟩, side⟩
  · rw [hX] at x0
    exact nonneg_of_mul_nonneg_left x0 G0
  · rw [hZ] at z0
    exact pos_of_mul_pos_left z0 G0.le
  · have e : x 5 - x 6 = (x 5 - x 3) - (x 6 - x 3) := by abel
    have h0 : ⟪S • (x 6 - x 3) - (x 4 - x 3), x 6 - x 3⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, hS, sub_self]
    rw [e, inner_sub_right, h0, sub_zero, inner_sub_left, real_inner_smul_left, real_inner_comm (x 5 - x 3) (x 6 - x 3)] at h6
    linarith

/-! ### The stopped wall -/

/-- The view `b e - p + r g`. -/
noncomputable def wv (x : Fin 7 → ℝ³) (b r : ℝ) : ℝ³ := b • (x 4 - x 3) - (x 5 - x 3) + r • (x 6 - x 3)

theorem inner_wv (n : ℝ³) (b r : ℝ) : ⟪n, wv x b r⟫ = b * ⟪n, x 4 - x 3⟫ - ⟪n, x 5 - x 3⟫ + r * ⟪n, x 6 - x 3⟫ := by
  rw [wv, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]

/-- The square of the part of `e` perpendicular to `g`. -/
theorem sq_perp {e g : ℝ³} {S : ℝ} (h : ⟪e, g⟫ = S * ⟪g, g⟫) : ⟪e - S • g, e - S • g⟫ = ⟪e, e⟫ - S * S * ⟪g, g⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm e g, h]
  ring

theorem lt_of_rise {u p q : ℝ³} (h : 0 < ⟪q - p, u⟫) : ⟪p, u⟫ < ⟪q, u⟫ := by
  rw [inner_sub_left] at h; linarith

/-- The products of the ten normals with the views `b e - p + r g`. -/
theorem face_values (W : Ring x U V a b m i d f J c k) (Lb : Label a b m i d f J c k H s0 s1) :
    ∃ P0 g P1 G1 q2 q3 P4 g4 Q0 Q1 q7 Q4 : ℝ,
      (g < 1 ∧ s0 < 1 ∧ 0 < P0 ∧ 0 < g ∧ 0 < P1 ∧ 0 < G1 ∧ G1 < 1 ∧ q2 < 0 ∧ q3 < 0 ∧ 0 < P4 ∧ g4 ≤ 0 ∧ 0 < Q0 ∧ 0 < Q1 ∧ 0 < q7 ∧ 0 < Q4) ∧
      (∀ r, ⟪U 0, wv x b r⟫ = P0 * (g * (b * s1 + r) - 1) ∧ ⟪U 1, wv x b r⟫ = P1 * (G1 * (m + r) - a) ∧ ⟪U 2, wv x b r⟫ = (m + r) * q2 ∧
        ⟪U 3, wv x b r⟫ = r * q3 ∧ ⟪U 4, wv x b r⟫ = (b - 1) * P4 + r * g4 ∧ ⟪V 0, wv x b r⟫ = Q0 * (b * s0 - H + r) ∧
        ⟪V 1, wv x b r⟫ = (m + r - a) * Q1 ∧ ⟪V 2, wv x b r⟫ = 0 ∧ ⟪V 3, wv x b r⟫ = q7 ∧ ⟪V 4, wv x b r⟫ * J = Q4 * ((b + r) * J - (1 - c - k))) ∧
      (⟪V 2, x 5 - x 3⟫ < 0 ∧ ⟪V 2, x 6 - x 3⟫ = 0) ∧ (⟪U 3, x 5 - x 3⟫ = 0 ∧ ⟪U 3, x 6 - x 3⟫ = q3) ∧ (⟪U 4, x 6 - x 3⟫ = g4) ∧
      (⟪V 0, x 6 - x 3⟫ = Q0) ∧ (⟪V 4, x 5 - x 3⟫ * J = (1 - c - k) * Q4 ∧ ⟪V 4, x 6 - x 3⟫ = Q4) := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have i1 : i < 1 := iJ.trans J1
  have J0 : 0 < J := i0.trans iJ
  have ev := W.ev
  -- `015`
  obtain ⟨p0, hp0⟩ : ∃ y, y = ⟪U 0, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P0 : 0 < p0 := hp0 ▸ off' W.a0 5 3
  obtain ⟨t, ht⟩ : ∃ t, ⟪U 0, x 4 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  obtain ⟨g, hg⟩ : ∃ t, ⟪U 0, x 6 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  have lv : ∀ j : Fin 7, j ∈ ({0, 1, 5} : Finset (Fin 7)) → ⟪U 0, x j - x 3⟫ = p0 := fun j hj => by
    have := on W.a0 j 5 hj
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hp0] at this; linarith
  have A1 : J + c * t + k * g = 1 := by
    have e := (ev (U 0)).2.1
    rw [lv 0 (by decide), ← hp0, ht, hg] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have B1 : i - d * t + f * g = 1 := by
    have e := (ev (U 0)).2.2
    rw [lv 1 (by decide), ← hp0, ht, hg] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have N0 : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
  have eg : g * (c * f + d * k) = c * (1 - i) + d * (1 - J) := by linear_combination d * A1 + c * B1
  have et : t * (c * f + d * k) = (1 - J) * f - (1 - i) * k := by linear_combination f * A1 - k * B1
  have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1))
  have g0 : 0 < g := pos_of_mul_pos_left (b := c * f + d * k) (eg ▸ D0) N0.le
  have ts : t = s1 * g := by
    refine mul_right_cancel₀ N0.ne' ?_
    linear_combination et - Lb.es - s1 * eg
  -- `125`
  obtain ⟨p1, hp1⟩ : ∃ y, y = ⟪U 1, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P1 : 0 < p1 := hp1 ▸ off' W.a1 5 3
  obtain ⟨s2, hs2⟩ : ∃ t, ⟪U 1, x 4 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
  obtain ⟨g1, hg1⟩ : ∃ t, ⟪U 1, x 6 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
  have l1 : ∀ j : Fin 7, j ∈ ({1, 2, 5} : Finset (Fin 7)) → ⟪U 1, x j - x 3⟫ = p1 := fun j hj => by
    have := on W.a1 j 5 hj
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hp1] at this; linarith
  have C4 : a = 1 - b * s2 + m * g1 := by
    have e := (ev (U 1)).1
    rw [l1 2 (by decide), ← hp1, hs2, hg1] at e
    exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
  have B4 : i - d * s2 + f * g1 = 1 := by
    have e := (ev (U 1)).2.2
    rw [l1 1 (by decide), ← hp1, hs2, hg1] at e
    exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
  have eK : b * (1 - i) - d * (a - 1) = (b * f - d * m) * g1 := by linear_combination -d * C4 - b * B4
  have g10 : 0 < g1 := pos_of_mul_pos_right (eK ▸ Lb.K) L0.le
  have g11 : g1 < 1 := by
    have h1 : ⟪U 1, x 6 - x 5⟫ < 0 := off W.a1 6 5
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), hg1, ← hp1] at h1
    exact lt_of_mul_lt_mul_right (a := p1) (by linarith) P1.le
  -- `235`, `345`, `045`
  have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
  have U2C : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
  have U2g : ⟪U 2, x 6 - x 3⟫ < 0 := off W.a2 6 3
  have U2m : b * ⟪U 2, x 4 - x 3⟫ = m * ⟪U 2, x 6 - x 3⟫ := by
    have e := (ev (U 2)).1
    rw [U2p, U2C] at e; linarith
  have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
  have U3e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
  have U3g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
  obtain ⟨p4, hp4⟩ : ∃ y, y = ⟪U 4, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P4 : 0 < p4 := hp4 ▸ off' W.a4 5 3
  obtain ⟨g4, hg4⟩ : ∃ y, y = ⟪U 4, x 6 - x 3⟫ := ⟨_, rfl⟩
  have eE4 : ⟪U 4, x 4 - x 3⟫ = p4 := by
    have := on W.a4 4 5
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hp4] at this; linarith
  have g40 : g4 ≤ 0 := by
    have eA : ⟪U 4, x 0 - x 3⟫ = p4 := by
      have := on W.a4 0 5
      rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hp4] at this; linarith
    have e2 := (ev (U 4)).2.1
    rw [eA, eE4, ← hp4, ← hg4] at e2
    have key : k * g4 = -((J + c - 1) * p4) := by linear_combination -e2
    have h1 := mul_nonneg (sub_nonneg.2 Lb.Jc) P4.le
    exact nonpos_of_mul_nonpos_right (a := k) (by linarith) k0
  -- `016`, `126`
  obtain ⟨q0, hq0⟩ : ∃ y, y = ⟪V 0, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q0 : 0 < q0 := hq0 ▸ off' W.b0 6 3
  obtain ⟨H', hH⟩ : ∃ t, ⟪V 0, x 5 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  obtain ⟨s', hs'⟩ : ∃ t, ⟪V 0, x 4 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  have lw : ∀ j : Fin 7, j ∈ ({0, 1, 6} : Finset (Fin 7)) → ⟪V 0, x j - x 3⟫ = q0 := fun j hj => by
    have := on W.b0 j 6 hj
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq0] at this; linarith
  have A2 : J * H' + c * s' + k = 1 := by
    have e := (ev (V 0)).2.1
    rw [lw 0 (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have B2 : i * H' - d * s' + f = 1 := by
    have e := (ev (V 0)).2.2
    rw [lw 1 (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have es0 : s' = s0 := by
    have h : (s' - s0) * (J * d + c * i) = 0 := by linear_combination i * A2 - i * Lb.e1 - J * B2 + J * Lb.e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (add_pos (mul_pos J0 d0) (mul_pos c0 i0)).ne')
  have HH : H' = H := by
    have h : J * (H' - H) = 0 := by rw [es0] at A2; linear_combination A2 - Lb.e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left J0.ne')
  obtain ⟨q1, hq1⟩ : ∃ y, y = ⟪V 1, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q1 : 0 < q1 := hq1 ▸ off' W.b1 6 3
  have eC1 : ⟪V 1, x 2 - x 3⟫ = q1 := by
    have := on W.b1 2 6
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq1] at this; linarith
  -- `236`, `346`, `046`
  have V2g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
  have V2e : ⟪V 2, x 4 - x 3⟫ < 0 := off W.b2 4 3
  have V2p : ⟪V 2, x 5 - x 3⟫ = b * ⟪V 2, x 4 - x 3⟫ := by
    have e := (ev (V 2)).1
    have h1 : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
    rw [h1, V2g] at e; linarith
  have V3p : ⟪V 3, x 5 - x 3⟫ < 0 := off W.b3 5 3
  have V3e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
  have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  obtain ⟨q, hq⟩ : ∃ y, y = ⟪V 4, x 6 - x 3⟫ := ⟨_, rfl⟩
  have q0' : 0 < q := hq ▸ off' W.b4 6 3
  have eE : ⟪V 4, x 4 - x 3⟫ = q := by
    have := on W.b4 4 6
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
  have V4p : ⟪V 4, x 5 - x 3⟫ * J = (1 - c - k) * q := by
    have eA' : ⟪V 4, x 0 - x 3⟫ = q := by
      have := on W.b4 0 6
      rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
    have e2 := (ev (V 4)).2.1
    rw [eA', eE, ← hq] at e2
    linear_combination -e2
  have gg1 : g < 1 := by
    have h1 : ⟪U 0, x 6 - x 5⟫ < 0 := off W.a0 6 5
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), hg, ← hp0] at h1
    exact lt_of_mul_lt_mul_right (a := p0) (by linarith) P0.le
  have S0 : s0 < 1 := by
    have h1 : ⟪V 0, x 4 - x 6⟫ < 0 := off W.b0 4 6
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), hs', es0, ← hq0] at h1
    exact lt_of_mul_lt_mul_right (a := q0) (by linarith) Q0.le
  refine ⟨p0, g, p1, g1, ⟪U 2, x 6 - x 3⟫, ⟪U 3, x 6 - x 3⟫, p4, g4, q0, q1, -⟪V 3, x 5 - x 3⟫, q,
    ⟨gg1, S0, P0, g0, P1, g10, g11, U2g, U3g, P4, g40, Q0, Q1, neg_pos.2 V3p, q0'⟩, fun r => ?_, ⟨V2p ▸ mul_neg_of_pos_of_neg b0 V2e, V2g⟩, ⟨U3p, rfl⟩, hg4.symm, hq0.symm, V4p, hq.symm⟩
  simp only [inner_wv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, hg, ← hp0, ts]; ring
  · rw [hs2, hg1, ← hp1]; linear_combination p1 * C4
  · rw [U2p]; linear_combination U2m
  · rw [U3e, U3p]; ring
  · rw [eE4, ← hp4, ← hg4]; ring
  · rw [hs', hH, ← hq0, es0, HH]; ring
  · have e := (ev (V 1)).1
    rw [eC1, ← hq1] at e
    rw [← hq1]; linear_combination -e
  · rw [V2p, V2g]; ring
  · rw [V3e, V3g]; ring
  · rw [eE, ← hq]; linear_combination -V4p

/-- **The stopped wall.** `r` is the smaller of `φ`, where the view `b e - p + φ g` is perpendicular to the edge `36`, and `H - b s0`, where the face `016` is seen from the side. Then `0` is at
least as high as `6` in the view `b e - p + r g`. The hypotheses about the metric are `z < 1`, that is, `2` is lower than `6` in the view along `36`.
Why: Otherwise one of the outlines `5 0 4 6 3`, `0 4 3 6`, `0 1 6 3 4`, `0 5 3 6`, `0 5 4 3 6` is unimodal or breaks a row of `PentagonalOutlineInequalities`. -/
theorem wall (W : Ring x U V a b m i d f J c k) (Lb : Label a b m i d f J c k H s0 s1) (S38 : b * s0 ≤ H + m) (hL : ¬ IsLocallyRupert (univ.image x))
    (eqrow : b * s0 = H + m → 0 ≤ ⟪wv x b (-m), x 0 - x 6⟫)
    (z1 : ⟪x 2 - x 3, x 6 - x 3⟫ < ⟪x 6 - x 3, x 6 - x 3⟫) {φ : ℝ} (hφ : ⟪wv x b φ, x 6 - x 3⟫ = 0) : 0 ≤ ⟪wv x b (min φ (H - b * s0)), x 0 - x 6⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have J0 : 0 < J := i0.trans iJ
  have b1 := Lb.b1
  have ev := W.ev
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  obtain ⟨X, hX⟩ : ∃ X, ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, ⟪x 2 - x 3, x 6 - x 3⟫ = Z * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨S, hS⟩ : ∃ S, ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨⟨X0, XZ, Z0, s1S, Ss, ang⟩, -⟩ := heights W Lb hL hX hZ hS
  have Z1 : Z < 1 := by rw [hZ] at z1; exact lt_of_mul_lt_mul_right (a := ⟪x 6 - x 3, x 6 - x 3⟫) (by linarith) G0.le
  -- the foot
  have φe : φ = X - b * S := by
    have h := hφ
    rw [wv, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hS, hX] at h
    have : (φ - (X - b * S)) * ⟪x 6 - x 3, x 6 - x 3⟫ = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right G0.ne')
  have mz : m + φ = a * Z := by
    have e := (ev (x 6 - x 3)).1
    rw [real_inner_comm, hX, real_inner_comm (x 2 - x 3), hZ, real_inner_comm (x 4 - x 3), hS] at e
    have : (m + φ - a * Z) * ⟪x 6 - x 3, x 6 - x 3⟫ = 0 := by rw [φe]; linear_combination e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right G0.ne')
  rcases S38.eq_or_lt with Se | S38
  · have e : H - b * s0 = -m := by linarith
    rw [e, min_eq_right (by have := mul_nonneg a0.le Z0.le; linarith)]
    exact eqrow Se
  obtain ⟨P0, g, P1, G1, q2, q3, P4, g4, Q0, Q1, q7, Q4, ⟨gg1, S0, p00, g0, p10, G10, G11, q20, q30, p40, g40, Q00, Q10, q70, Q40⟩, val, ⟨V2p, V2g⟩, ⟨U3p, U3g⟩, U4g, V0g, V4p, V4g⟩ :=
    face_values W Lb
  have S1 : S < 1 := Ss.trans_lt S0
  have X1 : X < 1 := XZ.trans_lt Z1
  obtain ⟨r0, hr0⟩ : ∃ r, r = H - b * s0 := ⟨_, rfl⟩
  rw [← hr0]
  have Ir : (1 - c - k) < (r0 + b) * J := by
    have key : (r0 + b) * J - (1 - c - k) = c * (1 - s0) + J * b * (1 - s0) := by rw [hr0]; linear_combination Lb.e1
    have h1 := mul_pos c0 (sub_pos.2 S0)
    have h2 := mul_pos (mul_pos J0 b0) (sub_pos.2 S0)
    linarith
  have mr0 : 0 < m + r0 := by rw [hr0]; linarith
  -- signs at the foot
  have uf0 : g * (b * s1 + φ) - 1 < 0 := by
    have h1 : b * s1 + φ ≤ X := by rw [φe]; linarith [mul_le_mul_of_nonneg_left s1S b0.le]
    linarith [mul_le_mul_of_nonneg_left h1 g0.le, mul_le_mul_of_nonneg_left X1.le g0.le]
  have uf1 : G1 * (m + φ) - a < 0 := by
    rw [mz]
    have h1 := mul_lt_mul_of_pos_left G11 (mul_pos a0 Z0)
    linarith [mul_lt_mul_of_pos_left Z1 a0]
  have mφ : 0 < m + φ := mz ▸ mul_pos a0 Z0
  have vf1 : m + φ - a < 0 := by rw [mz]; linarith [mul_lt_mul_of_pos_left Z1 a0]
  -- heights
  have hG : ∀ r, ⟪x 6 - x 3, wv x b r⟫ = (r - φ) * ⟪x 6 - x 3, x 6 - x 3⟫ := fun r => by
    rw [inner_wv, real_inner_comm (x 4 - x 3), hS, real_inner_comm (x 5 - x 3), hX, φe]; ring
  have nE : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ - S * S * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    rw [← sq_perp hS]
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [sub_eq_zero.1 h]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  have nP : 0 < ⟪x 5 - x 3, x 5 - x 3⟫ - X * X * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    rw [← sq_perp hX]
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [sub_eq_zero.1 h]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  have ang' : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ S * (X * ⟪x 6 - x 3, x 6 - x 3⟫) := hX ▸ ang
  have hE : 0 < ⟪x 4 - x 3, wv x b φ⟫ := by
    rw [inner_wv, hS, φe]
    linarith [mul_pos b0 nE]
  have hP : ⟪x 5 - x 3, wv x b φ⟫ < 0 := by
    rw [inner_wv, hX, φe, real_inner_comm (x 4 - x 3)]
    linarith [mul_le_mul_of_nonneg_left ang' b0.le]
  -- the directions of the tilts
  obtain ⟨M, hM⟩ : ∃ M : ℝ³, M = (x 5 - x 3) - X • (x 6 - x 3) := ⟨_, rfl⟩
  have Mg : ∀ τ : ℝ, ⟪x 6 - x 3, M + τ • (x 6 - x 3)⟫ = τ * ⟪x 6 - x 3, x 6 - x 3⟫ := fun τ => by
    rw [hM, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 5 - x 3), hX]; ring
  have nM : ∀ (n : ℝ³) (τ : ℝ), ⟪n, M + τ • (x 6 - x 3)⟫ = ⟪n, M⟫ + τ * ⟪n, x 6 - x 3⟫ := fun n τ => by rw [inner_add_right, real_inner_smul_right]
  have MV2 : ∀ τ : ℝ, ⟪V 2, M + τ • (x 6 - x 3)⟫ < 0 := fun τ => by
    rw [nM, hM, inner_sub_right, real_inner_smul_right, V2g]; linarith
  have neg : ∀ {n v : ℝ³}, 0 < ⟪-n, v⟫ → ⟪n, v⟫ < 0 := fun h => TwoWalls.neg_side' h
  have pos : ∀ {n v : ℝ³}, ⟪n, v⟫ < 0 → 0 < ⟪-n, v⟫ := fun h => by rw [inner_neg_left]; exact neg_pos.2 h
  have nz : ∀ {n v : ℝ³}, 0 < ⟪n, v⟫ → v ≠ 0 := fun h e => by rw [e, inner_zero_right] at h; exact lt_irrefl _ h
  have flip : ∀ {p q v : ℝ³}, 0 < ⟪q - p, v⟫ → ⟪p, v⟫ < ⟪q, v⟫ := lt_of_rise
  have rise : ∀ (p q v : ℝ³), ⟪p - q, v⟫ = ⟪p - x 3, v⟫ - ⟪q - x 3, v⟫ := fun p q v => by rw [← inner_sub_left, sub_sub_sub_cancel_right]
  -- `4`, `6`, `3`, `5` along the edge `36`
  -- step 1: `046` is not hidden at the foot
  have V4f : 0 ≤ (b + φ) * J - (1 - c - k) := by
    by_contra! hV4
    have φ0 : φ < 0 := by
      have h1 : (b + φ) * J < (r0 + b) * J := by linarith
      have h2 := lt_of_mul_lt_mul_right h1 J0.le
      have h3 : (b + φ) * J < J := by linarith [show 1 - c - k < J by linarith [Lb.Jc]]
      have h4 : b + φ < 1 := lt_of_mul_lt_mul_right (a := J) (by linarith) J0.le
      linarith
    have φr : φ < r0 := by
      have h1 : (b + φ) * J < (r0 + b) * J := by linarith
      linarith [lt_of_mul_lt_mul_right h1 J0.le]
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := val φ
    have v4neg : ⟪V 4, wv x b φ⟫ < 0 := neg_of_mul_neg_left (b := J) (v9 ▸ mul_neg_of_pos_of_neg Q40 hV4) J0.le
    have gz : ⟪x 6 - x 3, wv x b φ⟫ = 0 := by rw [hG, sub_self, zero_mul]
    obtain ⟨u, -, hu⟩ := exists_view ![-U 0, -U 1, -U 2, U 3, U 4, -V 0, -V 1, -V 2, V 3, -V 4, x 6 - x 3, (x 4 - x 3) - (x 6 - x 3), -(x 5 - x 3)] (wv x b φ) (M + (1 : ℝ) • (x 6 - x 3))
      (by
        intro j
        fin_cases j
        · exact .inl (pos (v0 ▸ mul_neg_of_pos_of_neg p00 uf0))
        · exact .inl (pos (v1 ▸ mul_neg_of_pos_of_neg p10 uf1))
        · exact .inl (pos (v2 ▸ mul_neg_of_pos_of_neg mφ q20))
        · exact .inl (show 0 < ⟪U 3, wv x b φ⟫ from v3 ▸ mul_pos_of_neg_of_neg φ0 q30)
        · have h1 := mul_nonneg (sub_nonneg.2 b1) p40.le
          have h2 := mul_nonneg_of_nonpos_of_nonpos φ0.le g40
          have h : 0 ≤ ⟪U 4, wv x b φ⟫ := v4 ▸ add_nonneg h1 h2
          rcases h.lt_or_eq with h | h
          · exact .inl h
          have g0' : g4 = 0 := (mul_eq_zero.1 (show φ * g4 = 0 by linarith)).resolve_left φ0.ne
          refine .inr ⟨h.symm, show 0 < ⟪U 4, M + (1 : ℝ) • (x 6 - x 3)⟫ from ?_⟩
          rw [nM, hM, inner_sub_right, real_inner_smul_right, U4g, g0']
          linarith [off' W.a4 5 3]
        · exact .inl (pos (v5 ▸ mul_neg_of_pos_of_neg Q00 (by linarith)))
        · exact .inl (pos (v6 ▸ mul_neg_of_neg_of_pos vf1 Q10))
        · refine .inr ⟨show ⟪-V 2, wv x b φ⟫ = 0 by rw [inner_neg_left, v7, neg_zero], pos (MV2 1)⟩
        · exact .inl (show 0 < ⟪V 3, wv x b φ⟫ from v8 ▸ q70)
        · exact .inl (pos v4neg)
        · refine .inr ⟨gz, show 0 < ⟪x 6 - x 3, M + (1 : ℝ) • (x 6 - x 3)⟫ by rw [Mg, one_mul]; exact G0⟩
        · refine .inl (show 0 < ⟪(x 4 - x 3) - (x 6 - x 3), wv x b φ⟫ by rw [inner_sub_left, gz, sub_zero]; exact hE)
        · refine .inl (show 0 < ⟪-(x 5 - x 3), wv x b φ⟫ by rw [inner_neg_left]; exact neg_pos.2 hP))
      isOpen_univ (Set.mem_univ _)
    have u0 : u ≠ 0 := nz (show 0 < ⟪V 3, u⟫ from hu 8)
    have ho : HasOutline x u ![5, 0, 4, 6, 3] := by
      refine outline_of W u0 _ ![4, 4, 8, 8, 3] ![0, 9, 9, 7, 2] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
      · fin_cases j
        exacts [hu 4, hu 4, hu 8, hu 8, hu 3]
      · fin_cases j
        exacts [neg (hu 0), neg (hu 9), neg (hu 9), neg (hu 7), neg (hu 2)]
    have QD : ⟪x 3, u⟫ < ⟪x 6, u⟫ := flip (hu 10)
    have EQ : ⟪x 6, u⟫ < ⟪x 4, u⟫ := flip (by
      have : (x 4 - x 3) - (x 6 - x 3) = x 4 - x 6 := sub_sub_sub_cancel_right _ _ _
      rw [← this]; exact hu 11)
    have DP : ⟪x 5, u⟫ < ⟪x 3, u⟫ := flip (by
      have : -(x 5 - x 3) = x 3 - x 5 := neg_sub _ _
      rw [← this]; exact hu 12)
    refine hL (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) ho 1 fun j j1 j2 => ?_)
    fin_cases j
    · have h : ⟪x 5, u⟫ < ⟪x 3, u⟫ := DP
      exact .inl h
    · exact absurd rfl j1
    · exact absurd rfl j2
    · exact .inl EQ
    · exact .inl QD
  -- step 3: `045` is not hidden at the foot
  have U4f : 0 ≤ (b - 1) * P4 + φ * g4 := by
    by_contra! hU4
    have φ0 : 0 < φ := by
      by_contra! h
      linarith [mul_nonneg_of_nonpos_of_nonpos h g40, mul_nonneg (sub_nonneg.2 b1) p40.le]
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := val φ
    have v4pos : 0 < ⟪V 4, wv x b φ⟫ := by
      have h1 : 0 < (b + φ) * J - (1 - c - k) := by
        have h2 := mul_pos (show 0 < b - 1 + φ by linarith) J0
        linarith [Lb.Jc]
      exact pos_of_mul_pos_left (v9 ▸ mul_pos Q40 h1) J0.le
    have gz : ⟪x 6 - x 3, wv x b φ⟫ = 0 := by rw [hG, sub_self, zero_mul]
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = |⟪V 0, M⟫| / Q0 + 1 := ⟨_, rfl⟩
    have τ0 : 0 < τ := hτ ▸ add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) Q00.le) one_pos
    have V0y : ⟪V 0, M + (-τ) • (x 6 - x 3)⟫ < 0 := by
      have e : τ * Q0 = |⟪V 0, M⟫| + Q0 := by rw [hτ, add_mul, one_mul, div_mul_cancel₀ _ Q00.ne']
      rw [nM, V0g]; linarith [le_abs_self ⟪V 0, M⟫]
    have V2y : 0 < ⟪-V 2, wv x b φ⟫ ∨ ⟪-V 2, wv x b φ⟫ = 0 ∧ 0 < ⟪-V 2, M + (-τ) • (x 6 - x 3)⟫ :=
      .inr ⟨by rw [inner_neg_left, v7, neg_zero], pos (MV2 _)⟩
    have gy : 0 < ⟪-(x 6 - x 3), wv x b φ⟫ ∨ ⟪-(x 6 - x 3), wv x b φ⟫ = 0 ∧ 0 < ⟪-(x 6 - x 3), M + (-τ) • (x 6 - x 3)⟫ :=
      .inr ⟨by rw [inner_neg_left, gz, neg_zero], by rw [inner_neg_left, Mg]; linarith [mul_pos τ0 G0]⟩
    have h0 : ⟪U 0, wv x b φ⟫ < 0 := v0 ▸ mul_neg_of_pos_of_neg p00 uf0
    have h1 : ⟪U 1, wv x b φ⟫ < 0 := v1 ▸ mul_neg_of_pos_of_neg p10 uf1
    have h2 : ⟪U 2, wv x b φ⟫ < 0 := v2 ▸ mul_neg_of_pos_of_neg mφ q20
    have h3 : ⟪U 3, wv x b φ⟫ < 0 := v3 ▸ mul_neg_of_pos_of_neg φ0 q30
    have h4 : ⟪U 4, wv x b φ⟫ < 0 := v4 ▸ hU4
    have h6 : ⟪V 1, wv x b φ⟫ < 0 := v6 ▸ mul_neg_of_neg_of_pos vf1 Q10
    have h8 : 0 < ⟪V 3, wv x b φ⟫ := v8 ▸ q70
    rcases le_or_gt φ r0 with φr | φr
    · have h5 : 0 < ⟪-V 0, wv x b φ⟫ ∨ ⟪-V 0, wv x b φ⟫ = 0 ∧ 0 < ⟪-V 0, M + (-τ) • (x 6 - x 3)⟫ := by
        rcases φr.lt_or_eq with h | h
        · exact .inl (pos (v5 ▸ mul_neg_of_pos_of_neg Q00 (by linarith)))
        · refine .inr ⟨by rw [inner_neg_left, v5, h, hr0]; ring, pos V0y⟩
      obtain ⟨u, -, hu⟩ := exists_view ![-U 0, -U 1, -U 2, -U 3, -U 4, -V 0, -V 1, -V 2, V 3, V 4, -(x 6 - x 3), x 4 - x 3] (wv x b φ) (M + (-τ) • (x 6 - x 3))
        (by
          intro j
          fin_cases j
          exacts [.inl (pos h0), .inl (pos h1), .inl (pos h2), .inl (pos h3), .inl (pos h4), h5, .inl (pos h6), V2y, .inl h8, .inl v4pos, gy, .inl hE])
        isOpen_univ (Set.mem_univ _)
      have u0 : u ≠ 0 := nz (show 0 < ⟪V 3, u⟫ from hu 8)
      have ho : HasOutline x u ![0, 4, 3, 6] := by
        refine outline_of W u0 _ ![9, 8, 8, 9] ![4, 3, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
        · fin_cases j
          exacts [hu 9, hu 8, hu 8, hu 9]
        · fin_cases j
          exacts [neg (hu 4), neg (hu 3), neg (hu 7), neg (hu 5)]
      have ED : ⟪x 3, u⟫ < ⟪x 4, u⟫ := flip (hu 11)
      have DQ : ⟪x 6, u⟫ < ⟪x 3, u⟫ := flip (by
        have : -(x 6 - x 3) = x 3 - x 6 := neg_sub _ _
        rw [← this]; exact hu 10)
      refine hL (LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) (by decide) ho 0 fun j j1 j2 => ?_)
      fin_cases j
      · exact absurd rfl j1
      · exact absurd rfl j2
      · exact .inl ED
      · exact .inl DQ
    · have h5 : 0 < ⟪V 0, wv x b φ⟫ := v5 ▸ mul_pos Q00 (by linarith)
      obtain ⟨Δ0, hΔ⟩ : ∃ z, z = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := ⟨_, rfl⟩
      have dG : ∀ r, det3 (x 3 - x 6) (x 4 - x 6) (wv x b r) = -Δ0 := fun r => by
        have e1 : x 3 - x 6 = -(x 6 - x 3) := by abel
        have e2 : x 4 - x 6 = (x 4 - x 3) - (x 6 - x 3) := by abel
        rw [e1, e2, wv, hΔ]; simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have oN : IsOpen {v | det3 (x 3 - x 6) (x 4 - x 6) v * Δ0 < 0} := by
        unfold det3
        exact isOpen_lt (by fun_prop) (by fun_prop)
      have wN : det3 (x 3 - x 6) (x 4 - x 6) (wv x b φ) * Δ0 < 0 := by
        rw [dG, neg_mul]; exact neg_neg_of_pos (mul_self_pos.2 (hΔ ▸ Δ))
      obtain ⟨u, uN, hu⟩ := exists_view ![-U 0, -U 1, -U 2, -U 3, -U 4, V 0, -V 1, -V 2, V 3, V 4, -(x 6 - x 3)] (wv x b φ) (M + (-τ) • (x 6 - x 3))
        (by
          intro j
          fin_cases j
          exacts [.inl (pos h0), .inl (pos h1), .inl (pos h2), .inl (pos h3), .inl (pos h4), .inl h5, .inl (pos h6), V2y, .inl h8, .inl v4pos, gy])
        oN wN
      change det3 (x 3 - x 6) (x 4 - x 6) u * Δ0 < 0 at uN
      have u0 : u ≠ 0 := nz (show 0 < ⟪V 3, u⟫ from hu 8)
      have ho : HasOutline x u ![6, 3, 4, 0, 1] := by
        refine outline_of W u0 _ ![8, 8, 9, 5, 5] ![7, 3, 4, 0, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
        · fin_cases j
          exacts [hu 8, hu 8, hu 9, hu 5, hu 5]
        · fin_cases j
          exacts [neg (hu 7), neg (hu 3), neg (hu 4), neg (hu 0), neg (hu 6)]
      -- the row `6` above `3`
      obtain ⟨α, hα⟩ : ∃ z : ℝ, z = J / i := ⟨_, rfl⟩
      have α1 : 1 < α := by rw [hα, one_lt_div i0]; exact iJ
      have αi : α * i = J := by rw [hα, div_mul_cancel₀ _ i0.ne']
      obtain ⟨lam, hlam⟩ : ∃ z : ℝ, z = c + α * d := ⟨_, rfl⟩
      have lam0 : 0 < lam := hlam ▸ add_pos c0 (mul_pos (one_pos.trans α1) d0)
      obtain ⟨σ, hσ⟩ : ∃ z : ℝ, z = α * f - k := ⟨_, rfl⟩
      have eσ : σ = α - 1 + lam * s0 := by rw [hσ, hlam]; linear_combination α * Lb.e2 - Lb.e1 - H * αi
      have fk : k < f := by
        refine lt_of_mul_lt_mul_left (a := 1 - J) ?_ (sub_pos.2 J1).le
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) k0.le) (sub_pos.1 Lb.La)
      have σ0 : 0 ≤ σ := by
        have f0 : 0 < f := k0.trans fk
        have := le_mul_of_one_le_left f0.le α1.le
        rw [hσ]; linarith
      have rel : lam • x (![6, 3, 4, 0, 1] 2) + α • x (![6, 3, 4, 0, 1] 4) =
          σ • x (![6, 3, 4, 0, 1] 0) + (lam * (1 - s0)) • x (![6, 3, 4, 0, 1] 1) + x (![6, 3, 4, 0, 1] 3) := by
        change lam • x 4 + α • x 1 = σ • x 6 + (lam * (1 - s0)) • x 3 + x 0
        have e0 : x 0 = x 3 + (x 0 - x 3) := by abel
        have e1 : x 1 = x 3 + (x 1 - x 3) := by abel
        have e4 : x 4 = x 3 + (x 4 - x 3) := by abel
        have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
        conv_lhs => rw [e1, e4, W.hB]
        conv_rhs => rw [e0, e6, W.hA]
        generalize x 5 - x 3 = p
        generalize x 4 - x 3 = e
        generalize x 6 - x 3 = g'
        match_scalars
        · linear_combination -eσ
        · linear_combination hlam
        · linear_combination αi
        · linear_combination -hσ
      have P := pentagonalOutlineInequalities 7 x ![6, 3, 4, 0, 1] σ (lam * (1 - s0)) lam α (by decide) σ0 (mul_nonneg lam0.le (sub_nonneg.2 S0.le))
        (by linear_combination -eσ) rel hL
      have hr : Function.Injective (![6, 3, 4, 0, 1] : Fin 5 → Fin 7) := by decide
      have inO : u ∈ {u | HasOutline x u ![6, 3, 4, 0, 1] ∧ ∃ y ∈ segment ℝ (x 6) (x 0), ∃ z ∈ segment ℝ (x 3) (x 1), ∃ t : ℝ, 0 < t ∧ y - z = t • u} := by
        refine ⟨ho, ?_⟩
        obtain ⟨s, hs⟩ := PentagonOutline.turns_of_outline (by decide) hr ho
        have A := PentagonOutline.areas hr hs
        refine PentagonOutline.crossing (s := s) (A 0 1 3 (by decide) (by decide)) (A 0 3 4 (by decide) (by decide)) (A 0 1 4 (by decide) (by decide)) (A 1 3 4 (by decide) (by decide)) ?_
        have h1 : 0 < s * det3 (x 3 - x 6) (x 4 - x 6) u := A 0 1 2 (by decide) (by decide)
        have h2 : s * Δ0 < 0 := by
          have h3 := mul_neg_of_pos_of_neg h1 uN
          have h4 : (s * Δ0) * det3 (x 3 - x 6) (x 4 - x 6) u ^ 2 < 0 := by linarith
          exact neg_of_mul_neg_left h4 (sq_nonneg _)
        have d2 : PentagonOutline.vol (x 6) (x 3) (x 0) (x 1) = (J * d + c * i) * Δ0 := by
          unfold PentagonOutline.vol
          have e1 : x 3 - x 6 = -(x 6 - x 3) := by abel
          have e2 : x 0 - x 6 = (x 0 - x 3) - (x 6 - x 3) := by abel
          have e3 : x 1 - x 6 = (x 1 - x 3) - (x 6 - x 3) := by abel
          rw [e1, e2, e3, W.hA, W.hB, hΔ]; simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        change s * PentagonOutline.vol (x 6) (x 3) (x 0) (x 1) < 0
        rw [d2]
        have := mul_neg_of_pos_of_neg (add_pos (mul_pos J0 d0) (mul_pos c0 i0)) h2
        linarith
      have R : 0 ≤ ⟪u, x 6 - x 3⟫ := (P _ (.inl rfl)).2 _ (subset_closure inO)
      have h9 : 0 < ⟪-(x 6 - x 3), u⟫ := hu 10
      rw [inner_neg_left, real_inner_comm] at h9
      linarith
  -- step 4: the outlines at the stopped view
  by_contra! hAQ
  obtain ⟨ρ, hρ⟩ : ∃ r, r = min φ r0 := ⟨_, rfl⟩
  rw [← hρ] at hAQ
  have ρφ : ρ ≤ φ := hρ ▸ min_le_left _ _
  have ρr : ρ ≤ r0 := hρ ▸ min_le_right _ _
  have mρ : 0 < m + ρ := by
    rcases min_choice φ r0 with h | h
    · rw [hρ, h]; exact mφ
    · rw [hρ, h]; exact mr0
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := val ρ
  have h0 : ⟪U 0, wv x b ρ⟫ < 0 := by
    refine v0 ▸ mul_neg_of_pos_of_neg p00 ?_
    linarith [mul_le_mul_of_nonneg_left ρφ g0.le]
  have h1 : ⟪U 1, wv x b ρ⟫ < 0 := by
    refine v1 ▸ mul_neg_of_pos_of_neg p10 ?_
    linarith [mul_le_mul_of_nonneg_left ρφ G10.le]
  have h2 : ⟪U 2, wv x b ρ⟫ < 0 := v2 ▸ mul_neg_of_pos_of_neg mρ q20
  have h6 : ⟪V 1, wv x b ρ⟫ < 0 := v6 ▸ mul_neg_of_neg_of_pos (by linarith) Q10
  have h8 : 0 < ⟪V 3, wv x b ρ⟫ := v8 ▸ q70
  have U4ρ : 0 ≤ ⟪U 4, wv x b ρ⟫ := by
    rw [v4]; linarith [mul_le_mul_of_nonpos_right ρφ g40]
  have V0ρ : ⟪V 0, wv x b ρ⟫ ≤ 0 := v5 ▸ mul_nonpos_of_nonneg_of_nonpos Q00.le (by linarith)
  have V4ρ : 0 ≤ (b + ρ) * J - (1 - c - k) := by
    rcases min_choice φ r0 with h | h
    · rw [hρ, h]; exact V4f
    · rw [hρ, h]; linarith
  have Gρ : ⟪x 6 - x 3, wv x b ρ⟫ ≤ 0 := hG ρ ▸ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ρφ) G0.le
  -- the direction of the tilt
  obtain ⟨y, yV2, yg, yV4, yV0, yU4, yU3⟩ : ∃ y : ℝ³, ⟪V 2, y⟫ < 0 ∧ ⟪x 6 - x 3, y⟫ < 0 ∧ (⟪V 4, wv x b ρ⟫ = 0 → 0 < ⟪V 4, y⟫) ∧ (⟪V 0, wv x b ρ⟫ = 0 → ⟪V 0, y⟫ < 0) ∧
      (⟪U 4, wv x b ρ⟫ = 0 → 0 < ⟪U 4, y⟫) ∧ (⟪U 3, wv x b ρ⟫ = 0 → 0 < ⟪U 3, y⟫) := by
    rcases V4ρ.lt_or_eq with hV4 | hV4
    · have v4pos : 0 < ⟪V 4, wv x b ρ⟫ := pos_of_mul_pos_left (v9 ▸ mul_pos Q40 hV4) J0.le
      obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = |⟪V 0, M⟫| / Q0 + |⟪U 4, M⟫| / (-g4) + |⟪U 3, M⟫| / (-q3) + 1 := ⟨_, rfl⟩
      have n0 : 0 ≤ |⟪V 0, M⟫| / Q0 := div_nonneg (abs_nonneg _) Q00.le
      have n4 : 0 ≤ |⟪U 4, M⟫| / (-g4) := div_nonneg (abs_nonneg _) (neg_nonneg.2 g40)
      have n3 : 0 ≤ |⟪U 3, M⟫| / (-q3) := div_nonneg (abs_nonneg _) (neg_nonneg.2 q30.le)
      have τ0 : 0 < τ := by rw [hτ]; linarith
      refine ⟨M + (-τ) • (x 6 - x 3), MV2 _, by rw [Mg]; linarith [mul_pos τ0 G0], fun h => absurd h v4pos.ne', fun _ => ?_, fun h => ?_, fun _ => ?_⟩
      · have e : |⟪V 0, M⟫| / Q0 * Q0 = |⟪V 0, M⟫| := div_mul_cancel₀ _ Q00.ne'
        have h := mul_lt_mul_of_pos_right (show |⟪V 0, M⟫| / Q0 < τ by rw [hτ]; linarith) Q00
        rw [nM, V0g]; linarith [le_abs_self ⟪V 0, M⟫]
      · rcases g40.lt_or_eq with g4n | g4z
        swap
        · rw [nM, hM, inner_sub_right, real_inner_smul_right, U4g, g4z]
          linarith [off' W.a4 5 3]
        have e : |⟪U 4, M⟫| / (-g4) * (-g4) = |⟪U 4, M⟫| := div_mul_cancel₀ _ (neg_pos.2 g4n).ne'
        have h := mul_lt_mul_of_pos_right (show |⟪U 4, M⟫| / (-g4) < τ by rw [hτ]; linarith) (neg_pos.2 g4n)
        rw [nM, U4g]; linarith [neg_abs_le ⟪U 4, M⟫]
      · have e : |⟪U 3, M⟫| / (-q3) * (-q3) = |⟪U 3, M⟫| := div_mul_cancel₀ _ (neg_pos.2 q30).ne'
        have h := mul_lt_mul_of_pos_right (show |⟪U 3, M⟫| / (-q3) < τ by rw [hτ]; linarith) (neg_pos.2 q30)
        rw [nM, U3g]; linarith [neg_abs_le ⟪U 3, M⟫]
    · have ρf : ρ = φ := by
        rcases min_choice φ r0 with h | h
        · rw [hρ, h]
        · exfalso
          rw [hρ, h] at hV4
          linarith
      have ρr' : ρ < r0 := by
        have h : (b + ρ) * J < (r0 + b) * J := by linarith
        linarith [lt_of_mul_lt_mul_right h J0.le]
      have ρ0 : ρ < 0 := by
        have h3 : (b + ρ) * J < J := by linarith [show 1 - c - k < J by linarith [Lb.Jc]]
        have h4 : b + ρ < 1 := lt_of_mul_lt_mul_right (a := J) (by linarith) J0.le
        linarith
      obtain ⟨I, hI⟩ : ∃ I : ℝ, I * J = 1 - c - k := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
      have Iφ : I = b + φ := mul_right_cancel₀ J0.ne' (by rw [hI, ← ρf]; linarith)
      have IX : X < I := by
        have h := mul_pos b0 (sub_pos.2 S1)
        rw [Iφ, φe]; linarith
      have V4p' : ⟪V 4, x 5 - x 3⟫ = I * Q4 := mul_right_cancel₀ J0.ne' (by rw [V4p, ← hI]; ring)
      refine ⟨(x 5 - x 3) - ((I + X) / 2) • (x 6 - x 3), ?_, ?_, fun _ => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [inner_sub_right, real_inner_smul_right, V2g, mul_zero, sub_zero]; exact V2p
      · rw [inner_sub_right, real_inner_smul_right, real_inner_comm (x 5 - x 3), hX]
        have := mul_pos (show 0 < (I - X) / 2 by linarith) G0
        linarith
      · rw [inner_sub_right, real_inner_smul_right, V4g, V4p']
        have := mul_pos (show 0 < (I - X) / 2 by linarith) Q40
        linarith
      · rw [v5] at h
        have := mul_neg_of_pos_of_neg Q00 (show b * s0 - H + ρ < 0 by linarith)
        linarith
      · rw [v4] at h
        have h1 := mul_nonneg (sub_nonneg.2 b1) p40.le
        have h2 := mul_nonneg_of_nonpos_of_nonpos ρ0.le g40
        have g0' : g4 = 0 := (mul_eq_zero.1 (show ρ * g4 = 0 by linarith)).resolve_left ρ0.ne
        rw [inner_sub_right, real_inner_smul_right, U4g, g0']
        linarith [off' W.a4 5 3]
      · rw [v3] at h
        have := mul_pos_of_neg_of_neg ρ0 q30
        linarith
  have c2 : 0 < ⟪-V 2, wv x b ρ⟫ ∨ ⟪-V 2, wv x b ρ⟫ = 0 ∧ 0 < ⟪-V 2, y⟫ := .inr ⟨by rw [inner_neg_left, v7, neg_zero], pos yV2⟩
  have c4 : 0 < ⟪U 4, wv x b ρ⟫ ∨ ⟪U 4, wv x b ρ⟫ = 0 ∧ 0 < ⟪U 4, y⟫ := U4ρ.lt_or_eq.imp id fun e => ⟨e.symm, yU4 e.symm⟩
  have c5 : 0 < ⟪-V 0, wv x b ρ⟫ ∨ ⟪-V 0, wv x b ρ⟫ = 0 ∧ 0 < ⟪-V 0, y⟫ := by
    rcases V0ρ.lt_or_eq with e | e
    · exact .inl (pos e)
    · exact .inr ⟨by rw [inner_neg_left, e, neg_zero], pos (yV0 e)⟩
  have c9 : 0 < ⟪V 4, wv x b ρ⟫ ∨ ⟪V 4, wv x b ρ⟫ = 0 ∧ 0 < ⟪V 4, y⟫ := by
    have h : 0 ≤ ⟪V 4, wv x b ρ⟫ := nonneg_of_mul_nonneg_left (v9 ▸ mul_nonneg Q40.le V4ρ) J0
    exact h.lt_or_eq.imp id fun e => ⟨e.symm, yV4 e.symm⟩
  have cg : 0 < ⟪-(x 6 - x 3), wv x b ρ⟫ ∨ ⟪-(x 6 - x 3), wv x b ρ⟫ = 0 ∧ 0 < ⟪-(x 6 - x 3), y⟫ := by
    rcases Gρ.lt_or_eq with e | e
    · exact .inl (pos e)
    · exact .inr ⟨by rw [inner_neg_left, e, neg_zero], pos yg⟩
  have cA : 0 < ⟪x 6 - x 0, wv x b ρ⟫ := by
    rw [real_inner_comm, ← neg_sub (x 0), inner_neg_left] at *
    rw [inner_neg_right, real_inner_comm]; linarith
  have finishQ : ∀ u : ℝ³, 0 < ⟪-(x 6 - x 3), u⟫ → ⟪x 6, u⟫ < ⟪x 3, u⟫ := fun u h => flip (by rwa [neg_sub] at h)
  rcases le_or_gt ρ 0 with ρ0 | ρ0
  · have c3 : 0 < ⟪U 3, wv x b ρ⟫ ∨ ⟪U 3, wv x b ρ⟫ = 0 ∧ 0 < ⟪U 3, y⟫ := by
      have h : 0 ≤ ⟪U 3, wv x b ρ⟫ := v3 ▸ mul_nonneg_of_nonpos_of_nonpos ρ0 q30.le
      exact h.lt_or_eq.imp id fun e => ⟨e.symm, yU3 e.symm⟩
    obtain ⟨u, -, hu⟩ := exists_view ![-U 0, -U 1, -U 2, U 3, U 4, -V 0, -V 1, -V 2, V 3, V 4, -(x 6 - x 3), x 6 - x 0] (wv x b ρ) y
      (by
        intro j
        fin_cases j
        exacts [.inl (pos h0), .inl (pos h1), .inl (pos h2), c3, c4, c5, .inl (pos h6), c2, .inl h8, c9, cg, .inl cA])
      isOpen_univ (Set.mem_univ _)
    have u0 : u ≠ 0 := nz (show 0 < ⟪V 3, u⟫ from hu 8)
    have ho : HasOutline x u ![0, 5, 3, 6] := by
      refine outline_of W u0 _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
      · fin_cases j
        exacts [hu 4, hu 3, hu 8, hu 9]
      · fin_cases j
        exacts [neg (hu 0), neg (hu 2), neg (hu 7), neg (hu 5)]
    have DQ : ⟪x 6, u⟫ < ⟪x 3, u⟫ := finishQ u (hu 10)
    have QA : ⟪x 0, u⟫ < ⟪x 6, u⟫ := flip (hu 11)
    refine hL (LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) (by decide) ho 1 fun j j1 j2 => ?_)
    fin_cases j
    · exact .inl QA
    · exact absurd rfl j1
    · exact absurd rfl j2
    · exact .inl DQ
  · have h3 : ⟪U 3, wv x b ρ⟫ < 0 := v3 ▸ mul_neg_of_pos_of_neg ρ0 q30
    obtain ⟨Δ0, hΔ⟩ : ∃ z, z = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := ⟨_, rfl⟩
    have oN : IsOpen {v | 0 < det3 (x 4 - x 5) (x 3 - x 5) v * Δ0} := by
      unfold det3
      exact isOpen_lt (by fun_prop) (by fun_prop)
    have wN : 0 < det3 (x 4 - x 5) (x 3 - x 5) (wv x b ρ) * Δ0 := by
      have e1 : x 4 - x 5 = (x 4 - x 3) - (x 5 - x 3) := by abel
      have e2 : x 3 - x 5 = -(x 5 - x 3) := by abel
      have e : det3 (x 4 - x 5) (x 3 - x 5) (wv x b ρ) = ρ * Δ0 := by
        rw [e1, e2, wv, hΔ]; simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e, mul_assoc]; exact mul_pos ρ0 (mul_self_pos.2 (hΔ ▸ Δ))
    obtain ⟨u, uN, hu⟩ := exists_view ![-U 0, -U 1, -U 2, -U 3, U 4, -V 0, -V 1, -V 2, V 3, V 4, -(x 6 - x 3), x 6 - x 0] (wv x b ρ) y
      (by
        intro j
        fin_cases j
        exacts [.inl (pos h0), .inl (pos h1), .inl (pos h2), .inl (pos h3), c4, c5, .inl (pos h6), c2, .inl h8, c9, cg, .inl cA])
      oN wN
    change 0 < det3 (x 4 - x 5) (x 3 - x 5) u * Δ0 at uN
    have u0 : u ≠ 0 := nz (show 0 < ⟪V 3, u⟫ from hu 8)
    have ho : HasOutline x u ![0, 5, 4, 3, 6] := by
      refine outline_of W u0 _ ![4, 4, 8, 8, 9] ![0, 3, 3, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
      · fin_cases j
        exacts [hu 4, hu 4, hu 8, hu 8, hu 9]
      · fin_cases j
        exacts [neg (hu 0), neg (hu 3), neg (hu 3), neg (hu 7), neg (hu 5)]
    -- the row `4` above `5`
    have EP : ⟪x 5, u⟫ < ⟪x 4, u⟫ := by
      have u0' : -u ≠ 0 := neg_ne_zero.2 u0
      have negv : ∀ {n : ℝ³}, ⟪n, u⟫ < 0 → 0 < ⟪n, -u⟫ := fun h => by rw [inner_neg_right]; exact neg_pos.2 h
      have negh : ∀ {n : ℝ³}, 0 < ⟪n, u⟫ → ⟪n, -u⟫ < 0 := fun h => by rw [inner_neg_right]; exact neg_neg_of_pos h
      have ho' : HasOutline x (-u) ![5, 4, 3, 6, 0] := by
        refine outline_of W u0' _ ![3, 3, 7, 5, 0] ![4, 8, 8, 9, 4] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
        · fin_cases j
          exacts [negv (neg (hu 3)), negv (neg (hu 3)), negv (neg (hu 7)), negv (neg (hu 5)), negv (neg (hu 0))]
        · fin_cases j
          exacts [negh (hu 4), negh (hu 8), negh (hu 8), negh (hu 9), negh (hu 4)]
      have dA : 0 < J + c + k - 1 := by linarith [Lb.Jc]
      have rel : ((J + c + k - 1) / k) • x (![5, 4, 3, 6, 0] 2) + (1 / k) • x (![5, 4, 3, 6, 0] 4) =
          (J / k) • x (![5, 4, 3, 6, 0] 0) + (c / k) • x (![5, 4, 3, 6, 0] 1) + x (![5, 4, 3, 6, 0] 3) := by
        change ((J + c + k - 1) / k) • x 3 + (1 / k) • x 0 = (J / k) • x 5 + (c / k) • x 4 + x 6
        have e0 : x 0 = x 3 + (x 0 - x 3) := by abel
        have e4 : x 4 = x 3 + (x 4 - x 3) := by abel
        have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
        have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
        conv_lhs => rw [e0, W.hA]
        conv_rhs => rw [e4, e5, e6]
        have k1 := k0.ne'
        generalize x 5 - x 3 = p
        generalize x 4 - x 3 = e
        generalize x 6 - x 3 = g'
        match_scalars <;> field_simp
        ring
      have P := pentagonalOutlineInequalities 7 x ![5, 4, 3, 6, 0] (J / k) (c / k) ((J + c + k - 1) / k) (1 / k) (by decide) (div_nonneg J0.le k0.le) (div_nonneg c0.le k0.le)
        (by field_simp; ring) rel hL
      have hr : Function.Injective (![5, 4, 3, 6, 0] : Fin 5 → Fin 7) := by decide
      have inO : -u ∈ {u | HasOutline x u ![5, 4, 3, 6, 0] ∧ ∃ y ∈ segment ℝ (x 5) (x 6), ∃ z ∈ segment ℝ (x 4) (x 0), ∃ t : ℝ, 0 < t ∧ y - z = t • u} := by
        refine ⟨ho', ?_⟩
        obtain ⟨s, hs⟩ := PentagonOutline.turns_of_outline (by decide) hr ho'
        have A := PentagonOutline.areas hr hs
        refine PentagonOutline.crossing (s := s) (A 0 1 3 (by decide) (by decide)) (A 0 3 4 (by decide) (by decide)) (A 0 1 4 (by decide) (by decide)) (A 1 3 4 (by decide) (by decide)) ?_
        have h1 : 0 < s * det3 (x 4 - x 5) (x 3 - x 5) (-u) := A 0 1 2 (by decide) (by decide)
        have e : det3 (x 4 - x 5) (x 3 - x 5) (-u) = -det3 (x 4 - x 5) (x 3 - x 5) u := by simp only [det3, PiLp.neg_apply]; ring
        rw [e] at h1
        have h2 : s * Δ0 < 0 := by
          have h3 := mul_pos h1 uN
          have h4 : (s * Δ0) * det3 (x 4 - x 5) (x 3 - x 5) u ^ 2 < 0 := by linarith
          exact neg_of_mul_neg_left h4 (sq_nonneg _)
        have d2 : PentagonOutline.vol (x 5) (x 4) (x 6) (x 0) = (J + c + k - 1) * Δ0 := by
          unfold PentagonOutline.vol
          have e1 : x 4 - x 5 = (x 4 - x 3) - (x 5 - x 3) := by abel
          have e2 : x 6 - x 5 = (x 6 - x 3) - (x 5 - x 3) := by abel
          have e3 : x 0 - x 5 = (x 0 - x 3) - (x 5 - x 3) := by abel
          rw [e1, e2, e3, W.hA, hΔ]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        change s * PentagonOutline.vol (x 5) (x 4) (x 6) (x 0) < 0
        rw [d2]
        have := mul_neg_of_pos_of_neg dA h2
        linarith
      have R : 0 < ⟪-u, x 5 - x 4⟫ := (P _ (.inl rfl)).1 _ inO
      refine flip ?_
      rw [inner_neg_left, ← inner_neg_right, neg_sub, real_inner_comm] at R
      exact R
    have DQ : ⟪x 6, u⟫ < ⟪x 3, u⟫ := finishQ u (hu 10)
    have QA : ⟪x 0, u⟫ < ⟪x 6, u⟫ := flip (hu 11)
    refine hL (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) ho 2 fun j j1 j2 => ?_)
    fin_cases j
    · exact .inl QA
    · exact .inr EP
    · exact absurd rfl j1
    · exact absurd rfl j2
    · exact .inl DQ

/-! ### The theorem -/

/-- The inequality in the two variables `x`, `z`. -/
def Margin (a b m i d f J c k H s0 s1 : ℝ) : Prop :=
  ∀ X Z S : ℝ, b * S = m + X - a * Z → 0 ≤ X → X ≤ Z → Z < 1 → 0 < Z → s1 ≤ S → S ≤ s0 → a * Z - X < a - 1 →
    max (c * (1 - i) - d * J) 0 * (a ^ 2 * Z * (1 - Z)) + (1 - i + d / b) * b * max 0 (a * Z - m - (H - b * s0)) * (1 - J * X - c * S - k) <
      (b * J + c) * (a * Z * (f - d / b * m + d / b * (a * Z - X) - (1 - i) * X))

/-- **The last step, for numbers.** `D` is the squared height of `2` beside the edge `36`, `Jp` its product with that of `5`, and `row`, `stop` are the row at the view from `5` to `1` and the stopped wall. -/
theorem last {j q b c d J D Jp T Y G δ Z C : ℝ} (j0 : 0 < j) (q0 : 0 < q) (m0 : 0 < b * J + c) (qb : q * b = d) (D0 : 0 ≤ D)
    (row : 0 ≤ (j + q) * Jp - q * D - T * Y * G) (stop : (b * J + c) * Jp ≤ c * D + b * δ * Z * G) (hD : D ≤ C * G)
    (le : max (c * j - d * J) 0 * C + (j + q) * b * δ * Z < (b * J + c) * (T * Y)) (G0 : 0 < G) : False := by
  have h1 := mul_le_mul_of_nonneg_left (show q * D + T * Y * G ≤ (j + q) * Jp by linarith) m0.le
  have h2 := mul_le_mul_of_nonneg_left stop (add_pos j0 q0).le
  have h3 := mul_le_mul_of_nonneg_right (le_max_left (c * j - d * J) 0) D0
  have h4 := mul_le_mul_of_nonneg_left hD (le_max_right (c * j - d * J) 0)
  have h5 := mul_lt_mul_of_pos_right le G0
  have e : (j + q) * (c * D) - (b * J + c) * (q * D) = (c * j - d * J) * D := by rw [← qb]; ring
  linarith

/-- The theorem with the two rows of the view along the side `01` as hypotheses. -/
theorem solid_of_rows (W : Ring x U V a b m i d f J c k) (Lb : Label a b m i d f J c k H s0 s1) (S38 : b * s0 ≤ H + m) (eqrow : b * s0 = H + m → 0 ≤ ⟪wv x b (-m), x 0 - x 6⟫) (km : J * m < k) (fd : (1 - i) * (1 - c - k) < J * (f - d))
    (le : Margin a b m i d f J c k H s0 s1) (hL : ¬ IsLocallyRupert (univ.image x)) (r1 : 0 ≤ ⟪x 2 - x 3, (x 6 - x 3) - (x 2 - x 3)⟫) (r2 : 0 ≤ ⟪x 2 - x 3, (x 5 - x 3) - (x 2 - x 3)⟫) : False := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have i1 : i < 1 := iJ.trans J1
  have J0 : 0 < J := i0.trans iJ
  have ev := W.ev
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  obtain ⟨X, hX⟩ : ∃ X, ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, ⟪x 2 - x 3, x 6 - x 3⟫ = Z * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨S, hS⟩ : ∃ S, ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨⟨X0, XZ, Z0, s1S, Ss, ang⟩, -⟩ := heights W Lb hL hX hZ hS
  have bS : b * S = m + X - a * Z := by
    have e := (ev (x 6 - x 3)).1
    rw [real_inner_comm, hX, real_inner_comm (x 2 - x 3), hZ, real_inner_comm (x 4 - x 3), hS] at e
    have : (b * S - (m + X - a * Z)) * ⟪x 6 - x 3, x 6 - x 3⟫ = 0 := by linear_combination -e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right G0.ne')
  -- the perpendicular parts `M` of `5` and `N` of `2`
  have nC : 0 < ⟪x 2 - x 3, x 2 - x 3⟫ - Z * Z * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    rw [← sq_perp hZ]
    refine real_inner_self_pos.2 fun h => Δ ?_
    have e : x 5 - x 3 = (a * Z - m) • (x 6 - x 3) + b • (x 4 - x 3) := by
      rw [W.hm, sub_eq_zero.1 h]; module
    rw [e]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [inner_sub_right, hZ] at r1
  rw [inner_sub_right] at r2
  have Z1 : Z < 1 := by
    have : 0 < Z * (1 - Z) * ⟪x 6 - x 3, x 6 - x 3⟫ := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right (pos_of_mul_pos_left this G0.le) Z0.le)
  obtain ⟨M, hM⟩ : ∃ M : ℝ³, M = (x 5 - x 3) - X • (x 6 - x 3) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ³, N = a • ((x 2 - x 3) - Z • (x 6 - x 3)) := ⟨_, rfl⟩
  have Mg : ⟪M, x 6 - x 3⟫ = 0 := by rw [hM, inner_sub_left, real_inner_smul_left, hX, sub_self]
  have Ng : ⟪N, x 6 - x 3⟫ = 0 := by rw [hN, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hZ, sub_self, mul_zero]
  have gM : ⟪x 6 - x 3, M⟫ = 0 := by rw [real_inner_comm, Mg]
  have gN : ⟪x 6 - x 3, N⟫ = 0 := by rw [real_inner_comm, Ng]
  have ep : x 5 - x 3 = M + X • (x 6 - x 3) := by rw [hM]; module
  have eC : a • (x 2 - x 3) = N + (a * Z) • (x 6 - x 3) := by rw [hN]; module
  have ee : x 4 - x 3 = b⁻¹ • (M - N) + S • (x 6 - x 3) := by
    have h : b • (x 4 - x 3) = (M - N) + (b * S) • (x 6 - x 3) := by
      have h1 : b • (x 4 - x 3) = (x 5 - x 3) - a • (x 2 - x 3) + m • (x 6 - x 3) := by rw [W.hm]; module
      rw [h1, eC, ep, bS]; module
    rw [← inv_smul_smul₀ b0.ne' (x 4 - x 3), h, smul_add, mul_smul, inv_smul_smul₀ b0.ne']
  have dN : ⟪N, N⟫ = a ^ 2 * (⟪x 2 - x 3, x 2 - x 3⟫ - Z * Z * ⟪x 6 - x 3, x 6 - x 3⟫) := by
    rw [hN, real_inner_smul_left, real_inner_smul_right, sq_perp hZ]; ring
  have dM : ⟪M, M⟫ = ⟪x 5 - x 3, x 5 - x 3⟫ - X * X * ⟪x 6 - x 3, x 6 - x 3⟫ := by rw [hM, sq_perp hX]
  have NM : ⟪N, M⟫ = a * (⟪x 2 - x 3, x 5 - x 3⟫ - X * Z * ⟪x 6 - x 3, x 6 - x 3⟫) := by
    rw [hN, real_inner_smul_left, inner_sub_left, real_inner_smul_left, gM, mul_zero, sub_zero, hM, inner_sub_right, real_inner_smul_right, hZ]
    ring
  have MN : ⟪M, N⟫ = ⟪N, M⟫ := real_inner_comm _ _
  have N0 : 0 < ⟪N, N⟫ := dN ▸ mul_pos (pow_pos a0 2) nC
  have M0 : 0 < ⟪M, M⟫ := by
    rw [dM, ← sq_perp hX]
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [sub_eq_zero.1 h]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  -- the four facts about `D0`, `J0`, `L0`
  have D1 : ⟪N, N⟫ ≤ a ^ 2 * Z * (1 - Z) * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    have := mul_le_mul_of_nonneg_left (show ⟪x 2 - x 3, x 2 - x 3⟫ - Z * Z * ⟪x 6 - x 3, x 6 - x 3⟫ ≤ Z * (1 - Z) * ⟪x 6 - x 3, x 6 - x 3⟫ by linarith) (sq_nonneg a)
    rw [dN]; linarith
  have J2 : ⟪N, N⟫ + a ^ 2 * Z * (Z - X) * ⟪x 6 - x 3, x 6 - x 3⟫ ≤ a * ⟪N, M⟫ := by
    have := mul_le_mul_of_nonneg_left (show ⟪x 2 - x 3, x 2 - x 3⟫ ≤ ⟪x 2 - x 3, x 5 - x 3⟫ by linarith) (sq_nonneg a)
    rw [dN, NM]; linarith
  have LJ : ⟪M, M⟫ ≤ ⟪N, M⟫ := by
    have h : ⟪M, b • (x 4 - x 3)⟫ ≤ ⟪M, (b * S) • (x 6 - x 3)⟫ := by
      rw [real_inner_smul_right, real_inner_smul_right, Mg, mul_zero]
      refine mul_nonpos_of_nonneg_of_nonpos b0.le ?_
      rw [hM, inner_sub_left, real_inner_smul_left, real_inner_comm (x 4 - x 3) (x 5 - x 3), real_inner_comm (x 4 - x 3) (x 6 - x 3), hS]
      linarith [hX ▸ ang]
    rw [ee, smul_add, smul_inv_smul₀ b0.ne', mul_smul, inner_add_right, inner_sub_right] at h
    linarith
  have JD : ⟪N, M⟫ < ⟪N, N⟫ := by
    have h : 0 < ⟪M - N, M - N⟫ := by
      refine real_inner_self_pos.2 fun h => Δ ?_
      rw [ee, h, ep, sub_eq_zero.1 h]; simp only [det3, smul_zero, zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [inner_sub_left, inner_sub_right, inner_sub_right, MN] at h
    linarith
  -- `a Z - X < a - 1`
  have aZ : a * Z - X < a - 1 := by
    have h1 : a * ⟪N, M⟫ < a * ⟪N, N⟫ := mul_lt_mul_of_pos_left JD a0
    have h2 : 0 ≤ a ^ 2 * Z * (Z - X) * ⟪x 6 - x 3, x 6 - x 3⟫ := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg a) Z0.le) (sub_nonneg.2 XZ)) G0.le
    have a1 : 1 < a := by
      have : 0 < (a - 1) * ⟪N, N⟫ := by linarith
      exact sub_pos.1 (pos_of_mul_pos_left this N0.le)
    have h3 := mul_le_mul_of_nonneg_left D1 (sub_pos.2 a1).le
    have h4 : (a ^ 2 * Z * ⟪x 6 - x 3, x 6 - x 3⟫) * (Z - X) < (a ^ 2 * Z * ⟪x 6 - x 3, x 6 - x 3⟫) * ((a - 1) * (1 - Z)) := by linarith
    have := lt_of_mul_lt_mul_left h4 (mul_nonneg (mul_nonneg (sq_nonneg a) Z0.le) G0.le)
    linarith
  -- the row at the view from `5` to `1`
  have row := row_apices W Lb.La km Lb.Jc Lb.b1 fd hL
  have eB : x 1 - x 5 = -((1 - i + d / b) • M - (d / b) • N - (f - d / b * m + d / b * (a * Z - X) - (1 - i) * X) • (x 6 - x 3)) := by
    have eS : S = (m + X - a * Z) / b := by rw [← bS, mul_div_cancel_left₀ _ b0.ne']
    have e : x 1 - x 5 = (x 1 - x 3) - (x 5 - x 3) := by abel
    rw [e, W.hB, ee, ep, eS]
    have b1 := b0.ne'
    match_scalars <;> field_simp <;> ring
  have eC' : x 3 - x 2 = -(a⁻¹ • (N + (a * Z) • (x 6 - x 3))) := by rw [← eC, inv_smul_smul₀ a0.ne', neg_sub]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = f - d / b * m + d / b * (a * Z - X) - (1 - i) * X := ⟨_, rfl⟩
  have row' : 0 ≤ (1 - i + d / b) * ⟪N, M⟫ - d / b * ⟪N, N⟫ - a * Z * Y * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    rw [eB, eC', inner_neg_neg, real_inner_smul_right, ← hY] at row
    have h := nonneg_of_mul_nonneg_right row (inv_pos.2 a0)
    generalize x 6 - x 3 = g at h Ng Mg gN ⊢
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, Ng, Mg, gN, MN] at h
    linarith
  -- the stopped wall
  have foot : ⟪wv x b (X - b * S), x 6 - x 3⟫ = 0 := by
    rw [wv, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hS, hX]; ring
  have z1 : ⟪x 2 - x 3, x 6 - x 3⟫ < ⟪x 6 - x 3, x 6 - x 3⟫ := hZ ▸ mul_lt_of_lt_one_left G0 Z1
  have st := wall W Lb S38 hL eqrow z1 foot
  have eφ : X - b * S = a * Z - m := by rw [bS]; ring
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = max 0 (a * Z - m - (H - b * s0)) := ⟨_, rfl⟩
  have emin : min (X - b * S) (H - b * s0) = a * Z - m - δ := by
    rw [eφ, hδ]
    rcases le_total (a * Z - m) (H - b * s0) with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.2 h), sub_zero]
    · rw [min_eq_right h, max_eq_right (sub_nonneg.2 h)]; ring
  have ew : wv x b (a * Z - m - δ) = -N - δ • (x 6 - x 3) := by
    have eS : S = (m + X - a * Z) / b := by rw [← bS, mul_div_cancel_left₀ _ b0.ne']
    rw [wv, ee, ep, eS]
    have b1 := b0.ne'
    match_scalars <;> field_simp <;> ring
  have eA : x 0 - x 6 = (J + c / b) • M - (c / b) • N - (1 - J * X - c * S - k) • (x 6 - x 3) := by
    have e : x 0 - x 6 = (x 0 - x 3) - (x 6 - x 3) := by abel
    rw [e, W.hA, ee, ep]
    have b1 := b0.ne'
    match_scalars <;> field_simp <;> ring
  rw [emin, ew, eA] at st
  have stop : (b * J + c) * ⟪N, M⟫ ≤ c * ⟪N, N⟫ + b * δ * (1 - J * X - c * S - k) * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    generalize x 6 - x 3 = g at st Ng gM gN ⊢
    simp only [inner_sub_left, inner_neg_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, Ng, gM, gN] at st
    have h := mul_nonneg b0.le st
    have b1 := b0.ne'
    have e : ∀ p q : ℝ, b * ((J + c / b) * p - c / b * q) = (b * J + c) * p - c * q := fun p q => by field_simp
    have e' := e ⟪N, M⟫ ⟪N, N⟫
    linear_combination h - e'
  have h := le X Z S bS X0 XZ Z1 Z0 s1S Ss aZ
  rw [← hδ, ← hY] at h
  exact last (j := 1 - i) (q := d / b) (b := b) (c := c) (d := d) (J := J) (C := a ^ 2 * Z * (1 - Z)) (sub_pos.2 i1) (div_pos d0 b0) (add_pos (mul_pos b0 J0) c0) (div_mul_cancel₀ _ b0.ne') N0.le row' stop D1 h G0

/-- The theorem for one solid. -/
theorem solid (W : Ring x U V a b m i d f J c k) (Lb : Label a b m i d f J c k H s0 s1) (S38 : b * s0 ≤ H + m) (eqrow : b * s0 = H + m → 0 ≤ ⟪wv x b (-m), x 0 - x 6⟫) (km : J * m < k) (fd : (1 - i) * (1 - c - k) < J * (f - d))
    (Im : 1 - c - k + J * m < J * b) (fr : b * (J + c + k - 1) < c * (a - 1 + b - m)) (deg : 2 < b + J + c) (le : Margin a b m i d f J c k H s0 s1) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => W.pos.2.2.2.2.2.2.2 ?_
    rw [h]; simp [det3]
  obtain ⟨-, side⟩ := heights W Lb hL (X := _) (Z := _) (S := _) (div_mul_cancel₀ _ G0.ne').symm (div_mul_cancel₀ _ G0.ne').symm (div_mul_cancel₀ _ G0.ne').symm
  obtain ⟨r1, r2⟩ := side Im fr S38 deg
  exact solid_of_rows W Lb S38 eqrow km fd le hL r1 r2

theorem _root_.MinimalityExtra.bipyramidWithAStoppedWallLocally : BipyramidWithAStoppedWallLocally := by
  intro x U V a b m i d f J c k H s0 s1 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es La mb v1 b1' Jc K S38 deg km fd Im fr le A
  have W : Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solid (W.map A) ⟨e1, e2, es, La, mb, v1, b1', Jc, K⟩ S38.le (fun h => absurd h S38.ne) km fd Im fr deg le

theorem _root_.MinimalityExtra.bipyramidRingRowsFromTheApices : BipyramidRingRowsFromTheApices := by
  intro x U V a b m i d f J c k a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 La km Jc b1' fd A hL w hU hV
  have W : Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  have hu : ∀ n : ℝ³, ⟪LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) n, A w⟫ = ⟪n, w⟫ := fun n => adjoint_inner A n w
  have h := ring_rows (W.map A) La km Jc (by linarith [mul_le_mul_of_nonneg_right b1' (W.pos.2.2.2.2.1.trans W.iJ).le]) fd hL (w := A w) (fun n => (hu (U n)).le.trans (hU n)) (fun n => (hV n).trans_eq (hu (V n)).symm)
  simpa only [← map_sub] using h

theorem _root_.MinimalityExtra.bipyramidStoppedWallRow : BipyramidStoppedWallRow := by
  intro x U V a b m i d f J c k H s0 s1 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es La mb v1 b1' Jc K S38 A hL z1 w φ hφ
  have W : Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  have hw : ∀ r, wv (fun j => A (x j)) b r = A (wv x b r) := fun r => by simp only [wv, map_add, map_sub, map_smul]
  have h := wall (W.map A) ⟨e1, e2, es, La, mb, v1, b1', Jc, K⟩ S38.le hL (fun h => absurd h S38.ne) (by simpa only [← map_sub] using z1) (φ := φ) (by rw [hw, ← map_sub]; exact hφ)
  rwa [hw, ← map_sub] at h

/-! ### An example -/

/-- The solid with `p`, `e`, `g` the unit vectors and `J = 3/8`, `c = 5/8`, `k = 1/2`, `i = 1/4`, `d = 1/8`, `f = 7/8`, `a = 7/4`, `b = 9/8`, `m = 3/4`. -/
noncomputable def exX : Fin 7 → ℝ³ :=
  ![!₂[3/8, 5/8, 1/2], !₂[1/4, -1/8, 7/8], !₂[4/7, -9/14, 3/7], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def exU : Fin 5 → ℝ³ := ![!₂[1, 11/39, 35/39], !₂[1, -2/19, 16/19], !₂[0, -2/3, -1], !₂[0, 0, -1], !₂[1, 1, 0]]

noncomputable def exV : Fin 5 → ℝ³ := ![!₂[9/13, 5/13, 1], !₂[1/10, -4/5, 1], !₂[-1, -8/9, 0], !₂[-1, 0, 0], !₂[-1/3, 1, 1]]

theorem outer_of_values {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ} (h : ∀ j, (j ∈ t → ⟪n, exX j⟫ = v) ∧ (j ∉ t → ⟪n, exX j⟫ < v)) : IsOuterNormal exX t n :=
  fun i hi j => by
    rw [(h i).1 hi]; exact h j

/-- The solid `exX` satisfies all hypotheses of `BipyramidWithAStoppedWallLocally`, with `H = 9/13`, `s0 = 5/13`, `s1 = 11/35`. So all its linear images are locally Rupert. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (exX j)) := by
  refine MinimalityExtra.bipyramidWithAStoppedWallLocally exX exU exV (7/4) (9/8) (3/4) (1/4) (1/8) (7/8) (3/8) (5/8) (1/2) (9/13) (5/13) (11/35)
    ?u0 ?u1 ?u2 ?u3 ?u4 ?v0 ?v1 ?v2 ?v3 ?v4 ?hm ?hA ?hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?le A
  case u0 =>
    refine outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case u1 =>
    refine outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case u2 =>
    refine outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case u3 =>
    refine outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case u4 =>
    refine outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v0 =>
    refine outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v1 =>
    refine outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v2 =>
    refine outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v3 =>
    refine outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v4 =>
    refine outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case hm =>
    ext l
    fin_cases l <;> norm_num [exX]
  case hA =>
    ext l
    fin_cases l <;> norm_num [exX]
  case hB =>
    ext l
    fin_cases l <;> norm_num [exX]
  case le =>
    intro X Z S bS X0 XZ Z1 Z0 sS Ss aZ
    have eS : S = (3 / 4 + X - 7 / 4 * Z) * (8 / 9) := by linarith
    have e0 : max ((5 / 8 : ℝ) * (1 - 1 / 4) - 1 / 8 * (3 / 8)) 0 = 27 / 64 := by norm_num
    rw [e0]
    rcases le_total (7 / 4 * Z - 3 / 4 - (9 / 13 - 9 / 8 * (5 / 13) : ℝ)) 0 with h | h
    · rw [max_eq_left h]
      nlinarith [mul_nonneg Z0.le (sub_nonneg.2 XZ), mul_nonneg Z0.le (sub_pos.2 Z1).le, mul_nonneg Z0.le X0]
    · rw [max_eq_right h, eS]
      nlinarith [mul_nonneg Z0.le (sub_nonneg.2 XZ), mul_nonneg Z0.le (sub_pos.2 Z1).le, mul_nonneg Z0.le X0, mul_nonneg h (sub_nonneg.2 XZ), mul_nonneg h (sub_pos.2 Z1).le, mul_nonneg h X0]

end StoppedWall

end MinimalityExtra
