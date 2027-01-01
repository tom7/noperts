module

public import MinimalityExtra.TricappedReverseSweep
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

@[expose] public section

/-!
# The sweep through all bands for a tetrahedron with three caps

The letters are those of `TricappedMasterRows` and `TricappedReverseSweep`. In the views `v + S e + l (w + β e)` the corners `2` and `3` have the same height
`Y_l = B - S β + l (T - β²)`, and `1` is higher than they are by `X_l = A - S² + l (B - S β)`. The outline changes at `l = λ_W` and at `l = λ_M`
(`Letters.wallW`, `Letters.wallM`), and `0 < λ_W < λ_M < 1`. The earlier files treat `l < λ_W`. Here we go on to `l = δ = 1 / d₁`.

* `band3`, `band4`, `band5`: the pentagon `0 6 3 2 4`, the hexagon `0 6 3 2 4 1` and the pentagon `6 3 2 4 1`.
* `firstBand`: `max g τ * Y ≤ X` for `0 ≤ l ≤ min δ λ_W`. `lastBand`: `X ≤ min g τ * Y` for `λ_M ≤ l ≤ δ`.
* `wholeSweep`: if `τ < g` then `g Y ≤ X` for `0 ≤ l ≤ δ`.
* `remaining`: if `τ < g` and the solid is not locally Rupert, then `δ ≤ λ_M` and `g ≤ p + q - 1`.
* `tricappedWithHigherFirstChordLocally`: a condition on the shape alone.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval
open Minimality.HubW Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews

namespace Minimality.TricappedRows

variable {x : Fin 7 → ℝ³} {L : Letters} {Q A P T b β v θ B S : ℝ}

/-! ### The two outlines -/

section outlines

variable {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³} {y z : ℝ}

/-- The outline `0 6 3 2 4 1`. -/
theorem outline063241 (hS : Solid x) (F : Frame x d b e f g) (y0 : 0 < y) (c1 : y + z < 1) (c2 : d 1 * (1 - y - z) < 1) (c3 : d 3 * (y + z - 1) < z)
    (c4 : b 2 1 * y < d 2) (c5 : d 3 * y + b 3 2 * z < 0) (c6 : 0 < d 2 * z + b 2 3 * y) : HasOutline x (ray x y z) ![0, 6, 3, 2, 4, 1] := by
  obtain ⟨⟨s123, -, -, s036, s016⟩, s024, s014, s235, s136, s124⟩ := face_signs hS F y z
  have z0 : z < 0 := by
    have h1 := mul_pos F.T.ck.d0 y0
    exact neg_of_mul_neg_right (show b 3 2 * z < 0 by linarith) F.T.ck.b1.le
  have k1 := mul_neg_of_pos_of_neg F.T.ck.b0 z0
  have k2 : d 2 * (y + z - 1) < 0 := mul_neg_of_pos_of_neg F.T.cj.d0 (by linarith)
  have d30 := F.T.ck.d0
  refine ⟨ray_ne F y z, fun l => ?_⟩
  fin_cases l
  exacts [side_of_signs s036 s016 (by linarith) (by linarith) 0 6, side_of_signs s036 s136 (by linarith) (by linarith) 6 3,
    side_of_signs s235 s123 (by linarith) (by linarith) 3 2, side_of_signs s024 s124 (by linarith) (by linarith) 2 4,
    side_of_signs s014 s124 (by linarith) (by linarith) 4 1, side_of_signs s014 s016 (by linarith) (by linarith) 1 0]

/-- The outline `6 3 2 4 1`. -/
theorem outline63241 (hS : Solid x) (F : Frame x d b e f g) (y0 : 0 < y) (c1 : y + z < 1) (c2 : d 1 * (1 - y - z) < 1) (c3 : d 3 * (y + z - 1) < z)
    (c4 : b 2 1 * y < d 2) (c6 : d 2 * z + b 2 3 * y < 0) : HasOutline x (ray x y z) ![6, 3, 2, 4, 1] := by
  obtain ⟨⟨s123, -, -, s036, s016⟩, s024, s014, s235, s136, s124⟩ := face_signs hS F y z
  have k3 : d 3 * y + b 3 2 * z < 0 := by
    refine neg_of_mul_neg_right (a := d 2) ?_ F.T.cj.d0.le
    have h1 := mul_neg_of_pos_of_neg F.T.ck.b1 c6
    have h2 := mul_pos (sub_pos.2 F.T.jk) y0
    linarith
  have z0 : z < 0 := by
    have h1 := mul_pos F.T.ck.d0 y0
    exact neg_of_mul_neg_right (show b 3 2 * z < 0 by linarith) F.T.ck.b1.le
  have k1 := mul_neg_of_pos_of_neg F.T.ck.b0 z0
  have k2 : d 2 * (y + z - 1) < 0 := mul_neg_of_pos_of_neg F.T.cj.d0 (by linarith)
  have d30 := F.T.ck.d0
  refine ⟨ray_ne F y z, fun l => ?_⟩
  fin_cases l
  exacts [side_of_signs s036 s136 (by linarith) (by linarith) 6 3,
    side_of_signs s235 s123 (by linarith) (by linarith) 3 2, side_of_signs s024 s124 (by linarith) (by linarith) 2 4,
    side_of_signs s014 s124 (by linarith) (by linarith) 4 1, side_of_signs s016 s136 (by linarith) (by linarith) 1 6]

end outlines

/-- The row for the outline `0 6 3 2 4 1`: the heights of `6`, `3`, `2`, `4` do not fall in this order while `1` is below the hub. -/
def RowD (L : Letters) : Prop := ∀ y z : ℝ, 0 < y → y + z < 1 → L.d1 * (1 - y - z) < 1 → L.d3 * (y + z - 1) < z → L.b21 * y < L.d2 →
  L.d3 * y + L.b32 * z < 0 → 0 < L.d2 * z + L.b23 * y →
  let h := L.h (-1) y z
  h 3 < h 6 → h 2 < h 3 → h 4 < h 2 → h 1 < 0 → False

/-- The row for the outline `6 3 2 4 1`, with the peak on `63` or on `24`. -/
def RowE (L : Letters) : Prop := ∀ y z : ℝ, 0 < y → y + z < 1 → L.d1 * (1 - y - z) < 1 → L.d3 * (y + z - 1) < z → L.b21 * y < L.d2 →
  L.d2 * z + L.b23 * y < 0 →
  let h := L.h (-1) y z
  h 1 < h 4 → (h 2 < h 3 ∧ h 4 < h 2) ∨ (h 3 < h 2 ∧ h 6 < h 3) → False

theorem rowD (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) : RowD L := by
  intro y z y0 c1 c2 c3 c4 c5 c6 h h1 h2 h3 h4
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a1, -, -⟩ := numbers F.T M.k1
  obtain ⟨a4, a5, a6⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, a8, a9⟩ := numbers F.T.rot M.k3
  rw [a1] at c2; rw [a7] at c3 c5; rw [a5, a4] at c4; rw [a9] at c5; rw [a4, a6] at c6
  have eu : ray x y z = U x (-1) y z := by simp only [ray, U]; module
  have lt : ∀ i j, h i < h j → ⟪x i, ray x y z⟫ < ⟪x j, ray x y z⟫ := fun i j k => by
    rw [eu, real_inner_comm, real_inner_comm (U x (-1) y z) (x j)]; exact (M.lt_iff _ _ _ _ _).2 k
  have h0 : h 0 = 0 := rfl
  refine hN (LeverPentagon.locallyRupert_of_outline (k := 5) (by norm_num) (by decide) (outline063241 M.solid F y0 c1 c2 c3 c4 c5 c6) 0 fun l l1 l2 => ?_)
  fin_cases l
  exacts [absurd rfl l1, absurd rfl l2, Or.inl (lt 3 6 h1), Or.inl (lt 2 3 h2), Or.inl (lt 4 2 h3), Or.inr (lt 1 0 (h0 ▸ h4))]

theorem rowE (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) : RowE L := by
  intro y z y0 c1 c2 c3 c4 c6 h h1 hh
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a1, -, -⟩ := numbers F.T M.k1
  obtain ⟨a4, a5, a6⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, a8, a9⟩ := numbers F.T.rot M.k3
  rw [a1] at c2; rw [a7] at c3; rw [a5, a4] at c4; rw [a4, a6] at c6
  have eu : ray x y z = U x (-1) y z := by simp only [ray, U]; module
  have lt : ∀ i j, h i < h j → ⟪x i, ray x y z⟫ < ⟪x j, ray x y z⟫ := fun i j k => by
    rw [eu, real_inner_comm, real_inner_comm (U x (-1) y z) (x j)]; exact (M.lt_iff _ _ _ _ _).2 k
  have O := outline63241 M.solid F y0 c1 c2 c3 c4 c6
  rcases hh with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 0 fun l l1 l2 => ?_)
    fin_cases l
    exacts [absurd rfl l1, absurd rfl l2, Or.inl (lt 2 3 h2), Or.inl (lt 4 2 h3), Or.inl (lt 1 4 h1)]
  · refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 2 fun l l1 l2 => ?_)
    fin_cases l
    exacts [Or.inr (lt 6 3 h3), Or.inr (lt 3 2 h2), absurd rfl l1, absurd rfl l2, Or.inl (lt 1 4 h1)]

/-! ### The heights after a small turn -/

/-- The view `v` of the sweep, turned by `θ`. -/
noncomputable def turned (L : Letters) (b β v θ : ℝ) : Fin 7 → ℝ := L.h (-1) (b - β * v + θ) (-(b - β * v + θ + v - 1))

/-- The heights of `2`, `3`, `6`, `4`, `1` in the turned view. -/
theorem turned_heights (S0 : Shape L) (F : Flat L Q A P T b β) (v θ : ℝ) :
    turned L b β v θ 2 = -(Q * (P + v * T - θ * (1 - β))) ∧ turned L b β v θ 3 = -(Q * (P + v * T + θ * β)) ∧
    turned L b β v θ 6 * (L.c + L.gee) = -(Q * (L.c * (P + v * T + θ * β) + (A + v * P + θ * (L.s - b)))) ∧
    turned L b β v θ 4 * (L.K + L.tau) = -(Q * (L.K * (P + v * T - θ * (1 - β)) + (A + v * P - θ * (b - 1 + L.t)))) ∧
    turned L b β v θ 1 = -(Q * (P + v * T + (A + v * P) - θ * (b - β))) := by
  have P' := S0.pos
  unfold turned
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h_two]; simp only [Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  · rw [h_three]; simp only [vw, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  · rw [h_six P', ← mu_gee S0, div_mul_cancel₀ _ P'.mu.ne']
    simp only [Letters.uM, Letters.c, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  · rw [h_four P', ← om_tau S0, div_mul_cancel₀ _ P'.om.ne']
    simp only [Letters.uW, Letters.K, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  · rw [h_one]; simp only [Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring

theorem gee_pos (S0 : Shape L) : 0 < L.gee := div_pos S0.ratios.s0 S0.pos.d2
theorem tau_pos (S0 : Shape L) : 0 < L.tau := div_pos S0.ratios.t0 S0.pos.d3
theorem one_lt_K (S0 : Shape L) : 1 < L.K := by unfold Letters.K; linarith [S0.ratios.tk]

theorem turned23 (S0 : Shape L) (F : Flat L Q A P T b β) (h : θ < 0) : turned L b β v θ 2 < turned L b β v θ 3 := by
  obtain ⟨h2, h3, -⟩ := turned_heights S0 F v θ
  rw [h2, h3]; have := mul_pos_of_neg_of_neg h (neg_lt_zero.2 F.Q0); linarith

theorem turned32 (S0 : Shape L) (F : Flat L Q A P T b β) (h : 0 < θ) : turned L b β v θ 3 < turned L b β v θ 2 := by
  obtain ⟨h2, h3, -⟩ := turned_heights S0 F v θ
  rw [h2, h3]; have := mul_pos h F.Q0; linarith

theorem turned36 (S0 : Shape L) (F : Flat L Q A P T b β) (h : 0 < L.gee * (P + v * T + θ * β) - (A + v * P + θ * (L.s - b))) :
    turned L b β v θ 3 < turned L b β v θ 6 := by
  obtain ⟨-, h3, h6, -⟩ := turned_heights S0 F v θ
  refine lt_of_mul_lt_mul_right ?_ (mu_gee S0 ▸ S0.pos.mu.le)
  rw [h6, h3]; have := mul_pos F.Q0 h; linarith

theorem turned63 (S0 : Shape L) (F : Flat L Q A P T b β) (h : 0 < (A + v * P + θ * (L.s - b)) - L.gee * (P + v * T + θ * β)) :
    turned L b β v θ 6 < turned L b β v θ 3 := by
  obtain ⟨-, h3, h6, -⟩ := turned_heights S0 F v θ
  refine lt_of_mul_lt_mul_right ?_ (mu_gee S0 ▸ S0.pos.mu.le)
  rw [h6, h3]; have := mul_pos F.Q0 h; linarith

theorem turned42 (S0 : Shape L) (F : Flat L Q A P T b β) (h : 0 < (A + v * P - θ * (b - 1 + L.t)) - L.tau * (P + v * T - θ * (1 - β))) :
    turned L b β v θ 4 < turned L b β v θ 2 := by
  obtain ⟨h2, -, -, h4, -⟩ := turned_heights S0 F v θ
  refine lt_of_mul_lt_mul_right ?_ (om_tau S0 ▸ S0.pos.om.le)
  rw [h4, h2]; have := mul_pos F.Q0 h; linarith

theorem turned14 (S0 : Shape L) (F : Flat L Q A P T b β)
    (h : 0 < L.tau * (P + v * T - θ * (1 - β)) + (L.K + L.tau) * (A + v * P + θ * (1 - b)) - (A + v * P - θ * (b - 1 + L.t))) :
    turned L b β v θ 1 < turned L b β v θ 4 := by
  obtain ⟨-, -, -, h4, h1⟩ := turned_heights S0 F v θ
  refine lt_of_mul_lt_mul_right ?_ (om_tau S0 ▸ S0.pos.om.le)
  rw [h4, h1]; have := mul_pos F.Q0 h; linarith

theorem turned10 (S0 : Shape L) (F : Flat L Q A P T b β) (h : 0 < P + v * T + (A + v * P) - θ * (b - β)) : turned L b β v θ 1 < 0 := by
  obtain ⟨-, -, -, -, h1⟩ := turned_heights S0 F v θ
  rw [h1]; exact neg_lt_zero.2 (mul_pos F.Q0 h)

theorem turned40 (S0 : Shape L) (F : Flat L Q A P T b β) (h : 0 < L.K * (P + v * T - θ * (1 - β)) + (A + v * P - θ * (b - 1 + L.t))) :
    turned L b β v θ 4 < 0 := by
  obtain ⟨-, -, -, h4, -⟩ := turned_heights S0 F v θ
  refine neg_of_mul_neg_left (b := L.K + L.tau) ?_ (om_tau S0 ▸ S0.pos.om.le)
  rw [h4]; exact neg_lt_zero.2 (mul_pos F.Q0 h)

/-- The signs that all bands have in common, after a small turn. -/
theorem turned_signs (S0 : Shape L) (H : FlatRows L A P T b β) (v0 : 0 < v) (v1 : L.d1 * v < 1) (σ : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    0 < b - β * v + ε * σ ∧ (b - β * v + ε * σ) + -(b - β * v + ε * σ + v - 1) < 1 ∧
    L.d1 * (1 - (b - β * v + ε * σ) - -(b - β * v + ε * σ + v - 1)) < 1 ∧
    L.d3 * ((b - β * v + ε * σ) + -(b - β * v + ε * σ + v - 1) - 1) < -(b - β * v + ε * σ + v - 1) ∧ L.b21 * (b - β * v + ε * σ) < L.d2 := by
  have P' := S0.pos
  have T' := S0.ratios
  have v2 : v < 1 := by
    have := mul_le_mul_of_nonneg_right S0.d1 v0.le
    linarith
  have βv := mul_pos H.β0 v0
  have βv1 := mul_lt_mul_of_pos_left v2 H.β0
  have dv : v ≤ L.d3 * v := le_mul_of_one_le_left v0.le S0.d3.le
  have es : L.b21 * L.s = L.d2 := mul_div_cancel₀ _ P'.b21.ne'
  filter_upwards [eventually_pos σ (show 0 < b - β * v by linarith [H.βb]), eventually_pos (-σ) (show 0 < L.s - (b - β * v) by linarith [H.bs])]
    with ε k1 k2
  have k3 := mul_lt_mul_of_pos_left (show b - β * v + ε * σ < L.s by linarith) P'.b21
  refine ⟨k1, by linarith, ?_, ?_, by linarith⟩
  · have e : 1 - (b - β * v + ε * σ) - -(b - β * v + ε * σ + v - 1) = v := by ring
    rw [e]; exact v1
  · have e : (b - β * v + ε * σ) + -(b - β * v + ε * σ + v - 1) - 1 = -v := by ring
    rw [e]; linarith [T'.sp, T'.p1]

/-- The face `014` is seen from inside or from outside. -/
theorem sign014 (S0 : Shape L) (y v : ℝ) : L.d3 * y + L.b32 * -(y + v - 1) = L.b32 * (1 - (1 - L.η) * y - v) := by
  have e : L.b32 * L.η = L.d3 := mul_div_cancel₀ _ S0.pos.b32.ne'
  rw [← e]; ring

/-- The face `016` is seen from inside or from outside. -/
theorem sign016 (S0 : Shape L) (y v : ℝ) : L.d2 * -(y + v - 1) + L.b23 * y = L.d2 * (1 - (1 - L.r) * y - v) := by
  have e : L.d2 * L.r = L.b23 := mul_div_cancel₀ _ S0.pos.d2.ne'
  rw [← e]; ring

/-! ### The three bands -/

/-- **The first band**, with the exact wall: `g Y ≤ X`. -/
theorem band3 (S0 : Shape L) (hB : RowB L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (v0 : 0 < v) (v1 : L.d1 * v < 1)
    (vη : v < 1 - (1 - L.η) * (b - β * v)) (X0 : 0 < A + v * P) (g1 : A + v * P < L.gee * (P + v * T)) : False := by
  have P' := S0.pos
  have T' := S0.ratios
  have K1 := one_lt_K S0
  have Y0 : 0 < P + v * T := pos_of_mul_pos_right (X0.trans g1) (gee_pos S0).le
  have KY : 0 < L.K * (P + v * T) + (A + v * P) := add_pos (mul_pos (by linarith) Y0) X0
  have yt : 0 < b - β * v + v - 1 + L.t := by
    have := mul_pos v0 (show 0 < 1 - β by linarith [H.βb, H.bs, T'.sp, T'.p1])
    linarith [H.tb]
  have et : L.b31 * L.t = L.d3 := mul_div_cancel₀ _ P'.b31.ne'
  obtain ⟨ε, ⟨⟨c0, c1, c2, c3, c4⟩, k1, k2, k3, k4⟩, ε0⟩ := (((turned_signs S0 H v0 v1 (-1)).and ((eventually_pos (-1) yt).and
    ((eventually_pos (1 - L.η) (sub_pos.2 vη)).and ((eventually_pos (L.s - b - L.gee * β) (sub_pos.2 g1)).and
    (eventually_pos (L.K * (1 - β) + (b - 1 + L.t)) KY))))).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have k5 := mul_lt_mul_of_pos_left (show -(b - β * v + ε * -1 + v - 1) < L.t by linarith) P'.b31
  refine hB _ _ c0 c1 c2 c3 c4 (by linarith) ?_ (turned36 S0 F (v := v) ?_) (turned23 S0 F (by linarith)) (turned40 S0 F ?_)
  · rw [sign014 S0]; exact mul_pos P'.b32 (by linarith)
  · linarith
  · linarith

/-- **The hexagon.** Between the two walls `X / Y` is not between `τ` and `g`. -/
theorem band4 (S0 : Shape L) (hD : RowD L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (v0 : 0 < v) (v1 : L.d1 * v < 1)
    (vη : 1 - (1 - L.η) * (b - β * v) < v) (vr : v < 1 - (1 - L.r) * (b - β * v)) (Y0 : 0 < P + v * T)
    (t1 : L.tau * (P + v * T) < A + v * P) (g1 : A + v * P < L.gee * (P + v * T)) : False := by
  have P' := S0.pos
  have X0 : 0 < A + v * P := (mul_pos (tau_pos S0) Y0).trans t1
  obtain ⟨ε, ⟨⟨c0, c1, c2, c3, c4⟩, k1, k2, k3, k4, k5⟩, ε0⟩ := (((turned_signs S0 H v0 v1 (-1)).and
    ((eventually_pos (-(1 - L.η)) (sub_pos.2 vη)).and ((eventually_pos (1 - L.r) (sub_pos.2 vr)).and
    ((eventually_pos (L.s - b - L.gee * β) (sub_pos.2 g1)).and ((eventually_pos (b - 1 + L.t - L.tau * (1 - β)) (sub_pos.2 t1)).and
    (eventually_pos (b - β) (add_pos Y0 X0))))))).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  refine hD _ _ c0 c1 c2 c3 c4 ?_ ?_ (turned36 S0 F (v := v) ?_) (turned23 S0 F (by linarith)) (turned42 S0 F ?_) (turned10 S0 F ?_)
  · rw [sign014 S0]; exact mul_neg_of_pos_of_neg P'.b32 (by linarith)
  · rw [sign016 S0]; exact mul_pos P'.d2 (by linarith)
  · linarith
  · linarith
  · linarith

/-- **The last pentagon.** Above both walls `X ≤ min g τ * Y`. -/
theorem band5 (S0 : Shape L) (hE : RowE L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (v0 : 0 < v) (v1 : L.d1 * v < 1)
    (vr : 1 - (1 - L.r) * (b - β * v) < v) (Y0 : 0 < P + v * T) (m1 : min L.gee L.tau * (P + v * T) < A + v * P) : False := by
  have P' := S0.pos
  have g0 := gee_pos S0
  have t0 := tau_pos S0
  have X0 : 0 < A + v * P := (mul_pos (lt_min g0 t0) Y0).trans m1
  have top : 0 < L.tau * (P + v * T) + (L.K + L.tau) * (A + v * P) - (A + v * P) := by
    have h1 := mul_pos t0 Y0
    have h2 := mul_pos (show 0 < L.K + L.tau - 1 by linarith [one_lt_K S0]) X0
    linarith
  have all : ∀ σ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ := fun σ => (turned_signs S0 H v0 v1 σ).and ((eventually_pos (σ * (1 - L.r)) (sub_pos.2 vr)).and
    (eventually_pos (σ * (-(L.tau * (1 - β)) + (L.K + L.tau) * (1 - b) + (b - 1 + L.t))) top))
  rcases min_choice L.gee L.tau with m | m <;> rw [m] at m1
  · obtain ⟨ε, ⟨⟨⟨c0, c1, c2, c3, c4⟩, k1, k2⟩, k3⟩, ε0⟩ := (((all 1).and (eventually_pos (L.s - b - L.gee * β) (sub_pos.2 m1))).and
      self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    refine hE _ _ c0 c1 c2 c3 c4 ?_ (turned14 S0 F (v := v) ?_) (Or.inr ⟨turned32 S0 F (by linarith), turned63 S0 F ?_⟩)
    · rw [sign016 S0]; exact mul_neg_of_pos_of_neg P'.d2 (by linarith)
    · linarith
    · linarith
  · obtain ⟨ε, ⟨⟨⟨c0, c1, c2, c3, c4⟩, k1, k2⟩, k3⟩, ε0⟩ := (((all (-1)).and (eventually_pos (b - 1 + L.t - L.tau * (1 - β)) (sub_pos.2 m1))).and
      self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    refine hE _ _ c0 c1 c2 c3 c4 ?_ (turned14 S0 F (v := v) ?_) (Or.inl ⟨turned23 S0 F (by linarith), turned42 S0 F ?_⟩)
    · rw [sign016 S0]; exact mul_neg_of_pos_of_neg P'.d2 (by linarith)
    · linarith
    · linarith

/-! ### The walls -/

/-- The solution `v` of `v = 1 - a (b - β v)`. -/
noncomputable def wallAt (a b β : ℝ) : ℝ := (1 - a * b) / (1 - a * β)

/-- `λ_W`: here the face `014` is seen from the side. -/
noncomputable def Letters.wallW (L : Letters) (b β : ℝ) : ℝ := wallAt (1 - L.η) b β
/-- `λ_M`: here the face `016` is seen from the side. -/
noncomputable def Letters.wallM (L : Letters) (b β : ℝ) : ℝ := wallAt (1 - L.r) b β

section walls

variable {a a' : ℝ}

theorem lt_wallAt (h : a * β < 1) : v < wallAt a b β ↔ v < 1 - a * (b - β * v) := by
  rw [wallAt, lt_div_iff₀ (sub_pos.2 h)]; constructor <;> intro k <;> linarith

theorem wallAt_lt (h : a * β < 1) : wallAt a b β < v ↔ 1 - a * (b - β * v) < v := by
  rw [wallAt, div_lt_iff₀ (sub_pos.2 h)]; constructor <;> intro k <;> linarith

theorem wallAt_pos (h : a * β < 1) (h' : a * b < 1) : 0 < wallAt a b β := div_pos (sub_pos.2 h') (sub_pos.2 h)

theorem wallAt_lt_one (a0 : 0 < a) (h : a * β < 1) (βb : β < b) : wallAt a b β < 1 := by
  rw [wallAt, div_lt_one (sub_pos.2 h)]; have := mul_lt_mul_of_pos_left βb a0; linarith

theorem wallAt_anti (h : a * β < 1) (h' : a' * β < 1) (aa : a' < a) (βb : β < b) : wallAt a b β < wallAt a' b β := by
  rw [wallAt, wallAt, div_lt_div_iff₀ (sub_pos.2 h) (sub_pos.2 h')]
  have := mul_pos (sub_pos.2 aa) (sub_pos.2 βb)
  linarith

example : 0 < wallAt (1 / 2) (1 / 2) (1 / 4) ∧ wallAt (1 / 2) (1 / 2) (1 / 4) < wallAt (1 / 3) (1 / 2) (1 / 4) ∧ wallAt (1 / 3) (1 / 2) (1 / 4) < 1 :=
  ⟨wallAt_pos (by norm_num) (by norm_num), wallAt_anti (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    wallAt_lt_one (by norm_num) (by norm_num) (by norm_num)⟩

end walls

/-- The numbers of the two walls are small. -/
theorem wall_small (S0 : Shape L) (H : FlatRows L A P T b β) :
    (1 - L.η) * β < 1 ∧ (1 - L.r) * β < 1 ∧ (1 - L.η) * b < 1 := by
  have T' := S0.ratios
  have b1 : b < 1 := H.bs.trans_lt (T'.sp.trans T'.p1)
  have b0 : 0 < b := H.β0.trans H.βb
  have key : ∀ a c : ℝ, 0 < a → a < 1 → 0 < c → c < 1 → a * c < 1 := fun a c _ a1 c0 c1 => by
    have := mul_lt_mul_of_pos_right a1 c0
    linarith
  have r0 := T'.h0.trans T'.hr
  have η1 := T'.hr.trans T'.r1
  exact ⟨key _ _ (by linarith) (by linarith [T'.h0]) H.β0 (H.βb.trans b1), key _ _ (by linarith [T'.r1]) (by linarith) H.β0 (H.βb.trans b1),
    key _ _ (by linarith) (by linarith [T'.h0]) b0 b1⟩

theorem walls (S0 : Shape L) (H : FlatRows L A P T b β) : 0 < L.wallW b β ∧ L.wallW b β < L.wallM b β ∧ L.wallM b β < 1 := by
  obtain ⟨h1, h2, h3⟩ := wall_small S0 H
  have T' := S0.ratios
  exact ⟨wallAt_pos h1 h3, wallAt_anti h1 h2 (by linarith [T'.hr]) H.βb, wallAt_lt_one (by linarith [T'.r1]) h2 H.βb⟩

/-! ### The whole sweep -/

/-- An affine function that is negative after `u` has a last zero, or `u` is not before it. -/
theorem last_zero {p q u w : ℝ} (hu : 0 ≤ p + u * q) (hw : p + w * q < 0) (uw : u < w) : ∃ v, u ≤ v ∧ v < w ∧ p + v * q = 0 ∧ q < 0 := by
  have q0 : q < 0 := by
    have : (w - u) * q < 0 := by linarith
    exact neg_of_mul_neg_right this (sub_nonneg.2 uw.le)
  have e : -p / q * q = -p := div_mul_cancel₀ _ q0.ne
  refine ⟨-p / q, ?_, ?_, by rw [e]; ring, q0⟩
  · rw [le_div_iff_of_neg q0]; linarith
  · rw [div_lt_iff_of_neg q0]; linarith

example : ∃ v : ℝ, 0 ≤ v ∧ v < 2 ∧ 1 + v * (-1) = 0 ∧ (-1 : ℝ) < 0 := last_zero (by norm_num) (by norm_num) (by norm_num)

theorem lt_dlt (S0 : Shape L) (h : v < L.dlt) : L.d1 * v < 1 := by
  have := mul_lt_mul_of_pos_left h S0.pos.d1
  rwa [d1_dlt S0] at this

/-- **The first band.** `max g τ * Y ≤ X` up to the first wall. -/
theorem firstBand (M : Model x L) (S0 : Shape L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (hN : ¬ IsLocallyRupert (univ.image x)) {l : ℝ}
    (l0 : 0 ≤ l) (l1 : l ≤ L.dlt) (lW : l ≤ L.wallW b β) : max L.gee L.tau * (P + l * T) ≤ A + l * P := by
  have P' := S0.pos
  obtain ⟨w1, w2, -⟩ := wall_small S0 H
  have α0 : 0 < min L.dlt (L.wallW b β) := lt_min (dlt_pos S0) (walls S0 H).1
  have et : L.b31 * L.tau = 1 := by
    have := P'.b31.ne'; have := P'.d3.ne'
    unfold Letters.tau Letters.t; field_simp
  have both : ∀ v, 0 < v → v < min L.dlt (L.wallW b β) → L.gee * (P + v * T) ≤ A + v * P ∧ L.tau * (P + v * T) ≤ A + v * P := by
    intro v v0 vα
    obtain ⟨a1, a2⟩ := lt_min_iff.1 vα
    have X := sweep_height_pos S0 F H v0.le (a1.le.trans (dlt_le S0))
    have vη := (lt_wallAt w1).1 a2
    refine ⟨le_of_not_gt fun c => band3 S0 (rowB M hN) F H v0 (lt_dlt S0 a1) vη X c, le_of_not_gt fun c => ?_⟩
    refine reversePentagon S0 (rowC M hN) F H v0 (lt_dlt S0 a1) vη X ?_
    have := mul_lt_mul_of_pos_left c P'.b31
    rwa [← mul_assoc, et, one_mul] at this
  have G : ∀ c : ℝ, (∀ v, 0 < v → v < min L.dlt (L.wallW b β) → c * (P + v * T) ≤ A + v * P) → c * (P + l * T) ≤ A + l * P := fun c h => by
    have k := closed_interval (a := A - c * P) (c := P - c * T) α0 (fun v v0 vα => by have := h v v0 vα; linarith) l0 (le_min l1 lW)
    linarith
  rcases max_choice L.gee L.tau with m | m <;> rw [m]
  exacts [G _ fun v v0 vα => (both v v0 vα).1, G _ fun v v0 vα => (both v v0 vα).2]

/-- **The gap.** Nowhere in the sweep is `X / Y` between `τ` and `g`. -/
theorem levelGap (M : Model x L) (S0 : Shape L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (hN : ¬ IsLocallyRupert (univ.image x))
    (v0 : 0 < v) (v1 : v < L.dlt) (Y0 : 0 < P + v * T) (t1 : L.tau * (P + v * T) < A + v * P) : L.gee * (P + v * T) ≤ A + v * P := by
  obtain ⟨w1, w2, -⟩ := wall_small S0 H
  obtain ⟨-, WM, -⟩ := walls S0 H
  -- away from the walls
  have off : ∀ v, 0 < v → v < L.dlt → 0 < P + v * T → L.tau * (P + v * T) < A + v * P → A + v * P < L.gee * (P + v * T) →
      v ≠ L.wallW b β → v ≠ L.wallM b β → False := by
    intro v v0 v1 Y0 t1 g1 n1 n2
    have d := lt_dlt S0 v1
    rcases lt_or_gt_of_ne n1 with h | h
    · exact band3 S0 (rowB M hN) F H v0 d ((lt_wallAt w1).1 h) (sweep_height_pos S0 F H v0.le (v1.le.trans (dlt_le S0))) g1
    rcases lt_or_gt_of_ne n2 with h' | h'
    · exact band4 S0 (rowD M hN) F H v0 d ((wallAt_lt w1).1 h) ((lt_wallAt w2).1 h') Y0 t1 g1
    · exact band5 S0 (rowE M hN) F H v0 d ((wallAt_lt w2).1 h') Y0 ((mul_le_mul_of_nonneg_right (min_le_right _ _) Y0.le).trans_lt t1)
  by_contra hc
  have g1 := not_le.1 hc
  have near := (eventually_pos (-1) (sub_pos.2 v1)).and ((eventually_pos T Y0).and ((eventually_pos (P - L.tau * T) (sub_pos.2 t1)).and
    (eventually_pos (L.gee * T - P) (sub_pos.2 g1))))
  rcases eq_or_ne v (L.wallW b β) with e | n1
  · obtain ⟨ε, ⟨⟨k1, k2, k3, k4⟩, k5⟩, ε0⟩ := ((near.and (eventually_pos (-1) (sub_pos.2 WM))).and self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    exact off (v + ε) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [e]; exact (lt_add_of_pos_right _ ε0).ne')
      (by rw [e]; exact ne_of_lt (by linarith))
  rcases eq_or_ne v (L.wallM b β) with e | n2
  · obtain ⟨ε, ⟨k1, k2, k3, k4⟩, ε0⟩ := (near.and self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    exact off (v + ε) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [e]; exact ne_of_gt (by linarith))
      (by rw [e]; exact (lt_add_of_pos_right _ ε0).ne')
  exact off v v0 v1 Y0 t1 g1 n1 n2

/-- **The whole sweep.** If `τ < g` then `g Y ≤ X` for `0 ≤ l ≤ δ`. -/
theorem wholeSweep (M : Model x L) (S0 : Shape L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (hN : ¬ IsLocallyRupert (univ.image x))
    (tg : L.tau < L.gee) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ L.dlt) : L.gee * (P + l * T) ≤ A + l * P := by
  have g0 := gee_pos S0
  have start := firstBand M S0 F H hN le_rfl (dlt_pos S0).le (walls S0 H).1.le
  rw [max_eq_left tg.le] at start
  by_contra hc
  have l0' : 0 < l := by
    rcases l0.eq_or_lt with e | h
    · rw [← e] at hc; exact absurd start hc
    · exact h
  obtain ⟨v, v0, vl, z, q0⟩ := last_zero (p := A - L.gee * P) (q := P - L.gee * T) (u := 0) (w := l) (by linarith) (by linarith) l0'
  have X := sweep_height_pos S0 F H v0 (vl.le.trans (l1.trans (dlt_le S0)))
  have Y0 : 0 < P + v * T := pos_of_mul_pos_right (a := L.gee) (by linarith) g0.le
  have gap : 0 < A + v * P - L.tau * (P + v * T) := by
    have := mul_pos (sub_pos.2 tg) Y0
    linarith
  obtain ⟨ε, ⟨k1, k2, k3⟩, ε0⟩ := (((eventually_pos (-1) (sub_pos.2 vl)).and ((eventually_pos T Y0).and (eventually_pos (P - L.tau * T) gap))).and
    self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have k := levelGap M S0 F H hN (v := v + ε) (by linarith) (by linarith) (by linarith) (by linarith)
  have := mul_pos_of_neg_of_neg q0 (neg_lt_zero.2 ε0)
  linarith

/-- **The last band.** Between the second wall and the end `X ≤ min g τ * Y`. -/
theorem lastBand (M : Model x L) (S0 : Shape L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (hN : ¬ IsLocallyRupert (univ.image x))
    (Yδ : 0 < P + L.dlt * T) (Mδ : L.wallM b β < L.dlt) {l : ℝ} (l0 : L.wallM b β ≤ l) (l1 : l ≤ L.dlt) :
    A + l * P ≤ min L.gee L.tau * (P + l * T) := by
  obtain ⟨-, w2, -⟩ := wall_small S0 H
  obtain ⟨W0, WM, -⟩ := walls S0 H
  have M0 := W0.trans WM
  obtain ⟨m, hm⟩ : ∃ m, m = min L.gee L.tau := ⟨_, rfl⟩
  have pos : ∀ v, L.wallM b β < v → v < L.dlt → 0 < P + v * T → A + v * P ≤ m * (P + v * T) := fun v v0 v1 Y0 =>
    le_of_not_gt fun c => band5 S0 (rowE M hN) F H (M0.trans v0) (lt_dlt S0 v1) ((wallAt_lt w2).1 v0) Y0 (hm ▸ c)
  have key : ∀ v, L.wallM b β < v → v < L.dlt → A + v * P ≤ m * (P + v * T) := by
    intro v v0 v1
    rcases lt_or_ge 0 (P + v * T) with Y | Y
    · exact pos v v0 v1 Y
    exfalso
    obtain ⟨u, uv, u1, z, q0⟩ := last_zero (p := -P) (q := -T) (u := v) (w := L.dlt) (by linarith) (by linarith) v1
    have X := sweep_height_pos S0 F H (M0.trans (v0.trans_le uv)).le (u1.le.trans (dlt_le S0))
    have X' : 0 < A + u * P - m * (P + u * T) := by
      have e : P + u * T = 0 := by linarith
      rw [e, mul_zero, sub_zero]; exact X
    obtain ⟨ε, ⟨k1, k2⟩, ε0⟩ := (((eventually_pos (-1) (sub_pos.2 u1)).and (eventually_pos (P - m * T) X')).and self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    have Yε := mul_pos ε0 (neg_neg_iff_pos.1 q0)
    have k := pos (u + ε) (by linarith) (by linarith) (by linarith)
    linarith
  rw [← hm]
  have k := closed_interval (a := m * (P + L.wallM b β * T) - (A + L.wallM b β * P)) (c := m * T - P) (u := l - L.wallM b β) (sub_pos.2 Mδ)
    (fun v v0 vα => by have := key (L.wallM b β + v) (by linarith) (by linarith); linarith) (by linarith) (by linarith)
  linarith

/-! ### The solids -/

/-- **What remains if `τ < g`.** The second wall is not before the end of the sweep, and `g Y ≤ X ≤ (p + q - 1) Y` at the end. -/
theorem remaining (M : Model x L) (S0 : Shape L) (R : Rows30 L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β)
    (hN : ¬ IsLocallyRupert (univ.image x)) (tg : L.tau < L.gee) : L.dlt ≤ L.wallM (L.s - S) β ∧ L.gee ≤ L.E := by
  have H := flatRows_of S0 M.gram R F
  have R' := masterRows M S0 R F hN
  have Y0 := levelPos S0 M.gram F R'
  have up := wholeSweep M S0 F H hN tg (dlt_pos S0).le le_rfl
  constructor
  · by_contra hc
    have k := lastBand M S0 F H hN Y0 (not_le.1 hc) (not_le.1 hc).le le_rfl
    rw [min_eq_right tg.le] at k
    have := mul_pos (sub_pos.2 tg) Y0
    linarith
  · exact le_of_mul_le_mul_right (up.trans (levelRow S0 R')) Y0

/-- **What remains if `g ≤ τ` and the second wall is before the end:** two rows in the letters. In the first the wall `λ_W` may be replaced by any smaller
number, in the second `λ_M` by any larger number up to `δ`. -/
theorem wallRows (M : Model x L) (S0 : Shape L) (R : Rows30 L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β)
    (hN : ¬ IsLocallyRupert (univ.image x)) (gt : L.gee ≤ L.tau) (Mδ : L.wallM (L.s - S) β < L.dlt) {l n : ℝ} (l0 : 0 ≤ l)
    (lW : l ≤ L.wallW (L.s - S) β) (n0 : L.wallM (L.s - S) β ≤ n) (n1 : n ≤ L.dlt) :
    (S + l * β) * (S - L.tau * β) ≤ A + (l - L.tau) * B - l * L.tau * T ∧ A + (n - L.gee) * B - n * L.gee * T ≤ (S + n * β) * (S - L.gee * β) := by
  have H := flatRows_of S0 M.gram R F
  have Y0 := levelPos S0 M.gram F (masterRows M S0 R F hN)
  have k1 := firstBand M S0 F H hN l0 (lW.trans ((walls S0 H).2.1.le.trans Mδ.le)) lW
  have k2 := lastBand M S0 F H hN Y0 Mδ n0 n1
  rw [max_eq_right gt] at k1
  rw [min_eq_left gt] at k2
  constructor
  · linear_combination k1
  · linear_combination k2

/-- **The theorem on shapes** in the letters. -/
theorem higherFirstChord (M : Model x L) (d1 : 1 ≤ L.d1) (d2 : 1 ≤ L.d2) (d3 : 1 < L.d3) (h12 : L.b12 < L.d1) (h13 : L.b13 < L.d1) (h23 : L.b23 < L.d2)
    (tg : L.tau < L.gee) (h : L.d1 = 1 ∨ L.E < L.gee) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  refine hN (isLocallyRupert_of_shape (L := L) (fun S0 G R => ?_) M d1 d2 d3 h12 h13 h23)
  obtain ⟨Q, A, B, S, β, T, F⟩ := exists_letters G
  obtain ⟨k1, k2⟩ := remaining M S0 R F hN tg
  rcases h with h | h
  · have := (walls S0 (flatRows_of S0 G R F)).2.2
    rw [Letters.dlt, h, div_one] at k1
    linarith
  · linarith

end Minimality.TricappedRows

namespace MinimalityExtra

open Minimality.TricappedRows

theorem tricappedWithHigherFirstChordLocally : TricappedWithHigherFirstChordLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 h12 h13 h23 bb h
  replace hS : Solid x := hS
  obtain ⟨L, hL⟩ : ∃ L, L = lettersOf x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ := ⟨_, rfl⟩
  have M : Model x L := by
    subst hL; exact ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_contra hN
  have key : (Shape L → False) → False := fun k => by
    refine hN (isLocallyRupert_of_shape (fun S0 _ _ => k S0) M ?_ ?_ ?_ ?_ ?_ ?_) <;> subst hL <;> assumption
  refine key fun S0 => ?_
  have P' := S0.pos
  have eg : L.gee = 1 / L.b21 := by
    have := P'.b21.ne'; have := P'.d2.ne'
    unfold Letters.gee Letters.s; field_simp
  have et : L.tau = 1 / L.b31 := by
    have := P'.b31.ne'; have := P'.d3.ne'
    unfold Letters.tau Letters.t; field_simp
  have eE : L.E = (L.b12 + L.b13 - L.d1) / L.d1 := by
    have := P'.d1.ne'
    unfold Letters.E Letters.p Letters.q; field_simp
  refine hN (higherFirstChord M S0.d1 S0.d2 S0.d3 S0.h12 S0.h13 S0.h23 ?_ ?_)
  · rw [eg, et]
    refine one_div_lt_one_div_of_lt P'.b21 ?_
    subst hL; exact bb
  · rcases h with h | h
    · left; subst hL; exact h
    · right
      rw [eE, eg, div_lt_div_iff₀ P'.d1 P'.b21, one_mul, mul_comm]
      subst hL; exact h

end MinimalityExtra

namespace Minimality.TricappedRows

/-! ### Two examples -/

/-- Every linear image of the solid `exE` is locally Rupert. Here `d₁ = 1`. -/
example (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (exE i)) := by
  obtain ⟨n1, n2, n3⟩ := exE_numbers
  exact tricappedWithHigherFirstChordLocally _ _ _ _ _ _ _ _ _ _ (image_solid exE_solid A) (image_numbers n1 A) (image_numbers n2 A)
    (image_numbers n3 A) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)

/-- A solid with `s = h = t = .9`, `p = .91`, `q = r = .95`, `d = 1.01, 1, 1.05`. -/
noncomputable def exH : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[70 / 137, 70 / 137, -63 / 137], !₂[-10100 / 18686, 9191 / 18686, 9595 / 18686],
    !₂[200 / 371, -180 / 371, 171 / 371]]

theorem exH_solid : Solid exH := by
  have key : ∀ (f : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ f, ∀ j, (j ∈ f → ⟪!₂[a, c, e], exH j⟫ = ⟪!₂[a, c, e], exH i⟫) ∧
      (j ∉ f → ⟪!₂[a, c, e], exH j⟫ < ⟪!₂[a, c, e], exH i⟫)) → ∃ m, IsOuterNormal exH f m := fun f a c e h => ⟨_, h⟩
  intro f hf
  simp only [faces, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-9) (-10) ?_
  on_goal 2 => refine key _ 0 (-19) (-20) ?_
  on_goal 3 => refine key _ (-9) 0 (-10) ?_
  on_goal 4 => refine key _ (-19) 0 (-20) ?_
  on_goal 5 => refine key _ (-91) (-100) 0 ?_
  on_goal 6 => refine key _ (-9) (-10) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 21 21 1 ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 1 101 101 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exH, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)

theorem exH_numbers : IsCapWithNumbers exH 1 2 3 5 (101 / 100) (9191 / 10000) (9595 / 10000) ∧ IsCapWithNumbers exH 2 1 3 6 1 (10 / 9) (95 / 100) ∧
    IsCapWithNumbers exH 3 1 2 4 (21 / 20) (7 / 6) (7 / 6) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exH]

/-- Every linear image of the solid `exH` is locally Rupert. Here `1 < d₁`. -/
example (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (exH i)) := by
  obtain ⟨n1, n2, n3⟩ := exH_numbers
  exact tricappedWithHigherFirstChordLocally _ _ _ _ _ _ _ _ _ _ (image_solid exH_solid A) (image_numbers n1 A) (image_numbers n2 A)
    (image_numbers n3 A) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num))

end Minimality.TricappedRows
