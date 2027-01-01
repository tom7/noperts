module

public import MinimalityExtra.TricappedPastTheWalls
public import MinimalityExtra.TricappedLongerSweep
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

@[expose] public section

/-!
# The reverse sweep, a shape certificate and the rectangle rows for a tetrahedron with three caps

The letters are those of `TricappedMasterRows`. A view has the coefficients `(-1, j, k)` on the edges from the hub to the corners.

* `reversePentagon`, `reverseSweep`: the other turn of the pentagonal views of the longer sweep. If the solid is not locally Rupert then
  `max (s / d₂) (t / d₃) * Y ≤ X` along the whole sweep.
* `shapeCertificate`: together with the row through the apex this is a condition on the shape alone, so such shapes are locally Rupert
  for every metric. `boxShapes` and `boxExample` are a box of shapes and a solid in it.
* `rectangle`: the corners `2` and `3` are not behind the hub in the views of the rectangle `[s, p] × [t, q]`. `rectangleRows` are the
  linear inequalities at its corners.
* `secondQuadratic`: the quadratic inequality on an edge below the rectangle.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval
open Minimality.HubW Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews

namespace Minimality.TricappedRows

variable {x : Fin 7 → ℝ³} {L : Letters} {Q A P T b β v B S : ℝ}

/-! ### The reverse sweep -/

/-- The row for the outline `0 6 3 2 4`, with the peak at the hub or at the cap `6`: the heights of `3`, `2`, `4`, `0` do not rise in this order. -/
def RowC (L : Letters) : Prop := ∀ y z : ℝ, 0 < y → y + z < 1 → L.d1 * (1 - y - z) < 1 → L.d3 * (y + z - 1) < z → L.b21 * y < L.d2 →
  L.b31 * z < L.d3 → 0 < L.d3 * y + L.b32 * z →
  let h := L.h (-1) y z
  h 3 < h 2 → h 2 < h 4 → h 4 < 0 → False

theorem rowC (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) : RowC L := by
  intro y z y0 c1 c2 c3 c4 c5 c6 h h1 h2 h3
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a1, -, -⟩ := numbers F.T M.k1
  obtain ⟨a4, a5, -⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, a8, a9⟩ := numbers F.T.rot M.k3
  rw [a1] at c2; rw [a7] at c3 c5 c6; rw [a5, a4] at c4; rw [a8] at c5; rw [a9] at c6
  have eu : ray x y z = U x (-1) y z := by simp only [ray, U]; module
  have lt : ∀ i j, h i < h j → ⟪x i, ray x y z⟫ < ⟪x j, ray x y z⟫ := fun i j k => by
    rw [eu, real_inner_comm, real_inner_comm (U x (-1) y z) (x j)]; exact (M.lt_iff _ _ _ _ _).2 k
  have h0 : h 0 = 0 := rfl
  refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) (outline06324 M.solid F y0 c1 c2 c3 c4 c5 c6) 0 fun l l1 l2 => ?_)
  fin_cases l
  exacts [absurd rfl l1, absurd rfl l2, Or.inr (lt 3 2 h1), Or.inr (lt 2 4 h2), Or.inr (lt 4 0 (h0 ▸ h3))]

/-- **The pentagon, turned the other way.** If `X < (t / d₃) Y` in the view `a + v n`, then the solid is locally Rupert. The bound `vη` says
that the view is inside the wall `y = η x`. -/
theorem reversePentagon (S0 : Shape L) (hC : RowC L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (v0 : 0 < v) (v1 : L.d1 * v < 1)
    (vη : v < 1 - (1 - L.η) * (b - β * v)) (X0 : 0 < A + v * P) (g1 : L.b31 * (A + v * P) < P + v * T) : False := by
  have P' := S0.pos
  have T' := S0.ratios
  have s1 : L.s < 1 := T'.sp.trans T'.p1
  have v2 : v < 1 := by
    have := mul_le_mul_of_nonneg_right S0.d1 v0.le
    linarith
  have βv := mul_pos H.β0 v0
  have βv1 := mul_lt_mul_of_pos_left v2 H.β0
  have η1 : 0 < 1 - L.η := sub_pos.2 (T'.hr.trans T'.r1)
  obtain ⟨z, hz⟩ : ∃ z, z = b - β * v := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = z + v - 1 := ⟨_, rfl⟩
  have z0 : 0 < z := by linarith [H.βb]
  have zs : z < L.s := by linarith [H.bs]
  have yt : 0 < y + L.t := by
    have := mul_pos v0 (show 0 < 1 - β by linarith [H.βb, H.bs])
    linarith [H.tb]
  have yh : y < L.η * z := by rw [← hz] at vη; linarith
  have Y0 : 0 < P + v * T := (mul_pos P'.b31 X0).trans g1
  have Q0 := F.Q0
  have hm : ∀ θ : ℝ, L.dot (0, 1, 0) (1, -(z + θ), y + θ) = Q * (P + v * T - θ * (1 - β)) := fun θ => by
    simp only [hy, hz, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have hw : ∀ θ : ℝ, L.dot vw (1, -(z + θ), y + θ) = Q * (P + v * T + θ * β) := fun θ => by
    simp only [hy, hz, vw, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have hW : ∀ θ : ℝ, L.dot L.uW (1, -(z + θ), y + θ) = L.K * (Q * (P + v * T - θ * (1 - β))) + Q * (A + v * P - θ * (b - 1 + L.t)) :=
      fun θ => by
    simp only [hy, hz, Letters.uW, Letters.K, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have eη : L.b32 * L.η = L.d3 := mul_div_cancel₀ _ P'.b32.ne'
  have es : L.b21 * L.s = L.d2 := mul_div_cancel₀ _ P'.b21.ne'
  have et : L.b31 * L.t = L.d3 := mul_div_cancel₀ _ P'.b31.ne'
  have dv : v ≤ L.d3 * v := le_mul_of_one_le_left v0.le S0.d3.le
  have tY : L.b31 * L.tau = 1 := by
    have := P'.b31.ne'; have := P'.d3.ne'
    unfold Letters.tau Letters.t; field_simp
  have gap : 0 < L.tau * (P + v * T) - (A + v * P) := by
    have h : 0 < L.b31 * (L.tau * (P + v * T) - (A + v * P)) := by
      rw [mul_sub, ← mul_assoc, tY, one_mul]; linarith
    exact pos_of_mul_pos_right h P'.b31.le
  have K0 : 0 ≤ L.K := by unfold Letters.K; linarith [T'.tk]
  have KY : 0 < L.K * (P + v * T) + (A + v * P) := add_pos_of_nonneg_of_pos (mul_nonneg K0 Y0.le) X0
  have small := (eventually_pos (-1) (sub_pos.2 zs)).and ((eventually_pos (-1) (show 0 < 1 - z by linarith)).and
    ((eventually_pos (-(1 - L.η)) (show 0 < L.η * z - y by linarith)).and ((eventually_pos (b - 1 + L.t - L.tau * (1 - β)) gap).and
    ((eventually_pos (-(1 - β)) Y0).and (eventually_pos (-(L.K * (1 - β) + (b - 1 + L.t))) KY)))))
  obtain ⟨θ, ⟨k1, k2, k3, k4, k5, k6⟩, θ0⟩ := (small.and self_mem_nhdsWithin).exists
  replace θ0 : 0 < θ := θ0
  have neg : ∀ w : ℝ × ℝ × ℝ, L.dot w (-1, z + θ, -(y + θ)) = -L.dot w (1, -(z + θ), y + θ) := fun w => by simp only [Letters.dot]; ring
  refine hC (z + θ) (-(y + θ)) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have e : 1 - (z + θ) - -(y + θ) = v := by rw [hy]; ring
    rw [e]; exact v1
  · have e : z + θ + -(y + θ) - 1 = -v := by rw [hy]; ring
    rw [e]; linarith
  · rw [← es]; exact mul_lt_mul_of_pos_left (by linarith) P'.b21
  · rw [← et]; exact mul_lt_mul_of_pos_left (by linarith) P'.b31
  · have := mul_pos P'.b32 (show 0 < L.η * (z + θ) - (y + θ) by linarith)
    rw [← eη]; linarith
  · rw [h_three, h_two, neg, neg, hm, hw]
    have := mul_pos Q0 θ0
    linarith
  · have k : L.dot L.uW (1, -(z + θ), y + θ) / L.om < L.dot (0, 1, 0) (1, -(z + θ), y + θ) := by
      rw [div_lt_iff₀ P'.om, hW, hm, om_tau S0]
      have := mul_pos Q0 (show 0 < L.tau * (P + v * T - θ * (1 - β)) - (A + v * P - θ * (b - 1 + L.t)) by linarith)
      linear_combination this
    rw [h_two, h_four P', neg, neg, neg_div]
    exact neg_lt_neg k
  · have k : 0 < L.dot L.uW (1, -(z + θ), y + θ) / L.om := by
      refine div_pos ?_ P'.om
      rw [hW]
      have := mul_pos Q0 (show 0 < L.K * (P + v * T - θ * (1 - β)) + (A + v * P - θ * (b - 1 + L.t)) by linarith)
      linear_combination this
    rw [h_four P', neg, neg_div]
    exact neg_lt_zero.2 k

/-- The length of the sweep: `min (1 / d₁) (1 - (1 - h) s)`. -/
noncomputable def Letters.alf (L : Letters) : ℝ := min L.dlt (1 - (1 - L.η) * L.s)

theorem alf_pos (S0 : Shape L) : 0 < L.alf := by
  have T' := S0.ratios
  refine lt_min (dlt_pos S0) ?_
  have h1 := mul_le_mul_of_nonneg_left (T'.sp.trans T'.p1).le (show 0 ≤ 1 - L.η from sub_nonneg.2 (T'.hr.trans T'.r1).le)
  linarith [T'.h0]

/-- An affine inequality that holds inside an interval holds at its ends. -/
theorem closed_interval {a c α u : ℝ} (α0 : 0 < α) (h : ∀ v, 0 < v → v < α → 0 ≤ a + v * c) (u0 : 0 ≤ u) (uα : u ≤ α) : 0 ≤ a + u * c := by
  by_contra hc
  obtain ⟨ε, ⟨k1, k2⟩, ε0⟩ := (((eventually_pos (-((α / 2 - u) * c)) (neg_pos.2 (not_le.1 hc))).and
    (eventually_pos (1 : ℝ) one_pos)).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ε (1 / 2) := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ lt_min ε0 (by norm_num)
  have δ1 : δ ≤ 1 / 2 := hδ ▸ min_le_right _ _
  have δε : δ ≤ ε := hδ ▸ min_le_left _ _
  have v0 : 0 < u + δ * (α / 2 - u) := by
    have h1 := mul_nonneg u0 (sub_nonneg.2 (show δ ≤ 1 by linarith))
    have h2 := mul_pos δ0 α0
    linarith
  have vα : u + δ * (α / 2 - u) < α := by
    have h1 := mul_le_mul_of_nonneg_right uα (sub_nonneg.2 (show δ ≤ 1 by linarith))
    have h2 := mul_pos δ0 α0
    linarith
  have k := h _ v0 vα
  have e : a + (u + δ * (α / 2 - u)) * c = (a + u * c) + δ * ((α / 2 - u) * c) := by ring
  rw [e] at k
  have neg : a + u * c < 0 := not_le.1 hc
  rcases le_or_gt ((α / 2 - u) * c) 0 with q | q
  · have := mul_nonpos_of_nonneg_of_nonpos δ0.le q
    linarith
  · have := mul_le_mul_of_nonneg_right δε q.le
    linarith

example : (0 : ℝ) ≤ 1 + 1 * 0 := closed_interval (α := 1) one_pos (fun _ _ _ => by norm_num) zero_le_one le_rfl

/-- **The two sweeps** in the coordinates of the views in the plane of the base. -/
theorem reverseSweep_flat (M : Model x L) (S0 : Shape L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β)
    (hN : ¬ IsLocallyRupert (univ.image x)) {l : ℝ} (l0 : 0 ≤ l) (lα : l ≤ L.alf) : max L.gee L.tau * (P + l * T) ≤ A + l * P := by
  have P' := S0.pos
  have T' := S0.ratios
  have α0 := alf_pos S0
  have both : ∀ v, 0 < v → v < L.alf → P + v * T ≤ L.b21 * (A + v * P) ∧ P + v * T ≤ L.b31 * (A + v * P) := by
    intro v v0 vα
    obtain ⟨a1, a2⟩ := lt_min_iff.1 vα
    have d1v : L.d1 * v < 1 := by
      have := mul_lt_mul_of_pos_left a1 P'.d1
      rwa [d1_dlt S0] at this
    have v2 : v ≤ 1 := by linarith [dlt_le S0]
    have X := sweep_height_pos S0 F H v0.le v2
    refine ⟨longer_level S0 (rowB M hN) F H v0 d1v.le a2.le, le_of_not_gt fun c => ?_⟩
    have vη : v < 1 - (1 - L.η) * (b - β * v) := by
      have := mul_le_mul_of_nonneg_left (show b - β * v ≤ L.s by linarith [H.bs, mul_nonneg H.β0.le v0.le])
        (show 0 ≤ 1 - L.η from sub_nonneg.2 (T'.hr.trans T'.r1).le)
      linarith
    exact reversePentagon S0 (rowC M hN) F H v0 d1v vη X c
  have G : ∀ c : ℝ, (∀ v, 0 < v → v < L.alf → P + v * T ≤ c * (A + v * P)) → P + l * T ≤ c * (A + l * P) := fun c h => by
    have k := closed_interval (a := c * A - P) (c := c * P - T) α0 (fun v v0 vα => by have := h v v0 vα; linarith) l0 lα
    linarith
  have g1 := G L.b21 fun v v0 vα => (both v v0 vα).1
  have g2 := G L.b31 fun v v0 vα => (both v v0 vα).2
  have eg : L.b21 * L.gee = 1 := by
    have := P'.b21.ne'; have := P'.d2.ne'
    unfold Letters.gee Letters.s; field_simp
  have et : L.b31 * L.tau = 1 := by
    have := P'.b31.ne'; have := P'.d3.ne'
    unfold Letters.tau Letters.t; field_simp
  have key : ∀ b' g : ℝ, 0 < b' → b' * g = 1 → P + l * T ≤ b' * (A + l * P) → g * (P + l * T) ≤ A + l * P := by
    intro b' g b0 e h
    refine le_of_mul_le_mul_left ?_ b0
    rwa [← mul_assoc, e, one_mul]
  rcases max_choice L.gee L.tau with m | m <;> rw [m]
  · exact key _ _ P'.b21 eg g1
  · exact key _ _ P'.b31 et g2

/-- The rows of the views in the plane of the base, in the letters of this file. -/
theorem flatRows_of (S0 : Shape L) (G : Gram L) (R : Rows30 L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β) :
    FlatRows L (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β := by
  have Q0 := F.Q0
  obtain ⟨Q', A', P', T'', b', β', F', H⟩ := exists_flatRows S0 G R
  have eQ : Q' = Q := by
    have h1 := F'.g22; have h2 := F'.g33; have h3 := F'.g23
    have k1 := F.g22; have k2 := F.g33; have k3 := F.g23
    linear_combination -h1 - h2 + 2 * h3 + k1 + k2 - 2 * k3
  rw [eQ] at F'
  have eβ : β' = β := by
    have h : Q * β' = Q * β := by linear_combination -F.g23 + F.g33 + F'.g23 - F'.g33
    exact mul_left_cancel₀ Q0.ne' h
  rw [eβ] at F' H
  have eT : T'' = T - β ^ 2 := by
    have h : Q * T'' = Q * (T - β ^ 2) := by linear_combination -F'.g33 + F.g33
    exact mul_left_cancel₀ Q0.ne' h
  rw [eT] at F' H
  have eb : b' = L.s - S := by
    have h : Q * b' = Q * (L.s - S) := by linear_combination -F'.g12 + F'.g13 + F.g12 - F.g13
    exact mul_left_cancel₀ Q0.ne' h
  rw [eb] at F' H
  have eP : P' = B - S * β := by
    have h : Q * P' = Q * (B - S * β) := by linear_combination -F'.g13 + F.g13
    exact mul_left_cancel₀ Q0.ne' h
  rw [eP] at F' H
  have eA : A' = A - S ^ 2 := by
    have h : Q * A' = Q * (A - S ^ 2) := by linear_combination -F'.g11 + F.g11
    exact mul_left_cancel₀ Q0.ne' h
  rwa [eA] at H

/-- **The reverse sweep.** If the solid is not locally Rupert then `X_l ≥ max g τ Y_l` for `0 ≤ l ≤ α`, where `X_l = A - S² + l (B - S β)`,
`Y_l = B - S β + l (T - β²)`, `g = s / d₂`, `τ = t / d₃`. -/
theorem reverseSweep (M : Model x L) (S0 : Shape L) (R : Rows30 L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β)
    (hN : ¬ IsLocallyRupert (univ.image x)) {l : ℝ} (l0 : 0 ≤ l) (lα : l ≤ L.alf) :
    max L.gee L.tau * (B - S * β + l * (T - β ^ 2)) ≤ A - S ^ 2 + l * (B - S * β) :=
  reverseSweep_flat M S0 F (flatRows_of S0 M.gram R F) hN l0 lα

/-! ### The shape certificate -/

/-- The row through the apex says `X_δ ≤ E Y_δ`. -/
theorem levelRow (S0 : Shape L) (H : MasterRows L A B S β T) :
    A - S ^ 2 + L.dlt * (B - S * β) ≤ L.E * (B - S * β + L.dlt * (T - β ^ 2)) := by
  have δ0 := dlt_pos S0
  have br : 0 ≤ L.s + L.d2 * L.dlt - S - L.dlt * β := by
    have h1 := mul_le_mul_of_nonneg_right (dlt_le S0) H.β0.le
    have h2 := mul_nonneg (zero_le_one.trans S0.d2) δ0.le
    linarith [H.Sβ]
  have h := mul_nonneg br H.j0
  have e : L.E * (B - S * β + L.dlt * (T - β ^ 2)) - (A - S ^ 2 + L.dlt * (B - S * β))
      = (L.dlt * (L.E * T - B - L.gap * β) - (A + L.gap * S - L.E * B) - (L.s + L.d2 * L.dlt) * (L.E * β - S - L.gap))
        + (L.s + L.d2 * L.dlt - S - L.dlt * β) * (L.E * β - S - L.gap) := by ring
  linarith [H.L0]

/-- `Y_δ > 0`. -/
theorem levelPos (S0 : Shape L) (G : Gram L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β) (H : MasterRows L A B S β T) :
    0 < B - S * β + L.dlt * (T - β ^ 2) := by
  have T' := S0.ratios
  have pos : 0 < L.dot (mv L 1 (S + L.dlt * β) L.dlt) (mv L 1 (S + L.dlt * β) L.dlt) := by
    have := G (mv L 1 (S + L.dlt * β) L.dlt).1 (mv L 1 (S + L.dlt * β) L.dlt).2.1 (mv L 1 (S + L.dlt * β) L.dlt).2.2
      (fun h => by simp [mv] at h)
    refine this.trans_eq ?_
    simp only [Letters.dot]; ring
  rw [dot_mv F] at pos
  have k := pos_of_mul_pos_right pos F.Q0.le
  have XY : 0 < (A - S ^ 2 + L.dlt * (B - S * β)) + L.dlt * (B - S * β + L.dlt * (T - β ^ 2)) := by
    linear_combination k
  have E0 : 0 ≤ L.E + L.dlt := by
    unfold Letters.E
    linarith [T'.st, T'.sp, T'.tq, dlt_pos S0]
  have h := levelRow S0 H
  have : 0 < (L.E + L.dlt) * (B - S * β + L.dlt * (T - β ^ 2)) := by linarith
  exact pos_of_mul_pos_right this E0

/-- The bound for the metric: `-P₀ ≤ Ls Y_c`, where `Ls = (2 - s - 2 r) / (c s)` with any `r² ≤ 1 - s`. At `r = √(1 - s)` this is
`(1 - √(1 - s))² / (c s)`. -/
theorem lowerP {s c r B S β T : ℝ} (s0 : 0 < s) (c0 : 0 < c) (c1 : c ≤ 1) (hr : r ^ 2 ≤ 1 - s) (B0 : 0 ≤ B) (S0 : 0 ≤ S) (β0 : 0 < β)
    (Sβ : S + β < s) (s1 : s ≤ 1) (J0 : 0 ≤ B + c * T - (S + c * β)) :
    -(B - S * β) ≤ (2 - s - 2 * r) / (c * s) * (B - S * β + c * (T - β ^ 2)) ∧ 0 ≤ (2 - s - 2 * r) / (c * s) ∧
      0 ≤ B - S * β + c * (T - β ^ 2) := by
  have β1 : β < 1 := by linarith
  have u0 : 0 < 1 - β := by linarith
  have K0 : 0 ≤ 2 - s - 2 * r := by
    have := sq_nonneg (1 - r)
    linarith
  have cs : 0 < c * s := mul_pos c0 s0
  have G0 : 0 < S + c * β := add_pos_of_nonneg_of_pos S0 (mul_pos c0 β0)
  have Yc : (1 - β) * (S + c * β) ≤ B - S * β + c * (T - β ^ 2) := by
    have e : B - S * β + c * (T - β ^ 2) = (B + c * T - (S + c * β)) + (1 - β) * (S + c * β) := by ring
    linarith
  have Y0 : 0 ≤ B - S * β + c * (T - β ^ 2) := (mul_nonneg u0.le G0.le).trans Yc
  refine ⟨?_, div_nonneg K0 cs.le, Y0⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ cs]
  rcases le_or_gt 0 (B - S * β) with p | p
  · have := mul_nonneg p cs.le
    have := mul_nonneg K0 Y0
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B - S * β + c * (T - β ^ 2) := ⟨_, rfl⟩
  rw [← hY] at Yc Y0 ⊢
  have D0 : c * s ≤ s - (1 - c) * β := by
    have := mul_le_mul_of_nonneg_left (show β ≤ s by linarith) (sub_nonneg.2 c1)
    linarith
  have h1 : -(B - S * β) * (c * s) ≤ -(B - S * β) * (s - (1 - c) * β) := mul_le_mul_of_nonneg_left D0 (neg_nonneg.2 p.le)
  refine h1.trans ?_
  have P1 : -(B - S * β) ≤ S * β := by linarith
  have D1 : 0 ≤ s - (1 - c) * β := cs.le.trans D0
  have h2 : -(B - S * β) * ((1 - β) * (S + c * β)) ≤ S * β * Y :=
    mul_le_mul P1 Yc (mul_nonneg u0.le G0.le) (mul_nonneg S0 β0.le)
  have h3 : S * (s - (1 - c) * β) ≤ (s - β) * (S + c * β) := by
    have := mul_nonneg (mul_nonneg c0.le β0.le) (show 0 ≤ s - β - S by linarith)
    linarith
  have h4 : β * (s - β) ≤ (2 - s - 2 * r) * (1 - β) := by
    have := sq_nonneg (1 - β - r)
    linarith
  have h5 : -(B - S * β) * (s - (1 - c) * β) * ((1 - β) * (S + c * β)) ≤ (2 - s - 2 * r) * Y * ((1 - β) * (S + c * β)) := by
    have k1 := mul_le_mul_of_nonneg_right h2 D1
    have k2 := mul_le_mul_of_nonneg_left h3 (mul_nonneg β0.le Y0)
    have k3 := mul_le_mul_of_nonneg_right h4 (mul_nonneg Y0 G0.le)
    linear_combination k1 + k2 + k3
  exact le_of_mul_le_mul_right h5 (mul_pos u0 G0)

example : -((1 : ℝ) - 0 * (1 / 4)) ≤ (2 - 1 / 2 - 2 * 0) / (1 * (1 / 2)) * (1 - 0 * (1 / 4) + 1 * (1 - (1 / 4) ^ 2)) :=
  (lowerP (s := 1 / 2) (c := 1) (r := 0) (B := 1) (S := 0) (β := 1 / 4) (T := 1) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

/-- The elimination of the metric. `Y`, `P`, `T` stand for `Y_δ`, `P₀`, `T₀`, and `X` for `X_δ`. -/
theorem eliminate {X Y P T δ α ρ E Ls κ : ℝ} (δ0 : 0 < δ) (αδ : α ≤ δ) (ρ0 : 0 ≤ ρ) (κ0 : 0 < κ) (Y0 : 0 < Y) (eY : Y = P + δ * T)
    (level : X ≤ E * Y) (sweep : ρ * (Y - (δ - α) * T) ≤ X - (δ - α) * P) (low : -P * κ ≤ Ls * Y) :
    δ * (ρ - E) * κ ≤ (δ - α) * (ρ * κ + (ρ + δ) * Ls) := by
  have h1 : δ * (ρ - E) * Y ≤ (δ - α) * (ρ * Y - (ρ + δ) * P) := by
    have k1 := mul_le_mul_of_nonneg_left sweep δ0.le
    have k2 := mul_le_mul_of_nonneg_left level δ0.le
    have e : δ * T = Y - P := by linarith
    have e' : δ * (ρ * (Y - (δ - α) * T)) = δ * ρ * Y - ρ * (δ - α) * (Y - P) := by rw [← e]; ring
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 κ0.le
  have h3 := mul_le_mul_of_nonneg_left low (mul_nonneg (sub_nonneg.2 αδ) (show 0 ≤ ρ + δ by linarith))
  refine le_of_mul_le_mul_right ?_ Y0
  linear_combination h2 + h3

example : (1 : ℝ) * (0 - 0) * 1 ≤ (1 - 1) * (0 * 1 + (0 + 1) * 0) :=
  eliminate (X := 0) (Y := 1) (P := 1) (T := 0) (by norm_num) le_rfl le_rfl one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **The shape certificate.** A condition on the shape alone under which the solid is locally Rupert, for every metric. Here `ρ` is any number
up to `max (s / d₂) (t / d₃)`, `r` any number with `r² ≤ 1 - s`, and `κ = 1` may be taken if `c ≤ 1 / d₁`. -/
theorem shapeCertificate (M : Model x L) (d1 : 1 ≤ L.d1) (d2 : 1 ≤ L.d2) (d3 : 1 < L.d3) (h12 : L.b12 < L.d1) (h13 : L.b13 < L.d1)
    (h23 : L.b23 < L.d2) {ρ r κ : ℝ} (ρ0 : 0 ≤ ρ) (ρm : ρ ≤ max L.gee L.tau) (hr : r ^ 2 ≤ 1 - L.s) (κ0 : 0 < κ) (κ1 : κ ≤ 1)
    (κc : L.dlt < L.c → κ ≤ L.dlt / L.c - (1 - L.dlt / L.c) * ((2 - L.s - 2 * r) / (L.c * L.s)))
    (gap : (L.dlt - L.alf) * (ρ * κ + (ρ + L.dlt) * ((2 - L.s - 2 * r) / (L.c * L.s))) < L.dlt * (ρ - L.E) * κ) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  refine hN (isLocallyRupert_of_shape (L := L) (fun S0 G R => ?_) M d1 d2 d3 h12 h13 h23)
  obtain ⟨Q, A, B, S, β, T, F⟩ := exists_letters G
  have H := masterRows M S0 R F hN
  have T' := S0.ratios
  have s0 := T'.s0
  have s1 : L.s ≤ 1 := (T'.sp.trans T'.p1).le
  have r0 : 0 < L.r := T'.h0.trans T'.hr
  have c0 : 0 < L.c := by
    have := mul_pos s0 r0
    unfold Letters.c; linarith [T'.sp, T'.p1]
  have c1 : L.c ≤ 1 := by
    have := mul_nonneg s0.le (sub_nonneg.2 T'.r1.le)
    unfold Letters.c; linarith
  have δ0 := dlt_pos S0
  have αδ : L.alf ≤ L.dlt := min_le_left _ _
  have α0 := alf_pos S0
  have J0 := (boundJ S0 H).2
  obtain ⟨low, Ls0, Yc0⟩ := lowerP s0 c0 c1 hr H.B0 H.S0 H.β0 H.Sβ s1 J0
  have Y0 := levelPos S0 G F H
  have T0 : 0 < T - β ^ 2 := sub_pos.2 H.TG
  have κY : κ * (B - S * β + L.c * (T - β ^ 2)) ≤ B - S * β + L.dlt * (T - β ^ 2) := by
    rcases le_or_gt L.c L.dlt with h | h
    · have h1 := mul_le_of_le_one_left Yc0 κ1
      have h2 := mul_le_mul_of_nonneg_right h T0.le
      linarith
    · have h1 := mul_le_mul_of_nonneg_right (κc h) Yc0
      refine h1.trans ?_
      obtain ⟨w, hw⟩ : ∃ w, w = L.dlt / L.c := ⟨_, rfl⟩
      have w1 : w ≤ 1 := hw ▸ (div_le_one c0).2 h.le
      have ew : L.dlt = w * L.c := by rw [hw, div_mul_cancel₀ _ c0.ne']
      rw [← hw, ew]
      have := mul_le_mul_of_nonneg_left low (sub_nonneg.2 w1)
      linear_combination this
  have lowY : -(B - S * β) * κ ≤ (2 - L.s - 2 * r) / (L.c * L.s) * (B - S * β + L.dlt * (T - β ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_right low κ0.le
    have h2 := mul_le_mul_of_nonneg_left κY Ls0
    linear_combination h1 + h2
  have sw := reverseSweep M S0 R F hN α0.le le_rfl
  have sw' : ρ * (B - S * β + L.alf * (T - β ^ 2)) ≤ A - S ^ 2 + L.alf * (B - S * β) := by
    have g0 : 0 < L.gee := div_pos s0 S0.pos.d2
    have m0 : 0 < max L.gee L.tau := g0.trans_le (le_max_left _ _)
    rcases le_or_gt 0 (B - S * β + L.alf * (T - β ^ 2)) with p | p
    · exact (mul_le_mul_of_nonneg_right ρm p).trans sw
    · have X0 : 0 < A - S ^ 2 + L.alf * (B - S * β) :=
        sweep_height_pos S0 F (flatRows_of S0 G R F) α0.le (αδ.trans (dlt_le S0))
      exact (mul_nonpos_of_nonneg_of_nonpos ρ0 p.le).trans X0.le
  have k := eliminate (X := A - S ^ 2 + L.dlt * (B - S * β)) (Y := B - S * β + L.dlt * (T - β ^ 2)) (P := B - S * β) (T := T - β ^ 2)
    δ0 αδ ρ0 κ0 Y0 rfl (levelRow S0 H) (by linear_combination sw') lowY
  linarith

/-- The certificate in the numbers of the caps. -/
theorem _root_.MinimalityExtra.tricappedWithShapeCertificateLocally :
    MinimalityExtra.TricappedWithShapeCertificateLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ p q r s t h ρ w κ hS n1 n2 n3 c1 c2 c3 h12 h13 h23 ep eq er es et eh E c α m ρ0 ρm hw κ0 κ1 κc gap
  replace hS : Solid x := hS
  obtain ⟨L, hL⟩ : ∃ L, L = lettersOf x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ := ⟨_, rfl⟩
  have M : Model x L := by
    subst hL; exact ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have d1 : 1 ≤ L.d1 := by subst hL; exact c1
  have d2 : 1 ≤ L.d2 := by subst hL; exact c2
  have d3 : 1 < L.d3 := by subst hL; exact c3
  have k12 : L.b12 < L.d1 := by subst hL; exact h12
  have k13 : L.b13 < L.d1 := by subst hL; exact h13
  have k23 : L.b23 < L.d2 := by subst hL; exact h23
  by_contra hN
  have key : (Shape L → False) → False := fun k => hN (isLocallyRupert_of_shape (fun S0 _ _ => k S0) M d1 d2 d3 k12 k13 k23)
  refine key fun S0 => hN ?_
  have P' := S0.pos
  have quot : ∀ {a b y : ℝ}, 0 < a → a * y = b → b / a = y := fun a0 e => by rw [← e, mul_div_cancel_left₀ _ a0.ne']
  have ws : L.s = s := by
    have k : L.b21 * s = L.d2 := by subst hL; exact es
    exact quot P'.b21 k
  have wp : L.p = p := by
    have k : L.d1 * p = L.b12 := by subst hL; exact ep
    exact quot P'.d1 k
  have wq : L.q = q := by
    have k : L.d1 * q = L.b13 := by subst hL; exact eq
    exact quot P'.d1 k
  have wr : L.r = r := by
    have k : L.d2 * r = L.b23 := by subst hL; exact er
    exact quot P'.d2 k
  have wt : L.t = t := by
    have k : L.b31 * t = L.d3 := by subst hL; exact et
    exact quot P'.b31 k
  have wh : L.η = h := by
    have k : L.b32 * h = L.d3 := by subst hL; exact eh
    exact quot P'.b32 k
  have e1 : L.d1 = d₁ := by subst hL; rfl
  have e2 : L.d2 = d₂ := by subst hL; rfl
  have e3 : L.d3 = d₃ := by subst hL; rfl
  have wc : L.c = c := by unfold Letters.c; rw [ws, wr]
  have wd : L.dlt = 1 / d₁ := by rw [Letters.dlt, e1]
  have wE : L.E = E := by unfold Letters.E; rw [wp, wq]
  have wa : L.alf = α := by unfold Letters.alf; rw [wd, wh, ws]
  have wg : L.gee = s / d₂ := by rw [Letters.gee, ws, e2]
  have wu : L.tau = t / d₃ := by rw [Letters.tau, wt, e3]
  refine shapeCertificate M d1 d2 d3 k12 k13 k23 (ρ := ρ) (r := w) (κ := κ) ρ0 (by rw [wg, wu]; exact ρm) (by rw [ws]; exact hw) κ0 κ1
    (by rw [wd, wc, ws]; exact κc) (by rw [wd, wa, wc, ws, wE]; exact gap)

/-! ### A box of shapes -/

/-- All shapes of a box are locally Rupert, for every metric. -/
theorem boxShapes (M : Model x L) (d1 : 1 ≤ L.d1) (d1' : L.d1 < 1002 / 1000) (d2 : 1 ≤ L.d2) (d3 : 1 < L.d3) (d3' : L.d3 < 1032 / 1000)
    (h12 : L.b12 < L.d1) (h13 : L.b13 < L.d1) (h23 : L.b23 < L.d2) (s0 : 796 / 1000 < L.s) (s1 : L.s < 799 / 1000) 
    (p1 : L.p < 815 / 1000) (q1 : L.q < 985 / 1000) (r0 : 972 / 1000 < L.r) (r1 : L.r < 975 / 1000)
    (η0 : 969 / 1000 < L.η) (t0 : 953 / 1000 < L.t) : IsLocallyRupert (univ.image x) := by
  have d10 : 0 < L.d1 := zero_lt_one.trans_le d1
  have d30 : 0 < L.d3 := zero_lt_one.trans d3
  have δ0 : 998 / 1000 < L.dlt := by
    unfold Letters.dlt
    rw [lt_div_iff₀ d10]; linarith
  have δ1 : L.dlt ≤ 1 := (div_le_one d10).2 d1
  have τ0 : 923 / 1000 ≤ L.tau := by
    unfold Letters.tau
    rw [le_div_iff₀ d30]; linarith
  have c0 : 977 / 1000 < L.c := by
    have h := mul_lt_mul s1 (show 1 - L.r ≤ 28 / 1000 by linarith) (by linarith) (by norm_num : (0 : ℝ) ≤ 799 / 1000)
    unfold Letters.c; linarith
  have c1 : L.c < 981 / 1000 := by
    have h := mul_lt_mul s0 (show 25 / 1000 ≤ 1 - L.r by linarith) (by norm_num) (by linarith : (0 : ℝ) ≤ L.s)
    unfold Letters.c; linarith
  have α0 : 975 / 1000 ≤ L.alf := by
    refine le_min (by linarith) ?_
    have h := mul_le_mul (show 1 - L.η ≤ 31 / 1000 by linarith) s1.le (by linarith) (by norm_num : (0 : ℝ) ≤ 31 / 1000)
    linarith
  have αδ : L.alf ≤ L.dlt := min_le_left _ _
  have E1 : L.E ≤ 8 / 10 := by unfold Letters.E; linarith
  have cs : 777 / 1000 ≤ L.c * L.s := by
    have h := mul_le_mul c0.le s0.le (by norm_num) (by linarith : (0 : ℝ) ≤ L.c)
    linarith
  have cs0 : 0 < L.c * L.s := by linarith
  have Ls : (2 - L.s - 2 * (448 / 1000)) / (L.c * L.s) ≤ 4 / 10 := by
    rw [div_le_iff₀ cs0]; linarith
  have Ls0 : 0 ≤ (2 - L.s - 2 * (448 / 1000)) / (L.c * L.s) := div_nonneg (by linarith) cs0.le
  refine shapeCertificate M d1 d2 d3 h12 h13 h23 (ρ := 923 / 1000) (r := 448 / 1000) (κ := 1) (by norm_num) (τ0.trans (le_max_right _ _))
    (by linarith) one_pos le_rfl (fun h => by linarith) ?_
  have h1 : (923 / 1000 + L.dlt) * ((2 - L.s - 2 * (448 / 1000)) / (L.c * L.s)) ≤ (1923 / 1000) * (4 / 10) :=
    mul_le_mul (by linarith) Ls Ls0 (by norm_num)
  have h2 : (L.dlt - L.alf) * (923 / 1000 * 1 + (923 / 1000 + L.dlt) * ((2 - L.s - 2 * (448 / 1000)) / (L.c * L.s))) ≤
      (25 / 1000) * (17 / 10) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (by norm_num) (mul_nonneg (by linarith) Ls0)) (by norm_num)
  have h3 : (998 / 1000) * (123 / 1000) ≤ L.dlt * (923 / 1000 - L.E) := mul_le_mul δ0.le (by linarith) (by norm_num) (by linarith)
  linarith

/-- A solid with `s = .797`, `p = .8145`, `q = .9845`, `r = .9735`, `h = .971`, `t = .9535`, `d = 1, 1, 1.01`. -/
noncomputable def exBox : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[196142000 / 386897303, 192607000 / 386897303, -187021397 / 386897303],
    !₂[-1000 / 1799, 1629 / 3598, 1969 / 3598], !₂[2000000 / 3551759, -1594000 / 3551759, 1551759 / 3551759]]

theorem exBox_solid : Solid exBox := by
  have key : ∀ (f : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ f, ∀ j, (j ∈ f → ⟪!₂[a, c, e], exBox j⟫ = ⟪!₂[a, c, e], exBox i⟫) ∧
      (j ∉ f → ⟪!₂[a, c, e], exBox j⟫ < ⟪!₂[a, c, e], exBox i⟫)) → ∃ m, IsOuterNormal exBox f m := fun f a c e h => ⟨_, h⟩
  intro f hf
  simp only [faces, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-971) (-1000) ?_
  on_goal 2 => refine key _ 0 (-1947) (-2000) ?_
  on_goal 3 => refine key _ (-1907) 0 (-2000) ?_
  on_goal 4 => refine key _ (-1969) 0 (-2000) ?_
  on_goal 5 => refine key _ (-1629) (-2000) 0 ?_
  on_goal 6 => refine key _ (-797) (-1000) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 101 101 1 ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 0 1 1 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exBox, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)

theorem exBox_numbers : IsCapWithNumbers exBox 1 2 3 5 1 (8145 / 10000) (9845 / 10000) ∧
    IsCapWithNumbers exBox 2 1 3 6 1 (1000 / 797) (9735 / 10000) ∧ IsCapWithNumbers exBox 3 1 2 4 (101 / 100) (2020 / 1907) (1010 / 971) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exBox]

/-- Every linear image of this solid is locally Rupert. -/
theorem boxExample (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (exBox i)) := by
  obtain ⟨n1, n2, n3⟩ := exBox_numbers
  have hS := image_solid exBox_solid A
  have M : Model (fun i => A (exBox i)) (lettersOf (fun i => A (exBox i)) 1 (8145 / 10000) (9845 / 10000) 1 (1000 / 797) (9735 / 10000)
      (101 / 100) (2020 / 1907) (1010 / 971)) :=
    ⟨hS.injective, hS, image_numbers n1 A, image_numbers n2 A, image_numbers n3 A, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine boxShapes M ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [lettersOf, Letters.p, Letters.q, Letters.r, Letters.s, Letters.t, Letters.η]

/-! ### The views of the rectangle -/

/-- The sides of the shadow in the view `(-1, j, k)` with `s < j < p`, `0 < k < q`, `j + k > 1`. -/
structure Sides (x : Fin 7 → ℝ³) (L : Letters) (j k : ℝ) (u : ℝ³) : Prop where
  u0 : u ≠ 0
  lt : ∀ i l, L.h (-1) j k i < L.h (-1) j k l → ⟪x i, u⟫ < ⟪x l, u⟫
  a03 : Side x u 0 3
  m1 : j < L.d2 * (j + k - 1) → Side x u 3 6 ∧ Side x u 6 1
  m0 : L.d2 * (j + k - 1) < j → Side x u 3 1
  w1 : k < L.d3 * (j + k - 1) → Side x u 1 4
  w0 : L.d3 * (j + k - 1) < k → Side x u 1 2
  hi : L.t < k → Side x u 2 0 ∧ (k < L.d3 * (j + k - 1) → Side x u 4 2)
  lo : k < L.t → Side x u 4 0 ∧ (L.d3 * (j + k - 1) < k → Side x u 2 4)

theorem sides (M : Model x L) (S0 : Shape L) {j k : ℝ} (sj : L.s < j) (jp : j < L.p) (k0 : 0 < k) (kq : k < L.q) (n0 : 0 < j + k - 1) :
    ∃ u, Sides x L j k u := by
  have P := S0.pos
  have T' := S0.ratios
  have j0 : 0 < j := T'.s0.trans sj
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a1, a2, a3⟩ := numbers F.T M.k1
  obtain ⟨a4, a5, a6⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, a8, a9⟩ := numbers F.T.rot M.k3
  obtain ⟨u, hu⟩ : ∃ u, u = U x (-1) j k := ⟨_, rfl⟩
  have z1 : -⟪e, u⟫ = 1 := by
    rw [hu]; simp only [U, inner_add_right, real_inner_smul_right, F.e1, F.e2, F.e3]; ring
  have z2 : -⟪f, u⟫ = -j := by
    rw [hu]; simp only [U, inner_add_right, real_inner_smul_right, F.f1, F.f2, F.f3]; ring
  have z3 : -⟪g, u⟫ = -k := by
    rw [hu]; simp only [U, inner_add_right, real_inner_smul_right, F.g1, F.g2, F.g3]; ring
  have u0 : u ≠ 0 := by
    intro h
    rw [h, inner_zero_right, neg_zero] at z1
    exact zero_ne_one z1
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  obtain ⟨m1, h1⟩ := M.solid {1, 2, 3} (by decide)
  obtain ⟨m2, h2⟩ := M.solid {0, 3, 5} (by decide)
  obtain ⟨m3, h3⟩ := M.solid {0, 2, 5} (by decide)
  obtain ⟨m4, h4⟩ := M.solid {0, 3, 6} (by decide)
  obtain ⟨m5, h5⟩ := M.solid {0, 1, 6} (by decide)
  obtain ⟨m6, h6⟩ := M.solid {0, 2, 4} (by decide)
  obtain ⟨m7, h7⟩ := M.solid {0, 1, 4} (by decide)
  obtain ⟨m9, h9⟩ := M.solid {1, 3, 6} (by decide)
  obtain ⟨m10, h10⟩ := M.solid {1, 2, 4} (by decide)
  obtain ⟨GA1, GA1p, c1⟩ := s1 _ h1
  obtain ⟨GA2, GA2p, c2⟩ := s2 _ h2
  obtain ⟨GA3, GA3p, c3⟩ := s3 _ h3
  obtain ⟨GA4, GA4p, c4⟩ := s4 _ h4
  obtain ⟨GA5, GA5p, c5⟩ := s5 _ h5
  obtain ⟨GA6, GA6p, c6⟩ := s6 _ h6
  obtain ⟨GA7, GA7p, c7⟩ := s7 _ h7
  obtain ⟨GA9, GA9p, c9⟩ := s9 _ h9
  obtain ⟨GA10, GA10p, c10⟩ := s10 _ h10
  have p1 : 0 < ⟪m1, u⟫ := by
    rw [c1, z1, z2, z3]
    exact neg_pos.2 (mul_neg_of_pos_of_neg GA1p (by linarith))
  have p2 : 0 < ⟪m2, u⟫ := by
    rw [c2, z1, z2, ← a1, ← a2]
    have h := (lt_div_iff₀ P.d1).1 jp
    exact mul_pos GA2p (by linarith)
  have p3 : 0 < ⟪m3, u⟫ := by
    rw [c3, z1, z3, ← a1, ← a3]
    have h := (lt_div_iff₀ P.d1).1 kq
    exact mul_pos GA3p (by linarith)
  have p4 : ⟪m4, u⟫ < 0 := by
    have e4 : ⟪m4, u⟫ = GA4 * (L.b21 * (L.s - j)) := by
      rw [c4, z1, z2, ← a4, ← a5]
      have : L.b21 * L.s = L.d2 := mul_div_cancel₀ _ P.b21.ne'
      linear_combination (-GA4) * this
    rw [e4]; exact mul_neg_of_pos_of_neg GA4p (mul_neg_of_pos_of_neg P.b21 (sub_neg.2 sj))
  have p5 : ⟪m5, u⟫ < 0 := by
    rw [c5, z2, z3, ← a4, ← a6]
    have h1 := mul_pos P.d2 k0
    have h2 := mul_pos S0.b230 j0
    exact mul_neg_of_pos_of_neg GA5p (by linarith)
  have p7 : ⟪m7, u⟫ < 0 := by
    rw [c7, z2, z3, ← a7, ← a9]
    have h1 := mul_pos P.d3 j0
    have h2 := mul_pos P.b32 k0
    exact mul_neg_of_pos_of_neg GA7p (by linarith)
  have p6n : L.t < k → ⟪m6, u⟫ < 0 := fun tk => by
    rw [c6, z1, z3, ← a7, ← a8]
    have h := (div_lt_iff₀ P.b31).1 tk
    exact mul_neg_of_pos_of_neg GA6p (by linarith)
  have p6p : k < L.t → 0 < ⟪m6, u⟫ := fun tk => by
    rw [c6, z1, z3, ← a7, ← a8]
    have h := (lt_div_iff₀ P.b31).1 tk
    exact mul_pos GA6p (by linarith)
  have e9 : ⟪m9, u⟫ = GA9 * (L.d2 * (j + k - 1) - j) := by
    rw [c9]
    unfold E2
    rw [z1, z2, z3, ← a4]; ring
  have e10 : ⟪m10, u⟫ = GA10 * (L.d3 * (j + k - 1) - k) := by
    rw [c10, z1, z2, z3, ← a7]; ring
  have p9p : j < L.d2 * (j + k - 1) → 0 < ⟪m9, u⟫ := fun h => by rw [e9]; exact mul_pos GA9p (sub_pos.2 h)
  have p9n : L.d2 * (j + k - 1) < j → ⟪m9, u⟫ < 0 := fun h => by rw [e9]; exact mul_neg_of_pos_of_neg GA9p (sub_neg.2 h)
  have p10p : k < L.d3 * (j + k - 1) → 0 < ⟪m10, u⟫ := fun h => by rw [e10]; exact mul_pos GA10p (sub_pos.2 h)
  have p10n : L.d3 * (j + k - 1) < k → ⟪m10, u⟫ < 0 := fun h => by rw [e10]; exact mul_neg_of_pos_of_neg GA10p (sub_neg.2 h)
  refine ⟨u, ?_⟩
  exact
    { u0 := u0
      lt := fun i l h => by rw [hu, real_inner_comm, real_inner_comm (U x _ _ _) (x l)]; exact (M.lt_iff _ _ _ _ _).2 h
      a03 := side h2 h4 p2 p4 0 3
      m1 := fun h => ⟨side h9 h4 (p9p h) p4 3 6, side h9 h5 (p9p h) p5 6 1⟩
      m0 := fun h => side h1 h9 p1 (p9n h) 3 1
      w1 := fun h => side h10 h7 (p10p h) p7 1 4
      w0 := fun h => side h1 h10 p1 (p10n h) 1 2
      hi := fun tk => ⟨side h3 h6 p3 (p6n tk) 2 0, fun h => side h10 h6 (p10p h) (p6n tk) 4 2⟩
      lo := fun kt => ⟨side h6 h7 (p6p kt) p7 4 0, fun h => side h6 h10 (p6p kt) (p10n h) 2 4⟩ }

/-! ### The three outlines that are needed -/

/-- The view has `2` behind the hub and `3` in front of it, and the cap `6` is in the outline. -/
theorem rectB (M : Model x L) (S0 : Shape L) {j k : ℝ} (sj : L.s < j) (jp : j < L.p) (tk : L.t < k) (kq : k < L.q)
    (t2 : j < L.d2 * (j + k - 1)) (t3 : L.d3 * (j + k - 1) < k ∨ k < L.d3 * (j + k - 1))
    (hm : L.dot (0, 1, 0) (-1, j, k) < 0) (hw : 0 < L.dot vw (-1, j, k))
    (hl : L.dot (1, 0, 0) (-1, j, k) < L.dot L.uM (-1, j, k) / L.mu ∨
      (L.dot (1, 0, 0) (-1, j, k) < L.dot (0, 1, 0) (-1, j, k) ∧ L.dot (1, 0, 0) (-1, j, k) < L.dot L.uW (-1, j, k) / L.om)) :
    IsLocallyRupert (univ.image x) := by
  have P := S0.pos
  have T' := S0.ratios
  obtain ⟨u, F⟩ := sides M S0 sj jp (T'.t0.trans tk) kq (by linarith [T'.st])
  have h0 : L.h (-1) j k 0 = 0 := rfl
  have v0 : ⟪x 0, u⟫ < ⟪x 3, u⟫ := F.lt 0 3 (by rw [h_three, h0]; exact hw)
  have v2 : ⟪x 2, u⟫ < ⟪x 0, u⟫ := F.lt 2 0 (by rw [h_two, h0]; exact hm)
  have H1 := F.a03
  obtain ⟨H2, H3⟩ := F.m1 t2
  obtain ⟨H0, H6⟩ := F.hi tk
  have v1 : ⟪x 1, u⟫ < ⟪x 6, u⟫ ∨ (⟪x 1, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 1, u⟫ < ⟪x 4, u⟫) := by
    rcases hl with h | ⟨h, h'⟩
    · exact Or.inl (F.lt 1 6 (by rw [h_one, h_six P]; exact h))
    · exact Or.inr ⟨F.lt 1 2 (by rw [h_one, h_two]; exact h), F.lt 1 4 (by rw [h_one, h_four P]; exact h')⟩
  rcases t3 with t3 | t3
  · have O : HasOutline x u ![0, 3, 6, 1, 2] := ⟨F.u0, fun i => by fin_cases i; exacts [H1, H2, H3, F.w0 t3, H0]⟩
    refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 1 fun l l1 l2 => ?_
    fin_cases l
    exacts [Or.inr v0, absurd rfl l1, absurd rfl l2, v1.imp_right And.left, Or.inr v2]
  · have v4 : ⟪x 4, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 4, u⟫ < ⟪x 2, u⟫ := by
      have k4 : L.dot L.uW (-1, j, k) / L.om < max (L.dot (1, 0, 0) (-1, j, k)) (L.dot (0, 1, 0) (-1, j, k)) := by
        have eW : L.dot L.uW (-1, j, k) = L.dot (1, 0, 0) (-1, j, k) + L.k * L.dot (0, 1, 0) (-1, j, k) - L.t * L.dot vw (-1, j, k) := by
          simp only [Letters.dot, Letters.uW, vw]; ring
        rw [eW]
        rcases lt_or_ge (L.dot (1, 0, 0) (-1, j, k)) 0 with a | a
        · exact insertedBelow S0 a hm hw.le
        · refine lt_of_lt_of_le ?_ (le_max_left _ _)
          rw [div_lt_iff₀ P.om, om_tau S0]
          have tau : 0 < L.tau := div_pos T'.t0 P.d3
          have om : 1 ≤ L.K + L.tau := by unfold Letters.K; linarith [T'.tk]
          have h1 := le_mul_of_one_le_right a om
          have h2 := mul_neg_of_pos_of_neg (T'.t0.trans T'.tk) hm
          have h3 := mul_pos T'.t0 hw
          linarith
      rcases lt_max_iff.1 k4 with h | h
      · exact Or.inl (F.lt 4 1 (by rw [h_four P, h_one]; exact h))
      · exact Or.inr (F.lt 4 2 (by rw [h_four P, h_two]; exact h))
    have O : HasOutline x u ![0, 3, 6, 1, 4, 2] := ⟨F.u0, fun i => by fin_cases i; exacts [H1, H2, H3, F.w1 t3, H6 t3, H0]⟩
    refine LeverPentagon.locallyRupert_of_outline (k := 5) (by norm_num) (by decide) O 1 fun l l1 l2 => ?_
    fin_cases l
    exacts [Or.inr v0, absurd rfl l1, absurd rfl l2, v1.imp_right And.right, v4, Or.inr v2]

/-- The view has `3` behind the hub and `2` in front of it, above the wall `k = t`. -/
theorem rectC (M : Model x L) (S0 : Shape L) {j k : ℝ} (sj : L.s < j) (jp : j < L.p) (tk : L.t < k) (kq : k < L.q)
    (t2 : L.d2 * (j + k - 1) < j ∨ j < L.d2 * (j + k - 1)) (t3 : L.d3 * (j + k - 1) < k ∨ k < L.d3 * (j + k - 1))
    (hm : 0 < L.dot (0, 1, 0) (-1, j, k)) (hw : L.dot vw (-1, j, k) < 0)
    (lW : L.dot (1, 0, 0) (-1, j, k) < L.dot L.uW (-1, j, k) / L.om)
    (hM : L.dot L.uM (-1, j, k) / L.mu < L.dot (1, 0, 0) (-1, j, k) ∨ L.dot L.uM (-1, j, k) / L.mu < L.dot vw (-1, j, k)) :
    IsLocallyRupert (univ.image x) := by
  have P := S0.pos
  have T' := S0.ratios
  obtain ⟨u, F⟩ := sides M S0 sj jp (T'.t0.trans tk) kq (by linarith [T'.st])
  have h0 : L.h (-1) j k 0 = 0 := rfl
  have v0 : ⟪x 3, u⟫ < ⟪x 0, u⟫ := F.lt 3 0 (by rw [h_three, h0]; exact hw)
  have v2 : ⟪x 0, u⟫ < ⟪x 2, u⟫ := F.lt 0 2 (by rw [h_two, h0]; exact hm)
  have v4 : ⟪x 1, u⟫ < ⟪x 4, u⟫ := F.lt 1 4 (by rw [h_one, h_four P]; exact lW)
  have v6 : ⟪x 6, u⟫ < ⟪x 3, u⟫ ∨ ⟪x 6, u⟫ < ⟪x 1, u⟫ := by
    rcases hM with h | h
    · exact Or.inr (F.lt 6 1 (by rw [h_one, h_six P]; exact h))
    · exact Or.inl (F.lt 6 3 (by rw [h_three, h_six P]; exact h))
  have H1 := F.a03
  obtain ⟨H0, H6⟩ := F.hi tk
  rcases t2 with t2 | t2
  · have H2 := F.m0 t2
    rcases t3 with t3 | t3
    · have O : HasOutline x u ![0, 3, 1, 2] := ⟨F.u0, fun i => by fin_cases i; exacts [H1, H2, F.w0 t3, H0]⟩
      refine LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) (by decide) O 2 fun l l1 l2 => ?_
      fin_cases l
      exacts [Or.inl v2, Or.inl v0, absurd rfl l1, absurd rfl l2]
    · have O : HasOutline x u ![0, 3, 1, 4, 2] := ⟨F.u0, fun i => by fin_cases i; exacts [H1, H2, F.w1 t3, H6 t3, H0]⟩
      refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 3 fun l l1 l2 => ?_
      fin_cases l
      exacts [Or.inl v2, Or.inl v0, Or.inr v4, absurd rfl l1, absurd rfl l2]
  · obtain ⟨H2, H3⟩ := F.m1 t2
    rcases t3 with t3 | t3
    · have O : HasOutline x u ![0, 3, 6, 1, 2] := ⟨F.u0, fun i => by fin_cases i; exacts [H1, H2, H3, F.w0 t3, H0]⟩
      refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 3 fun l l1 l2 => ?_
      fin_cases l
      exacts [Or.inl v2, Or.inl v0, v6, absurd rfl l1, absurd rfl l2]
    · have O : HasOutline x u ![0, 3, 6, 1, 4, 2] := ⟨F.u0, fun i => by fin_cases i; exacts [H1, H2, H3, F.w1 t3, H6 t3, H0]⟩
      refine LeverPentagon.locallyRupert_of_outline (k := 5) (by norm_num) (by decide) O 4 fun l l1 l2 => ?_
      fin_cases l
      exacts [Or.inl v2, Or.inl v0, v6, Or.inr v4, absurd rfl l1, absurd rfl l2]

/-- The same below the wall `k = t`: the cap `4` is now between `0` and the rest, and must be in front of the hub. -/
theorem rectD (M : Model x L) (S0 : Shape L) {j k : ℝ} (sj : L.s < j) (jp : j < L.p) (k0 : 0 < k) (kt : k < L.t) (n0 : 0 < j + k - 1)
    (t2 : L.d2 * (j + k - 1) < j ∨ j < L.d2 * (j + k - 1)) (t3 : L.d3 * (j + k - 1) < k ∨ k < L.d3 * (j + k - 1))
    (hw : L.dot vw (-1, j, k) < 0) (hW : 0 < L.dot L.uW (-1, j, k) / L.om)
    (lm : L.dot (1, 0, 0) (-1, j, k) < L.dot (0, 1, 0) (-1, j, k)) (lW : L.dot (1, 0, 0) (-1, j, k) < L.dot L.uW (-1, j, k) / L.om)
    (hM : L.dot L.uM (-1, j, k) / L.mu < L.dot (1, 0, 0) (-1, j, k) ∨ L.dot L.uM (-1, j, k) / L.mu < L.dot vw (-1, j, k)) :
    IsLocallyRupert (univ.image x) := by
  have P := S0.pos
  have T' := S0.ratios
  obtain ⟨u, F⟩ := sides M S0 sj jp k0 (kt.trans T'.tq) n0
  have h0 : L.h (-1) j k 0 = 0 := rfl
  have v0 : ⟪x 3, u⟫ < ⟪x 0, u⟫ := F.lt 3 0 (by rw [h_three, h0]; exact hw)
  have v5 : ⟪x 0, u⟫ < ⟪x 4, u⟫ := F.lt 0 4 (by rw [h_four P, h0]; exact hW)
  have v4 : ⟪x 1, u⟫ < ⟪x 4, u⟫ := F.lt 1 4 (by rw [h_one, h_four P]; exact lW)
  have v1 : ⟪x 1, u⟫ < ⟪x 2, u⟫ := F.lt 1 2 (by rw [h_one, h_two]; exact lm)
  have v6 : ⟪x 6, u⟫ < ⟪x 3, u⟫ ∨ ⟪x 6, u⟫ < ⟪x 1, u⟫ := by
    rcases hM with h | h
    · exact Or.inr (F.lt 6 1 (by rw [h_one, h_six P]; exact h))
    · exact Or.inl (F.lt 6 3 (by rw [h_three, h_six P]; exact h))
  have m4 : L.h (-1) j k 2 < L.h (-1) j k 4 → ⟪x 2, u⟫ < ⟪x 4, u⟫ := F.lt 2 4
  have H1 := F.a03
  obtain ⟨H0, H6⟩ := F.lo kt
  rcases t2 with t2 | t2
  · have H2 := F.m0 t2
    rcases t3 with t3 | t3
    · have O : HasOutline x u ![0, 3, 1, 2, 4] := ⟨F.u0, fun i => by fin_cases i; exacts [H1, H2, F.w0 t3, H6 t3, H0]⟩
      by_cases c : L.h (-1) j k 2 < L.h (-1) j k 4
      · refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 4 fun l l1 l2 => ?_
        fin_cases l
        exacts [absurd rfl l2, Or.inl v0, Or.inr v1, Or.inr (m4 c), absurd rfl l1]
      · refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 3 fun l l1 l2 => ?_
        fin_cases l
        exacts [Or.inl v5, Or.inl v0, Or.inr v1, absurd rfl l1, absurd rfl l2]
    · have O : HasOutline x u ![0, 3, 1, 4] := ⟨F.u0, fun i => by fin_cases i; exacts [H1, H2, F.w1 t3, H0]⟩
      refine LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) (by decide) O 3 fun l l1 l2 => ?_
      fin_cases l
      exacts [absurd rfl l2, Or.inl v0, Or.inr v4, absurd rfl l1]
  · obtain ⟨H2, H3⟩ := F.m1 t2
    rcases t3 with t3 | t3
    · have O : HasOutline x u ![0, 3, 6, 1, 2, 4] := ⟨F.u0, fun i => by fin_cases i; exacts [H1, H2, H3, F.w0 t3, H6 t3, H0]⟩
      by_cases c : L.h (-1) j k 2 < L.h (-1) j k 4
      · refine LeverPentagon.locallyRupert_of_outline (k := 5) (by norm_num) (by decide) O 5 fun l l1 l2 => ?_
        fin_cases l
        exacts [absurd rfl l2, Or.inl v0, v6, Or.inr v1, Or.inr (m4 c), absurd rfl l1]
      · refine LeverPentagon.locallyRupert_of_outline (k := 5) (by norm_num) (by decide) O 4 fun l l1 l2 => ?_
        fin_cases l
        exacts [Or.inl v5, Or.inl v0, v6, Or.inr v1, absurd rfl l1, absurd rfl l2]
    · have O : HasOutline x u ![0, 3, 6, 1, 4] := ⟨F.u0, fun i => by fin_cases i; exacts [H1, H2, H3, F.w1 t3, H0]⟩
      refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 4 fun l l1 l2 => ?_
      fin_cases l
      exacts [absurd rfl l2, Or.inl v0, v6, Or.inr v4, absurd rfl l1]

/-! ### The two ties -/

/-- The squared length of the view in the heights. -/
theorem norm_view (G : Gram L) (j k : ℝ) :
    0 < -L.dot (1, 0, 0) (-1, j, k) + j * L.dot (0, 1, 0) (-1, j, k) + k * L.dot vw (-1, j, k) := by
  have := G (-1) j k (fun h => by norm_num at h)
  refine this.trans_eq ?_
  simp only [Letters.dot, vw]; ring

theorem heights_M (j k : ℝ) : L.dot L.uM (-1, j, k)
    = L.dot (1, 0, 0) (-1, j, k) - L.s * L.dot (0, 1, 0) (-1, j, k) + L.s * L.r * L.dot vw (-1, j, k) := by
  simp only [Letters.dot, Letters.uM, vw]; ring

theorem heights_W (j k : ℝ) : L.dot L.uW (-1, j, k)
    = L.dot (1, 0, 0) (-1, j, k) + L.k * L.dot (0, 1, 0) (-1, j, k) - L.t * L.dot vw (-1, j, k) := by
  simp only [Letters.dot, Letters.uW, vw]; ring

/-- The view with `3` at the level of the hub and `2` in front. -/
theorem tieW (S0 : Shape L) {a m : ℝ} (m0 : 0 < m) (am : a < m) :
    a < (a + L.k * m - L.t * 0) / L.om ∧ ((a - L.s * m + L.s * L.r * 0) / L.mu < a ∨ (a - L.s * m + L.s * L.r * 0) / L.mu < 0) := by
  have P := S0.pos
  have T' := S0.ratios
  have tau : 0 < L.tau := div_pos T'.t0 P.d3
  have tau1 : L.tau < L.t := by
    unfold Letters.tau
    exact div_lt_self T'.t0 S0.d3
  have k0 : 0 < L.k := T'.t0.trans T'.tk
  constructor
  · rw [lt_div_iff₀ P.om, om_tau S0]
    unfold Letters.K
    rcases le_or_gt 0 a with a0 | a0
    · have h1 := mul_lt_mul_of_pos_left am k0
      have h2 := mul_nonneg a0 (sub_nonneg.2 tau1.le)
      linarith
    · have h1 := mul_pos k0 m0
      have h2 := mul_neg_of_neg_of_pos a0 (show 0 < L.k - L.t + L.tau by linarith [T'.tk])
      linarith
  · rcases le_or_gt a 0 with a0 | a0
    · right
      refine div_neg_of_neg_of_pos ?_ P.mu
      have := mul_pos T'.s0 m0
      linarith
    · left
      rw [div_lt_iff₀ P.mu]
      have r0 : 0 < L.r := T'.h0.trans T'.hr
      have g0 : 0 ≤ L.gee := (div_pos T'.s0 P.d2).le
      have h1 := mul_lt_mul_of_pos_left am T'.s0
      have h2 := mul_nonneg (mul_nonneg T'.s0.le r0.le) a0.le
      have h3 := mul_nonneg g0 a0.le
      have e : a * L.mu = a - L.s * a + L.s * L.r * a + L.gee * a := by rw [mu_gee S0]; unfold Letters.c; ring
      linarith

/-- The view with `2` at the level of the hub and `3` in front. -/
theorem tieM (S0 : Shape L) {a w : ℝ} (w0 : 0 < w) (aw : a < w) :
    a < (a - L.s * 0 + L.s * L.r * w) / L.mu ∨ (a < 0 ∧ a < (a + L.k * 0 - L.t * w) / L.om) := by
  have P := S0.pos
  have T' := S0.ratios
  have r0 : 0 < L.r := T'.h0.trans T'.hr
  have s0 := T'.s0
  obtain ⟨e, he⟩ : ∃ e, e = 1 - 1 / L.d2 := ⟨_, rfl⟩
  have d2 : 0 < 1 / L.d2 := one_div_pos.2 P.d2
  have e1 : e < 1 := by rw [he]; linarith
  have emu : L.mu = 1 - L.s * (e - L.r) := by
    rw [mu_gee S0, he]; unfold Letters.c Letters.gee; ring
  rcases lt_or_ge a ((a - L.s * 0 + L.s * L.r * w) / L.mu) with h | h
  · exact Or.inl h
  right
  have h1 : L.r * w ≤ (e - L.r) * -a := by
    rw [div_le_iff₀ P.mu, emu] at h
    refine le_of_mul_le_mul_left ?_ s0
    linear_combination h
  have rw0 : 0 < L.r * w := mul_pos r0 w0
  have a0 : a < 0 := by
    by_contra c
    have c' : 0 ≤ a := not_lt.1 c
    have h3 : (L.r - e) * a ≤ L.r * a := mul_le_mul_of_nonneg_right (by rw [he]; linarith [(div_le_one P.d2).2 S0.d2]) c'
    have h4 := mul_lt_mul_of_pos_left aw r0
    linarith
  have er : 0 < e - L.r := by
    by_contra c
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) (neg_nonneg.2 a0.le)
    linarith
  refine ⟨a0, ?_⟩
  rw [lt_div_iff₀ P.om, om_tau S0]
  unfold Letters.K
  have tau : 0 < L.tau := div_pos T'.t0 P.d3
  have k0 : 0 < L.k := T'.t0.trans T'.tk
  have key : 0 < L.r * (L.k - L.t + L.tau) - L.t * (e - L.r) := by
    have h2 : L.k * L.η = L.t := T'.hk
    have h3 := mul_lt_mul_of_pos_left T'.hr k0
    have h4 := mul_lt_mul_of_pos_left e1 T'.t0
    have h5 := mul_pos r0 tau
    linarith
  have om0 : 0 < L.k - L.t + L.tau := by linarith [T'.tk]
  have h6 : L.t * w < (L.k - L.t + L.tau) * -a := by
    refine lt_of_mul_lt_mul_left ?_ er.le
    have h7 := mul_le_mul_of_nonneg_left h1 om0.le
    have h8 := mul_pos key w0
    linarith
  linarith

/-- A tie that is broken along a small perturbation. -/
theorem tie_sign {a c : ℝ} (h : a = 0 → c ≠ 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a + c * ε < 0 ∨ 0 < a + c * ε := by
  rcases lt_trichotomy a 0 with a0 | a0 | a0
  · have E : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(a + c * ε) :=
      eventually_right (g := fun ε => -(a + c * ε)) (by fun_prop) (by simpa using a0)
    exact E.mono fun ε k => Or.inl (neg_pos.1 k)
  · refine eventually_mem_nhdsWithin.mono fun ε e0 => ?_
    have e : 0 < ε := e0
    rcases lt_or_gt_of_ne (h a0) with c0 | c0
    · left; rw [a0, zero_add]; exact mul_neg_of_neg_of_pos c0 e
    · right; rw [a0, zero_add]; exact mul_pos c0 e
  · have E : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + c * ε := eventually_right (g := fun ε => a + c * ε) (by fun_prop) (by simpa using a0)
    exact E.mono fun ε k => Or.inr k

example : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) + 1 * ε < 0 ∨ 0 < 0 + 1 * ε := tie_sign fun _ => one_ne_zero

theorem cont_dot (f : ℝ × ℝ × ℝ) {j k : ℝ → ℝ} (hj : Continuous j) (hk : Continuous k) : Continuous fun ε => L.dot f (-1, j ε, k ε) := by
  unfold Letters.dot; fun_prop

theorem ev_lt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < g ε :=
  (eventually_right (g := fun ε => g ε - f ε) (hg.sub hf) (sub_pos.2 h)).mono fun _ => sub_pos.1

/-- No view inside the rectangle has `2` at the level of the hub and `3` in front. -/
theorem noTieM (M : Model x L) (S0 : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) {j k : ℝ} (sj : L.s < j) (jp : j < L.p) (tk : L.t < k)
    (kq : k < L.q) (m0 : L.dot (0, 1, 0) (-1, j, k) = 0) (w0 : 0 < L.dot vw (-1, j, k)) : False := by
  have P := S0.pos
  have T' := S0.ratios
  have g22 : 0 < L.g22 := by
    have := M.gram 0 1 0 (fun h => by norm_num at h)
    linarith
  have cj : Continuous fun ε : ℝ => j - ε := by fun_prop
  have ck : Continuous fun _ : ℝ => k := continuous_const
  have c := fun f => cont_dot (L := L) f cj ck
  have em : ∀ ε, L.dot (0, 1, 0) (-1, j - ε, k) = -(ε * L.g22) := fun ε => by
    have e : L.dot (0, 1, 0) (-1, j - ε, k) = L.dot (0, 1, 0) (-1, j, k) - ε * L.g22 := by simp only [Letters.dot]; ring
    rw [e, m0, zero_sub]
  have al : L.dot (1, 0, 0) (-1, j, k) < L.dot vw (-1, j, k) := by
    have h := norm_view M.gram j k
    rw [m0, mul_zero, add_zero] at h
    have := mul_le_of_le_one_left w0.le (kq.trans T'.q1).le
    linarith
  have tie := tieM S0 w0 al
  have eM : (L.dot (1, 0, 0) (-1, j, k) - L.s * 0 + L.s * L.r * L.dot vw (-1, j, k)) / L.mu = L.dot L.uM (-1, j, k) / L.mu := by
    rw [heights_M, m0]
  have eW : (L.dot (1, 0, 0) (-1, j, k) + L.k * 0 - L.t * L.dot vw (-1, j, k)) / L.om = L.dot L.uW (-1, j, k) / L.om := by
    rw [heights_W, m0]
  rw [eM, eW] at tie
  have E0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.dot (1, 0, 0) (-1, j - ε, k) < L.dot L.uM (-1, j - ε, k) / L.mu ∨
      (L.dot (1, 0, 0) (-1, j - ε, k) < L.dot (0, 1, 0) (-1, j - ε, k) ∧
        L.dot (1, 0, 0) (-1, j - ε, k) < L.dot L.uW (-1, j - ε, k) / L.om) := by
    rcases tie with h | ⟨h, h'⟩
    · have E := ev_lt (c (1, 0, 0)) ((c L.uM).div_const L.mu) (by simpa using h)
      exact E.mono fun ε k => Or.inl k
    · have E1 := ev_lt (c (1, 0, 0)) (c (0, 1, 0)) (by simpa [m0] using h)
      have E2 := ev_lt (c (1, 0, 0)) ((c L.uW).div_const L.om) (by simpa using h')
      exact (E1.and E2).mono fun ε k => Or.inr k
  have E1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.s < j - ε := ev_lt continuous_const cj (by simpa using sj)
  have E2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L.dot vw (-1, j - ε, k) := ev_lt continuous_const (c vw) (by simpa using w0)
  have E3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.d2 * (j + k - 1) - j + -(L.d2 - 1) * ε < 0 ∨ 0 < L.d2 * (j + k - 1) - j + -(L.d2 - 1) * ε := by
    refine tie_sign fun h c0 => ?_
    have e : L.d2 = 1 := by linarith
    rw [e] at h
    linarith [T'.q1]
  have E4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.d3 * (j + k - 1) - k + -L.d3 * ε < 0 ∨ 0 < L.d3 * (j + k - 1) - k + -L.d3 * ε :=
    tie_sign fun _ => neg_ne_zero.2 P.d3.ne'
  obtain ⟨ε, ⟨k0, k1, k2, k3, k4⟩, ε0⟩ := ((E0.and (E1.and (E2.and (E3.and E4)))).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have jp' : j - ε < L.p := by linarith
  have mn : L.dot (0, 1, 0) (-1, j - ε, k) < 0 := by rw [em]; exact neg_neg_of_pos (mul_pos ε0 g22)
  have t3 : L.d3 * (j - ε + k - 1) < k ∨ k < L.d3 * (j - ε + k - 1) :=
    k4.imp (fun h => by linarith) fun h => by linarith
  rcases k3 with k3 | k3
  · have t2 : L.d2 * (j - ε + k - 1) < j - ε := by linarith
    refine hN (pastOutline M S0 (j := j - ε) (k := k) (by linarith [T'.s0]) jp' tk kq (by linarith [T'.st]) mn
      (Or.inr ⟨k1, t2, k2⟩) (t3.imp_right fun h => ⟨h, ?_⟩))
    rw [heights_W]
    rcases lt_or_ge (L.dot (1, 0, 0) (-1, j - ε, k)) 0 with a | a
    · exact insertedBelow S0 a mn k2.le
    · refine lt_of_lt_of_le ?_ (le_max_left _ _)
      rw [div_lt_iff₀ P.om, om_tau S0]
      have tau : 0 < L.tau := div_pos T'.t0 P.d3
      have om : 1 ≤ L.K + L.tau := by unfold Letters.K; linarith [T'.tk]
      have h1 := le_mul_of_one_le_right a om
      have h2 := mul_neg_of_pos_of_neg (T'.t0.trans T'.tk) mn
      have h3 := mul_pos T'.t0 k2
      linarith
  · exact hN (rectB M S0 k1 jp' tk kq (by linarith) t3 mn k2 k0)

/-- No view inside the rectangle has `3` at the level of the hub and `2` in front. -/
theorem noTieW (M : Model x L) (S0 : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) {j k : ℝ} (sj : L.s < j) (jp : j < L.p) (tk : L.t < k)
    (kq : k < L.q) (m0 : 0 < L.dot (0, 1, 0) (-1, j, k)) (w0 : L.dot vw (-1, j, k) = 0) : False := by
  have P := S0.pos
  have T' := S0.ratios
  have g33 : 0 < L.g33 := by
    have := M.gram 0 0 1 (fun h => by norm_num at h)
    linarith
  have cj : Continuous fun _ : ℝ => j := continuous_const
  have ck : Continuous fun ε : ℝ => k - ε := by fun_prop
  have c := fun f => cont_dot (L := L) f cj ck
  have ew : ∀ ε, L.dot vw (-1, j, k - ε) = -(ε * L.g33) := fun ε => by
    have e : L.dot vw (-1, j, k - ε) = L.dot vw (-1, j, k) - ε * L.g33 := by simp only [Letters.dot, vw]; ring
    rw [e, w0, zero_sub]
  have am : L.dot (1, 0, 0) (-1, j, k) < L.dot (0, 1, 0) (-1, j, k) := by
    have h := norm_view M.gram j k
    rw [w0, mul_zero, add_zero] at h
    have := mul_le_of_le_one_left m0.le (jp.trans T'.p1).le
    linarith
  obtain ⟨tW, tM⟩ := tieW S0 m0 am
  have eM : (L.dot (1, 0, 0) (-1, j, k) - L.s * L.dot (0, 1, 0) (-1, j, k) + L.s * L.r * 0) / L.mu = L.dot L.uM (-1, j, k) / L.mu := by
    rw [heights_M, w0]
  have eW : (L.dot (1, 0, 0) (-1, j, k) + L.k * L.dot (0, 1, 0) (-1, j, k) - L.t * 0) / L.om = L.dot L.uW (-1, j, k) / L.om := by
    rw [heights_W, w0]
  rw [eW] at tW
  rw [eM] at tM
  have E0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.dot L.uM (-1, j, k - ε) / L.mu < L.dot (1, 0, 0) (-1, j, k - ε) ∨
      L.dot L.uM (-1, j, k - ε) / L.mu < L.dot vw (-1, j, k - ε) := by
    rcases tM with h | h
    · have E := ev_lt ((c L.uM).div_const L.mu) (c (1, 0, 0)) (by simpa using h)
      exact E.mono fun ε k => Or.inl k
    · have E := ev_lt ((c L.uM).div_const L.mu) (c vw) (by simpa [w0] using h)
      exact E.mono fun ε k => Or.inr k
  have E1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.t < k - ε := ev_lt continuous_const ck (by simpa using tk)
  have E2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L.dot (0, 1, 0) (-1, j, k - ε) := ev_lt continuous_const (c (0, 1, 0)) (by simpa using m0)
  have E3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.d2 * (j + k - 1) - j + -L.d2 * ε < 0 ∨ 0 < L.d2 * (j + k - 1) - j + -L.d2 * ε :=
    tie_sign fun _ => neg_ne_zero.2 P.d2.ne'
  have E4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.d3 * (j + k - 1) - k + -(L.d3 - 1) * ε < 0 ∨ 0 < L.d3 * (j + k - 1) - k + -(L.d3 - 1) * ε :=
    tie_sign fun _ => neg_ne_zero.2 (sub_pos.2 S0.d3).ne'
  have E6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.dot (1, 0, 0) (-1, j, k - ε) < L.dot L.uW (-1, j, k - ε) / L.om :=
    ev_lt (c (1, 0, 0)) ((c L.uW).div_const L.om) (by simpa using tW)
  obtain ⟨ε, ⟨k0, k1, k2, k3, k4, k6⟩, ε0⟩ := ((E0.and (E1.and (E2.and (E3.and (E4.and E6))))).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have wn : L.dot vw (-1, j, k - ε) < 0 := by rw [ew]; exact neg_neg_of_pos (mul_pos ε0 g33)
  exact hN (rectC M S0 sj jp k1 (by linarith) (k3.imp (fun h => by linarith) fun h => by linarith)
    (k4.imp (fun h => by linarith) fun h => by linarith) k2 wn k6 k0)

/-! ### The rectangle -/

/-- Two affine functions that start positive, with one of them negative at the end, pass a point where one vanishes and the other is positive. -/
theorem firstZero {a1 a2 b1 b2 : ℝ} (p1 : 0 < a1) (p2 : 0 < a2) (cr : a1 * b2 ≠ a2 * b1) (neg : b1 < 0 ∨ b2 < 0) :
    ∃ τ, 0 < τ ∧ τ < 1 ∧ ((a1 + τ * (b1 - a1) = 0 ∧ 0 < a2 + τ * (b2 - a2)) ∨ (a2 + τ * (b2 - a2) = 0 ∧ 0 < a1 + τ * (b1 - a1))) := by
  have one : ∀ a a' c c' : ℝ, 0 < a → c < 0 → a * c' - a' * c > 0 →
      ∃ τ, 0 < τ ∧ τ < 1 ∧ a + τ * (c - a) = 0 ∧ 0 < a' + τ * (c' - a') := by
    intro a a' c c' a0 c0 k
    have D : 0 < a - c := by linarith
    refine ⟨a / (a - c), div_pos a0 D, (div_lt_one D).2 (by linarith), ?_, ?_⟩
    · have := D.ne'
      field_simp
      ring
    · have e : a' + a / (a - c) * (c' - a') = (a * c' - a' * c) / (a - c) := by
        have := D.ne'
        field_simp
        ring
      rw [e]; exact div_pos k D
  rcases lt_or_gt_of_ne cr with h | h
  · have c2 : b2 < 0 := by
      by_contra c
      have h1 := mul_nonneg p1.le (not_lt.1 c)
      have b10 : b1 < 0 := neg.resolve_right c
      have h2 := mul_neg_of_pos_of_neg p2 b10
      linarith
    obtain ⟨τ, t0, t1, z, q⟩ := one a2 a1 b2 b1 p2 c2 (by linarith)
    exact ⟨τ, t0, t1, Or.inr ⟨z, q⟩⟩
  · have c1 : b1 < 0 := by
      by_contra c
      have h1 := mul_nonneg p2.le (not_lt.1 c)
      have b20 : b2 < 0 := neg.resolve_left c
      have h2 := mul_neg_of_pos_of_neg p1 b20
      linarith
    obtain ⟨τ, t0, t1, z, q⟩ := one a1 a2 b1 b2 p1 c1 (by linarith)
    exact ⟨τ, t0, t1, Or.inl ⟨z, q⟩⟩

example : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ((1 + τ * (-1 - 1) = 0 ∧ 0 < 1 + τ * (1 - 1)) ∨ (1 + τ * (1 - 1) = 0 ∧ 0 < 1 + τ * (-1 - 1))) :=
  firstZero one_pos one_pos (by norm_num) (Or.inl (by norm_num))

/-- At the cap `5` the corners `2` and `3` are strictly in front of the hub. -/
theorem cornerPos (M : Model x L) (S0 : Shape L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β) (H : MasterRows L A B S β T) :
    0 < L.dot (0, 1, 0) (-1, L.p, L.q) ∧ 0 < L.dot vw (-1, L.p, L.q) := by
  have T' := S0.ratios
  have δ0 := dlt_pos S0
  have s0 := T'.s0
  have r1 : 0 < 1 - L.r := sub_pos.2 T'.r1
  have R0 : 0 < L.wallR := by
    have r0 : 0 < L.r := T'.h0.trans T'.hr
    have s1 : L.s < 1 := T'.sp.trans T'.p1
    have h1 : 1 ≤ 1 / (1 - L.r) := (le_div_iff₀ r1).2 (by linarith)
    unfold Letters.wallR; linarith
  have X0 := (boundX S0 H).1
  have j0 := H.j0
  have em : L.dot (0, 1, 0) (-1, L.p, L.q) = Q * ((L.E * T - B - L.gap * β) - (L.E * β - S - L.gap)) := by
    have e : ((-1 : ℝ), L.p, L.q) = L.uL := rfl
    rw [e, mv_uL, mv_m, dot_mv F]
    have eE : L.E = L.gap + L.s + L.q - 1 := by unfold Letters.E Letters.gap; ring
    ring
  have ew : L.dot vw (-1, L.p, L.q) = Q * (L.E * T - B - L.gap * β) := by
    have e : ((-1 : ℝ), L.p, L.q) = L.uL := rfl
    rw [e, mv_uL, mv_w, dot_mv F]; ring
  have d2 : L.dlt ≤ L.d2 * L.dlt := le_mul_of_one_le_left δ0.le S0.d2
  have Zj : 0 < (L.E * T - B - L.gap * β) - (L.E * β - S - L.gap) := by
    have low : (A + L.gap * S - L.E * B) + L.s * (L.E * β - S - L.gap) ≤
        L.dlt * ((L.E * T - B - L.gap * β) - (L.E * β - S - L.gap)) := by
      have h1 := mul_le_mul_of_nonneg_right d2 j0
      linarith [H.L0]
    have sj := mul_nonneg s0.le j0
    have nn : 0 ≤ (L.E * T - B - L.gap * β) - (L.E * β - S - L.gap) :=
      nonneg_of_mul_nonneg_right (by linarith : (0 : ℝ) ≤ L.dlt * _) δ0
    refine nn.lt_of_ne fun e => ?_
    rw [← e, mul_zero] at low
    have X00 : A + L.gap * S - L.E * B = 0 := by linarith
    have j00 : L.E * β - S - L.gap = 0 := by
      have h : L.s * (L.E * β - S - L.gap) ≤ L.s * 0 := by linarith
      exact le_antisymm (le_of_mul_le_mul_left h s0) j0
    have Z00 : L.E * T - B - L.gap * β = 0 := by linarith
    have zero : L.dot L.uL L.uL = 0 := by
      have e : L.dot L.uL L.uL = Q * ((A + L.gap * S - L.E * B) - L.gap * (L.E * β - S - L.gap) + L.E * (L.E * T - B - L.gap * β)) := by
        rw [mv_uL, dot_mv F]; ring
      rw [e, X00, j00, Z00]; ring
    have pos : 0 < L.dot L.uL L.uL := by
      have h := M.gram (-1) L.p L.q (fun h => by norm_num at h)
      refine h.trans_eq ?_
      simp only [Letters.dot, Letters.uL]; ring
    exact pos.ne' zero
  rw [em, ew]
  exact ⟨mul_pos F.Q0 Zj, mul_pos F.Q0 (by linarith)⟩

/-- **The rectangle**, inside: the corners `2` and `3` are not behind the hub. -/
theorem rectangleInside (M : Model x L) (S0 : Shape L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β)
    (H : MasterRows L A B S β T) (hN : ¬ IsLocallyRupert (univ.image x)) {j k : ℝ} (sj : L.s < j) (jp : j < L.p) (tk : L.t < k)
    (kq : k < L.q) : 0 ≤ L.dot (0, 1, 0) (-1, j, k) ∧ 0 ≤ L.dot vw (-1, j, k) := by
  have T' := S0.ratios
  by_contra hc
  obtain ⟨cm, cw⟩ := cornerPos M S0 F H
  -- a point inside with both positive
  have C0 : Continuous fun ε : ℝ => L.p - ε := by fun_prop
  have C1 : Continuous fun ε : ℝ => L.q - ε := by fun_prop
  obtain ⟨e, ⟨e1, e2, e3, e4⟩, ee⟩ := (((ev_lt (g := fun ε => L.p - ε) continuous_const C0 (show L.s < L.p - 0 by simpa using T'.sp)).and
    ((ev_lt (g := fun ε => L.q - ε) continuous_const C1 (show L.t < L.q - 0 by simpa using T'.tq)).and
    ((ev_lt continuous_const (cont_dot (L := L) (0, 1, 0) C0 C1) (by simpa using cm)).and
    (ev_lt continuous_const (cont_dot (L := L) vw C0 C1) (by simpa using cw))))).and self_mem_nhdsWithin).exists
  replace ee : 0 < e := ee
  obtain ⟨j0, hj0⟩ : ∃ a, a = L.p - e := ⟨_, rfl⟩
  obtain ⟨k0, hk0⟩ : ∃ a, a = L.q - e := ⟨_, rfl⟩
  rw [← hj0] at e1 e3 e4
  rw [← hk0] at e2 e3 e4
  have j0p : j0 < L.p := by linarith
  have k0q : k0 < L.q := by linarith
  obtain ⟨a1, ha1⟩ : ∃ a, a = L.dot (0, 1, 0) (-1, j0, k0) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, a = L.dot vw (-1, j0, k0) := ⟨_, rfl⟩
  rw [← ha1] at e3
  rw [← ha2] at e4
  -- a point inside with one negative, in general position
  have gen : ∃ j1 k1, L.s < j1 ∧ j1 < L.p ∧ L.t < k1 ∧ k1 < L.q ∧ (L.dot (0, 1, 0) (-1, j1, k1) < 0 ∨ L.dot vw (-1, j1, k1) < 0) ∧
      a1 * L.dot vw (-1, j1, k1) ≠ a2 * L.dot (0, 1, 0) (-1, j1, k1) := by
    have neg : L.dot (0, 1, 0) (-1, j, k) < 0 ∨ L.dot vw (-1, j, k) < 0 := by
      rcases lt_or_ge (L.dot (0, 1, 0) (-1, j, k)) 0 with h | h
      · exact Or.inl h
      · exact Or.inr (not_le.1 fun h' => hc ⟨h, h'⟩)
    by_cases cr : a1 * L.dot vw (-1, j, k) = a2 * L.dot (0, 1, 0) (-1, j, k)
    swap
    · exact ⟨j, k, sj, jp, tk, kq, neg, cr⟩
    have dir : ∃ dj dk : ℝ, a1 * (dj * L.g23 + dk * L.g33) - a2 * (dj * L.g22 + dk * L.g23) ≠ 0 := by
      by_contra h
      have h1 : a1 * L.g23 - a2 * L.g22 = 0 := by
        by_contra c; exact h ⟨1, 0, by simpa using c⟩
      have h2 : a1 * L.g33 - a2 * L.g23 = 0 := by
        by_contra c; exact h ⟨0, 1, by simpa using c⟩
      have g33 : 0 < L.g33 := by
        have := M.gram 0 0 1 (fun h => by norm_num at h)
        linarith
      have det : 0 < L.g22 * L.g33 - L.g23 ^ 2 := by
        have h3 := M.gram 0 L.g33 (-L.g23) (fun h => g33.ne' h.2.1)
        have h4 : 0 < L.g33 * (L.g22 * L.g33 - L.g23 ^ 2) := by
          refine h3.trans_eq ?_
          ring
        exact pos_of_mul_pos_right h4 g33.le
      have z : a2 * (L.g22 * L.g33 - L.g23 ^ 2) = 0 := by linear_combination L.g23 * h2 - L.g33 * h1
      exact (mul_pos e4 det).ne' z
    obtain ⟨dj, dk, d0⟩ := dir
    have Cj : Continuous fun ε : ℝ => j + ε * dj := by fun_prop
    have Ck : Continuous fun ε : ℝ => k + ε * dk := by fun_prop
    have E0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.dot (0, 1, 0) (-1, j + ε * dj, k + ε * dk) < 0 ∨
        L.dot vw (-1, j + ε * dj, k + ε * dk) < 0 := by
      rcases neg with h | h
      · exact (ev_lt (cont_dot (L := L) (0, 1, 0) Cj Ck) continuous_const (by simpa using h)).mono fun _ k => Or.inl k
      · exact (ev_lt (cont_dot (L := L) vw Cj Ck) continuous_const (by simpa using h)).mono fun _ k => Or.inr k
    obtain ⟨d, ⟨d1, d2, d3, d4, d5⟩, dd⟩ := (((ev_lt (g := fun ε => j + ε * dj) continuous_const Cj (by simpa using sj)).and
      ((ev_lt (f := fun ε => j + ε * dj) Cj continuous_const (show j + 0 * dj < L.p by simpa using jp)).and
      ((ev_lt (g := fun ε => k + ε * dk) continuous_const Ck (by simpa using tk)).and
      ((ev_lt (f := fun ε => k + ε * dk) Ck continuous_const (show k + 0 * dk < L.q by simpa using kq)).and E0)))).and
      self_mem_nhdsWithin).exists
    replace dd : 0 < d := dd
    refine ⟨j + d * dj, k + d * dk, d1, d2, d3, d4, d5, fun h => ?_⟩
    have em : L.dot (0, 1, 0) (-1, j + d * dj, k + d * dk) = L.dot (0, 1, 0) (-1, j, k) + d * (dj * L.g22 + dk * L.g23) := by
      simp only [Letters.dot]; ring
    have ew : L.dot vw (-1, j + d * dj, k + d * dk) = L.dot vw (-1, j, k) + d * (dj * L.g23 + dk * L.g33) := by
      simp only [Letters.dot, vw]; ring
    rw [em, ew] at h
    have z : d * (a1 * (dj * L.g23 + dk * L.g33) - a2 * (dj * L.g22 + dk * L.g23)) = 0 := by linear_combination h - cr
    exact mul_ne_zero dd.ne' d0 z
  obtain ⟨j1, k1, sj1, j1p, tk1, k1q, neg, cr⟩ := gen
  obtain ⟨τ, τ0, τ1, z⟩ := firstZero e3 e4 cr neg
  have between : ∀ a c lo up : ℝ, lo < a → a < up → lo < c → c < up → lo < a + τ * (c - a) ∧ a + τ * (c - a) < up := by
    intro a c lo up h1 h2 h3 h4
    have e : a + τ * (c - a) = (1 - τ) * a + τ * c := by ring
    have τ' : 0 < 1 - τ := sub_pos.2 τ1
    constructor
    · have k1 := mul_lt_mul_of_pos_left h1 τ'
      have k2 := mul_lt_mul_of_pos_left h3 τ0
      rw [e]; linarith
    · have k1 := mul_lt_mul_of_pos_left h2 τ'
      have k2 := mul_lt_mul_of_pos_left h4 τ0
      rw [e]; linarith
  obtain ⟨b1, b2⟩ := between j0 j1 L.s L.p e1 j0p sj1 j1p
  obtain ⟨b3, b4⟩ := between k0 k1 L.t L.q e2 k0q tk1 k1q
  have em : L.dot (0, 1, 0) (-1, j0 + τ * (j1 - j0), k0 + τ * (k1 - k0)) = a1 + τ * (L.dot (0, 1, 0) (-1, j1, k1) - a1) := by
    rw [ha1]; simp only [Letters.dot]; ring
  have ew : L.dot vw (-1, j0 + τ * (j1 - j0), k0 + τ * (k1 - k0)) = a2 + τ * (L.dot vw (-1, j1, k1) - a2) := by
    rw [ha2]; simp only [Letters.dot, vw]; ring
  rw [← em, ← ew] at z
  rcases z with ⟨z, q⟩ | ⟨z, q⟩
  · exact noTieM M S0 hN b1 b2 b3 b4 z q
  · exact noTieW M S0 hN b1 b2 b3 b4 q z

/-- **The rectangle lemma.** If the solid is not locally Rupert, the corners `2` and `3` are not behind the hub in any view of `[s, p] × [t, q]`. -/
theorem rectangle (M : Model x L) (S0 : Shape L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β)
    (H : MasterRows L A B S β T) (hN : ¬ IsLocallyRupert (univ.image x)) {j k : ℝ} (sj : L.s ≤ j) (jp : j ≤ L.p) (tk : L.t ≤ k)
    (kq : k ≤ L.q) : 0 ≤ L.dot (0, 1, 0) (-1, j, k) ∧ 0 ≤ L.dot vw (-1, j, k) := by
  have T' := S0.ratios
  have sp := T'.sp
  have tq := T'.tq
  have Cj : Continuous fun ε : ℝ => j + ε * ((L.s + L.p) / 2 - j) := by fun_prop
  have Ck : Continuous fun ε : ℝ => k + ε * ((L.t + L.q) / 2 - k) := by fun_prop
  have inside : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ L.dot (0, 1, 0) (-1, j + ε * ((L.s + L.p) / 2 - j), k + ε * ((L.t + L.q) / 2 - k)) ∧
      0 ≤ L.dot vw (-1, j + ε * ((L.s + L.p) / 2 - j), k + ε * ((L.t + L.q) / 2 - k)) := by
    have E1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - ε := eventually_right (g := fun ε => 1 - ε) (by fun_prop) (by norm_num)
    refine (E1.and self_mem_nhdsWithin).mono fun ε ⟨e1, e0⟩ => ?_
    have e : 0 < ε := e0
    have mid : ∀ a lo up : ℝ, lo ≤ a → a ≤ up → lo < up → lo < a + ε * ((lo + up) / 2 - a) ∧ a + ε * ((lo + up) / 2 - a) < up := by
      intro a lo up h1 h2 h3
      have h4 := mul_le_mul_of_nonneg_left h1 e1.le
      have h5 := mul_le_mul_of_nonneg_left h2 e1.le
      have h6 := mul_pos e (sub_pos.2 h3)
      constructor <;> linarith
    obtain ⟨b1, b2⟩ := mid j L.s L.p sj jp sp
    obtain ⟨b3, b4⟩ := mid k L.t L.q tk kq tq
    exact rectangleInside M S0 F H hN b1 b2 b3 b4
  have close : ∀ f : ℝ × ℝ × ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ L.dot f (-1, j + ε * ((L.s + L.p) / 2 - j), k + ε * ((L.t + L.q) / 2 - k))) →
      0 ≤ L.dot f (-1, j, k) := by
    intro f h
    by_contra c
    have E := ev_lt (cont_dot (L := L) f Cj Ck) continuous_const (show _ < (0 : ℝ) by simpa using not_le.1 c)
    obtain ⟨ε, k1, k2⟩ := (E.and h).exists
    exact absurd k1 (not_lt.2 k2)
  exact ⟨close _ (inside.mono fun _ h => h.1), close _ (inside.mono fun _ h => h.2)⟩

/-- **The rows of the rectangle**: its corners `(s, t)`, `(s, q)`, `(p, t)`. -/
theorem rectangleRows (M : Model x L) (S0 : Shape L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β)
    (H : MasterRows L A B S β T) (hN : ¬ IsLocallyRupert (univ.image x)) :
    B ≤ (L.s + L.t - 1) * T ∧ B + L.c * T - (S + L.c * β) ≤ (L.c + (L.s + L.t - 1)) * (T - β) ∧ β ≤ T ∧
      B - S + L.zet * (1 - β) ≤ L.zet * (1 - 2 * β + T) ∧ B + L.gap * β ≤ (L.p + L.t - 1) * T := by
  have T' := S0.ratios
  have sp := T'.sp.le
  have tq := T'.tq.le
  have Q0 := F.Q0
  have pos : ∀ {y z : ℝ}, 0 ≤ y → y = Q * z → 0 ≤ z := fun h e => nonneg_of_mul_nonneg_right (by rw [← e]; exact h) Q0
  have em : ∀ γ κ : ℝ, L.dot (0, 1, 0) (mv L (-1) γ κ) = Q * (-(B - S) + γ * (1 - β) + κ * (T - β)) := fun γ κ => by
    rw [mv_m, dot_mv F]; ring
  have ew : ∀ γ κ : ℝ, L.dot vw (mv L (-1) γ κ) = Q * (-B - γ * β + κ * T) := fun γ κ => by
    rw [mv_w, dot_mv F]; ring
  have view : ∀ j k : ℝ, ((-1 : ℝ), j, k) = mv L (-1) (j - L.s) (j + k - 1) := fun j k => by
    unfold mv; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have R := fun j k sj jp tk kq => rectangle M S0 F H hN (j := j) (k := k) sj jp tk kq
  have st := R L.s L.t le_rfl sp le_rfl tq
  have sq := R L.s L.q le_rfl sp tq le_rfl
  have pt := R L.p L.t sp le_rfl le_rfl tq
  have w1 := pos st.2 (by rw [view, ew])
  have m1 := pos st.1 (by rw [view, em])
  have m2 := pos sq.1 (by rw [view, em])
  have w3 := pos pt.2 (by rw [view, ew])
  have b1 : B ≤ (L.s + L.t - 1) * T := by linarith
  have J1 : B + L.c * T - (S + L.c * β) ≤ (L.c + (L.s + L.t - 1)) * (T - β) := by linarith
  have J0 := (boundJ S0 H).2
  have c0 : 0 < L.c := by
    have r0 : 0 < L.r := T'.h0.trans T'.hr
    have := mul_pos T'.s0 r0
    unfold Letters.c; linarith [T'.sp, T'.p1]
  have βT : β ≤ T := by
    have h : 0 ≤ (L.c + (L.s + L.t - 1)) * (T - β) := J0.trans J1
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h (by linarith [T'.st]))
  refine ⟨b1, J1, βT, ?_, ?_⟩
  · unfold Letters.zet; linarith
  · have e : L.p - L.s = L.gap := rfl
    rw [e] at w3
    linarith

/-! ### The second quadratic -/

/-- **The second quadratic row**: `F C₃ ≤ V₃ T` with `F = K T + B - P β`, `C₃ = B + d β`, `V₃ = Y - d U`, `P = s + k`, `d = p - s`. -/
theorem secondQuadratic (M : Model x L) (S0 : Shape L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β)
    (H : MasterRows L A B S β T) (hN : ¬ IsLocallyRupert (univ.image x)) :
    (L.K * T + B - L.sk * β) * (B + L.gap * β) ≤ (A - L.sk * S + L.K * B - L.gap * (L.sk - S - L.K * β)) * T := by
  have P := S0.pos
  have T' := S0.ratios
  have Q0 := F.Q0
  obtain ⟨-, -, βT, -, C3T⟩ := rectangleRows M S0 F H hN
  have T0 : 0 < T := (sq_nonneg β).trans_lt H.TG
  have d0 : 0 < L.gap := sub_pos.2 T'.sp
  have C30 : 0 < B + L.gap * β := add_pos_of_nonneg_of_pos H.B0 (mul_pos d0 H.β0)
  by_contra hc
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = (B + L.gap * β) / T := ⟨_, rfl⟩
  have ξ0 : 0 < ξ := hξ ▸ div_pos C30 T0
  have ξT : ξ * T = B + L.gap * β := by rw [hξ, div_mul_cancel₀ _ T0.ne']
  have ξ1 : ξ ≤ L.p + L.t - 1 := by rw [hξ, div_le_iff₀ T0]; exact C3T
  have W : 0 < ξ * (L.K * T + B - L.sk * β) - (A - L.sk * S + L.K * B - L.gap * (L.sk - S - L.K * β)) := by
    refine pos_of_mul_pos_right (a := T) ?_ T0.le
    have e : T * (ξ * (L.K * T + B - L.sk * β) - (A - L.sk * S + L.K * B - L.gap * (L.sk - S - L.K * β)))
        = (L.K * T + B - L.sk * β) * (B + L.gap * β) - (A - L.sk * S + L.K * B - L.gap * (L.sk - S - L.K * β)) * T := by
      rw [← ξT]; ring
    rw [e]; exact sub_pos.2 (not_le.1 hc)
  have view : ((-1 : ℝ), L.p, 1 - L.p + ξ) = mv L (-1) L.gap ξ := by
    unfold mv Letters.gap; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have w0 : L.dot vw (-1, L.p, 1 - L.p + ξ) = 0 := by
    have e : L.dot vw (mv L (-1) L.gap ξ) = Q * (ξ * T - (B + L.gap * β)) := by rw [mv_w, dot_mv F]; ring
    rw [view, e, ξT, sub_self, mul_zero]
  have W0 : 0 < L.dot L.uW (-1, L.p, 1 - L.p + ξ) := by
    have e : L.dot L.uW (mv L (-1) L.gap ξ)
        = Q * (ξ * (L.K * T + B - L.sk * β) - (A - L.sk * S + L.K * B - L.gap * (L.sk - S - L.K * β))) := by
      rw [mv_uW, dot_mv F]; ring
    rw [view, e]; exact mul_pos Q0 W
  have p1 : 0 < 1 - L.p := sub_pos.2 T'.p1
  have k0 : 0 < 1 - L.p + ξ := by linarith
  have m0 : 0 < L.dot (0, 1, 0) (-1, L.p, 1 - L.p + ξ) := by
    by_contra c
    have c' := not_lt.1 c
    have h := norm_view M.gram L.p (1 - L.p + ξ)
    rw [w0, mul_zero, add_zero] at h
    have h1 := mul_nonpos_of_nonneg_of_nonpos (T'.s0.trans T'.sp).le c'
    have h2 := mul_nonpos_of_nonneg_of_nonpos (T'.t0.trans T'.tk).le c'
    rw [heights_W, w0] at W0
    linarith
  have am : L.dot (1, 0, 0) (-1, L.p, 1 - L.p + ξ) < L.dot (0, 1, 0) (-1, L.p, 1 - L.p + ξ) := by
    have h := norm_view M.gram L.p (1 - L.p + ξ)
    rw [w0, mul_zero, add_zero] at h
    have := mul_le_of_le_one_left m0.le T'.p1.le
    linarith
  obtain ⟨tW, tM⟩ := tieW S0 m0 am
  have eM : (L.dot (1, 0, 0) (-1, L.p, 1 - L.p + ξ) - L.s * L.dot (0, 1, 0) (-1, L.p, 1 - L.p + ξ) + L.s * L.r * 0) / L.mu
      = L.dot L.uM (-1, L.p, 1 - L.p + ξ) / L.mu := by rw [heights_M, w0]
  have eW : (L.dot (1, 0, 0) (-1, L.p, 1 - L.p + ξ) + L.k * L.dot (0, 1, 0) (-1, L.p, 1 - L.p + ξ) - L.t * 0) / L.om
      = L.dot L.uW (-1, L.p, 1 - L.p + ξ) / L.om := by rw [heights_W, w0]
  rw [eW] at tW
  rw [eM] at tM
  have wm : 0 < L.g23 + L.g33 := by
    have e : L.g23 + L.g33 = Q * ((T - β) + T) := by rw [F.g23, F.g33]; ring
    rw [e]; exact mul_pos Q0 (by linarith)
  have cj : Continuous fun ε : ℝ => L.p - ε := by fun_prop
  have ck : Continuous fun ε : ℝ => 1 - L.p + ξ - ε := by fun_prop
  have c := fun f => cont_dot (L := L) f cj ck
  have ew : ∀ ε, L.dot vw (-1, L.p - ε, 1 - L.p + ξ - ε) = -(ε * (L.g23 + L.g33)) := fun ε => by
    have e : L.dot vw (-1, L.p - ε, 1 - L.p + ξ - ε) = L.dot vw (-1, L.p, 1 - L.p + ξ) - ε * (L.g23 + L.g33) := by
      simp only [Letters.dot, vw]; ring
    rw [e, w0, zero_sub]
  have E0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      L.dot L.uM (-1, L.p - ε, 1 - L.p + ξ - ε) / L.mu < L.dot (1, 0, 0) (-1, L.p - ε, 1 - L.p + ξ - ε) ∨
      L.dot L.uM (-1, L.p - ε, 1 - L.p + ξ - ε) / L.mu < L.dot vw (-1, L.p - ε, 1 - L.p + ξ - ε) := by
    rcases tM with h | h
    · have E := ev_lt ((c L.uM).div_const L.mu) (c (1, 0, 0)) (by simpa using h)
      exact E.mono fun ε k => Or.inl k
    · have E := ev_lt ((c L.uM).div_const L.mu) (c vw) (by simpa [w0] using h)
      exact E.mono fun ε k => Or.inr k
  have E1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.s < L.p - ε := ev_lt continuous_const cj (by simpa using T'.sp)
  have E3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.d2 * ξ - L.p + -(2 * L.d2 - 1) * ε < 0 ∨ 0 < L.d2 * ξ - L.p + -(2 * L.d2 - 1) * ε :=
    tie_sign fun _ => neg_ne_zero.2 (by linarith [S0.d2])
  have E4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.d3 * ξ - (1 - L.p + ξ) + -(2 * L.d3 - 1) * ε < 0 ∨
      0 < L.d3 * ξ - (1 - L.p + ξ) + -(2 * L.d3 - 1) * ε := tie_sign fun _ => neg_ne_zero.2 (by linarith [S0.d3])
  have E5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.dot (1, 0, 0) (-1, L.p - ε, 1 - L.p + ξ - ε) < L.dot (0, 1, 0) (-1, L.p - ε, 1 - L.p + ξ - ε) :=
    ev_lt (c (1, 0, 0)) (c (0, 1, 0)) (by simpa using am)
  have E6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      L.dot (1, 0, 0) (-1, L.p - ε, 1 - L.p + ξ - ε) < L.dot L.uW (-1, L.p - ε, 1 - L.p + ξ - ε) / L.om :=
    ev_lt (c (1, 0, 0)) ((c L.uW).div_const L.om) (by simpa using tW)
  have E7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L.dot L.uW (-1, L.p - ε, 1 - L.p + ξ - ε) / L.om :=
    ev_lt continuous_const ((c L.uW).div_const L.om) (by simpa using div_pos W0 P.om)
  have E8 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ξ - 2 * ε :=
    eventually_right (g := fun ε => ξ - 2 * ε) (by fun_prop) (by simpa using ξ0)
  have E9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - L.p - ε :=
    eventually_right (g := fun ε => 1 - L.p - ε) (by fun_prop) (by simpa using p1)
  obtain ⟨ε, ⟨k0', k1, k3, k4, k5, k6, k7, k8, k9⟩, ε0⟩ :=
    ((E0.and (E1.and (E3.and (E4.and (E5.and (E6.and (E7.and (E8.and E9)))))))).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have wn : L.dot vw (-1, L.p - ε, 1 - L.p + ξ - ε) < 0 := by rw [ew]; exact neg_neg_of_pos (mul_pos ε0 wm)
  exact hN (rectD M S0 k1 (by linarith) (by linarith) (by linarith) (by linarith) (k3.imp (fun h => by linarith) fun h => by linarith)
    (k4.imp (fun h => by linarith) fun h => by linarith) wn k7 k5 k6 k0')

end Minimality.TricappedRows
