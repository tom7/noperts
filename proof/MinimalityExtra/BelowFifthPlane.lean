module

public import MinimalityExtra.ClosedFitBelowRegion

/-!
# The Rupert solids of the region below a plane

Proof of `SolidsBelowAPlaneAreRupert`. Notation: `g` is the cosine of the angles at the apex. The four walls are `1/2 ≤ x - z`, `edg x z g ≤ 0`, the condition
`face` (for every `r`: if `0 < act x z g r` then `0 ≤ val x z g r`), and `-1/2 ≤ g ≤ 0`.

* The box and the triangles. `face` is used for `r = 17/25`, where `act` is positive for all solids, and for `r = 16/25`. For these `r` the
  expression `val` increases with `z`. The other conditions (the wall `half`, the plane, the wall `edge`) give upper bounds for `z`. Put them into `val`. The result
  is negative, except if `(x, g)` lies in one of two small triangles (`triangles`). In the first one `z` is below the plane, in the second one it is below another plane, just
  above the wall `edge`.
* The witness. By `isRupert_below_vertex_num` it is enough to have a closed fit for the larger `z₀` on that plane. The direction of the outer copy has two
  parameters `t`, `f`. All conditions with equality hold for the rational functions of `g` and `k` below. The number `k` is a linear function of `x` and `g`.
* The certificates. Three inequalities remain in each triangle. They are polynomials in the barycentric coordinates `a`, `b`, `c`, and all their coefficients are positive.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BelowFifthPlane

open ClosedFitBelow MinimalityExtra
open ThreefoldNear (Sym cap)

/-- The first expression of the wall `face`. -/
def act (x z g r : ℝ) : ℝ :=
  (2 * x ^ 2 - 2 * x + 1 + x * z - z + g * (4 * x ^ 2 + 2 * x * z - 5 * x - z + 1)) * r -
      ((1 + g) * (x * (1 - x)) + x * z - g * (1 - x - z ^ 2))

/-- The second expression of the wall `face`. -/
def val (x z g r : ℝ) : ℝ :=
  (g ^ 2 * (2 * x ^ 2 - 3 * x + z + 1) + g * (4 * x ^ 2 + 6 * x * z - 2 * x + z ^ 2 - 5 * z) +
        (2 * x ^ 2 + 2 * x * z - 3 * x + z ^ 2 + 1)) +
      (g ^ 2 * (14 * x ^ 2 + 12 * x * z - 13 * x + 2 * z ^ 2 - 7 * z + 2) + g * (4 * x ^ 2 + 4 * x * z - 6 * x + 2 * z ^ 2 + 4) +
        (-2 * x ^ 2 + 3 * x - z - 2)) * r +
      (g ^ 2 * (2 * x ^ 2 - 2 * x + 1) + g * (4 * x ^ 2 + 6 * x * z - 4 * x + z ^ 2 - 3 * z) +
        (2 * x ^ 2 + 2 * x * z - 2 * x + z ^ 2 - z + 1)) * r ^ 2

variable {x z g : ℝ}

theorem act_pos (h : 1 / 2 ≤ x - z) (hz : 0 ≤ z) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0) : 0 < act x z g (17 / 25) := by
  have h0 : 0 < act x z 0 (17 / 25) := by
    unfold act; nlinarith [sq_nonneg (x - 12 / 17), mul_nonneg hz (sub_nonneg.2 h), sq_nonneg (x - z - 1/2)]
  have h1 : 0 < act x z (-1 / 2) (17 / 25) := by
    unfold act; linarith only [h, sq_nonneg (x - z - 1 / 2)]
  have e : act x z g (17 / 25) = (1 + 2 * g) * act x z 0 (17 / 25) + (-2 * g) * act x z (-1 / 2) (17 / 25) := by unfold act; ring
  rw [e]
  rcases hg.eq_or_lt with rfl | hg
  · simpa using h0
  · have := mul_nonneg (show 0 ≤ 1 + 2 * g by linarith only [hg0]) h0.le
    have := mul_pos (show 0 < -2 * g by linarith only [hg]) h1
    linarith

/-- The second expression grows with `z`. -/
theorem val_mono {z' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z') (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0) :
    val x z g (17 / 25) ≤ val x z' g (17 / 25) := by
  have e : val x z' g (17 / 25) - val x z g (17 / 25) = (z' - z) * ((1828 / 625 * x - 714 / 625) + g * (7184 / 625 * x - 3992 / 625)
      + g ^ 2 * (204 / 25 * x - 94 / 25) + (z + z') * (914 / 625 + g * (1764 / 625) + g ^ 2 * (34 / 25))) := by unfold val; ring
  have h1 : 0 ≤ 914 / 625 + g * (1764 / 625) + g ^ 2 * (34 / 25) := by linarith only [hg0, sq_nonneg g]
  have h2 : 0 ≤ (1828 / 625 * x - 714 / 625) + g * (7184 / 625 * x - 3992 / 625) + g ^ 2 * (204 / 25 * x - 94 / 25) := by
    have a1 : 0 ≤ (1828 / 625 * (1 / 2) - 714 / 625) + g * (7184 / 625 * (1 / 2) - 3992 / 625) + g ^ 2 * (204 / 25 * (1 / 2) - 94 / 25) := by
      linarith only [hg, h1, sq_nonneg g]
    have a2 : 0 ≤ (1828 / 625 - 714 / 625) + g * (7184 / 625 - 3992 / 625) + g ^ 2 * (204 / 25 - 94 / 25) := by
      linarith only [hg0, sq_nonneg (g + 1 / 2)]
    linarith only [mul_nonneg (show 0 ≤ 2 * (1 - x) by linarith only [hx1]) a1, mul_nonneg (show 0 ≤ 2 * x - 1 by linarith only [hx]) a2]
  have := mul_nonneg (sub_nonneg.2 hzz) (add_nonneg h2 (mul_nonneg (show 0 ≤ z + z' by linarith only [hz, hzz]) h1))
  linarith only [e, this]

theorem val_half_neg (hx : 1 / 2 ≤ x) (hx1 : x ≤ 77 / 100) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0) : val x (x - 1 / 2) g (17 / 25) < 0 := by
  have e : val x (x - 1 / 2) g (17 / 25) = (744 / 125 * (x * (x - 1)) + 1299 / 1250) + g * (14304 / 625 * (x * (x - 1)) + 4137 / 625)
      + g ^ 2 * (13728 / 625 * (x * (x - 1)) + 6303 / 1250) := by unfold val; ring
  rw [e]
  have h1 : x * (x - 1) ≤ -1771 / 10000 := by nlinarith only [hx, hx1]
  have h2 : -1 / 4 ≤ x * (x - 1) := by linarith only [sq_nonneg (x - 1 / 2)]
  generalize x * (x - 1) = y at *
  nlinarith only [hg, h1, mul_nonneg (neg_nonneg.2 hg) (sub_nonneg.2 h2),
    mul_nonneg (neg_nonneg.2 hg) (show 0 ≤ g + 1 / 2 by linarith only [hg0])]

theorem val_plane_neg (hx : 77 / 100 ≤ x) (hx1 : x ≤ 79 / 100) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0) :
    val x ((21073 / 5000 - 3 * x - 8 * g) / 7) g (17 / 25) < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 79 / 100 - u := ⟨79 / 100 - x, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, g = -v := ⟨-g, by ring⟩
  have hu : 0 ≤ u := by linarith only [hx1]
  have hv : 0 ≤ v := by linarith only [hg]
  have hu1 : u ≤ 1 / 50 := by linarith only [hx]
  have hv1 : v ≤ 1 / 2 := by linarith only [hg0]
  unfold val
  nlinarith only [hx, hx1, hg, mul_nonneg hu hv, mul_nonneg hu (sub_nonneg.2 hu1), mul_nonneg hv (sub_nonneg.2 hv1),
    mul_nonneg (mul_nonneg hv hv) (sub_nonneg.2 hv1)]

/-- The expression of the wall `edge`. -/
def edg (x z g : ℝ) : ℝ := (1 - g) * (x ^ 2 + 2 * x * z - x - z) + g * (2 * x + z - 1) ^ 2

theorem edg_mono {z' : ℝ} (hzz : z ≤ z') (hz : 0 ≤ z) (hz' : z' ≤ x - 1 / 2) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0) : edg x z g ≤ edg x z' g := by
  have e : edg x z' g - edg x z g = (z' - z) * ((1 - g) * (2 * x - 1) + g * (2 * (2 * x - 1) + (z + z'))) := by unfold edg; ring
  have h1 : 0 ≤ (1 - g) * (2 * x - 1) + g * (2 * (2 * x - 1) + (z + z')) := by
    linarith only [mul_nonneg (neg_nonneg.2 hg) (show 0 ≤ (2 * x - 1) - (z + z') by linarith only [hzz, hz']),
      mul_nonneg (show 0 ≤ 1 + 2 * g by linarith only [hg0]) (show 0 ≤ 2 * x - 1 by linarith only [hzz, hz, hz'])]
  linarith only [e, mul_nonneg (sub_nonneg.2 hzz) h1]

theorem edg_line_pos (hx : 81 / 100 ≤ x) (hx1 : x ≤ 1) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0)
    (h : 1307 / 1000 * (1 - x) - (27 / 20 + 27 / 10 * (x - 81 / 100)) * g ≤ x - 1 / 2) :
    0 ≤ edg x (1307 / 1000 * (1 - x) - (27 / 20 + 27 / 10 * (x - 81 / 100)) * g) g := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 81 / 100 + u := ⟨x - 81 / 100, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, g = -v := ⟨-g, by ring⟩
  have hu : 0 ≤ u := by linarith only [hx]
  have hv : 0 ≤ v := by linarith only [hg]
  have hu1 : 0 ≤ 19 / 100 - u := by linarith only [hx1]
  have k : 0 ≤ 617 / 10000 + 2307 / 1000 * u - v * (27 / 20 + 27 / 10 * u) := by linarith only [h]
  unfold edg
  nlinarith [mul_nonneg hu hv, mul_nonneg hu hu1, mul_nonneg hv k, mul_nonneg (mul_nonneg hv hv) k, mul_nonneg (mul_nonneg hu hv) k,
    mul_nonneg (mul_nonneg hu hv) hu1,
    mul_nonneg (mul_nonneg hu hv) hu, mul_nonneg (mul_nonneg hu (mul_nonneg hv hv)) k, mul_nonneg hv hv]

/-- The wall `edge` gives an upper bound for `z`. -/
theorem edge_upper (h : 1 / 2 ≤ x - z) (hx : 81 / 100 ≤ x) (hx1 : x ≤ 1) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0)
    (he : edg x z g ≤ 0) : z ≤ 1307 / 1000 * (1 - x) - (27 / 20 + 27 / 10 * (x - 81 / 100)) * g := by
  by_contra! hc
  have h1 := edg_line_pos hx hx1 hg0 hg (by linarith)
  have h0 : 0 ≤ 1307 / 1000 * (1 - x) - (27 / 20 + 27 / 10 * (x - 81 / 100)) * g := by
    have := mul_nonneg (show 0 ≤ 27 / 20 + 27 / 10 * (x - 81 / 100) by linarith only [hx]) (neg_nonneg.2 hg)
    linarith only [hx1, this]
  -- strictly increasing in `z`
  have h2 := edg_mono (x := x) (g := g) hc.le h0 (by linarith only [h]) hg0 hg
  have e : edg x z g = 0 := le_antisymm he (h1.trans h2)
  have e' := le_antisymm (h2.trans he) h1
  unfold edg at e e'
  generalize 1307 / 1000 * (1 - x) - (27 / 20 + 27 / 10 * (x - 81 / 100)) * g = y at *
  have : (z - y) * ((1 - g) * (2 * x - 1) + g * (2 * (2 * x - 1) + (y + z))) = 0 := by linear_combination e - e'
  rcases mul_eq_zero.1 this with h3 | h3
  · linarith only [hc, h3]
  · nlinarith only [h, hx, hg0, hg, hc, h0, h3]

theorem val_edge_neg (hx : 81 / 100 ≤ x) (hx1 : x ≤ 1) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0) :
    val x (1307 / 1000 * (1 - x) - (27 / 20 + 27 / 10 * (x - 81 / 100)) * g) g (17 / 25) < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 81 / 100 + u := ⟨x - 81 / 100, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, g = -v := ⟨-g, by ring⟩
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith only [hg]
  have hu1 : u ≤ 19 / 100 := by linarith only [hx1]
  have hv1 : v ≤ 1 / 2 := by linarith only [hg0]
  unfold val
  nlinarith only [hx, hg0, hg, mul_nonneg hu (sub_nonneg.2 hu1), mul_nonneg hv (sub_nonneg.2 hv1),
    mul_nonneg (mul_nonneg hu (mul_nonneg hv hv)) (sub_nonneg.2 hv1)]

/-- **The box.** -/
theorem box (h : 1 / 2 ≤ x - z) (hz : 0 ≤ z) (hx1 : x ≤ 1) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0)
    (he : edg x z g ≤ 0) (hf : ∀ r : ℝ, 0 < act x z g r → 0 ≤ val x z g r)
    (hc : 3 * x + 7 * z + 8 * g < 21073 / 5000) : 79 / 100 < x ∧ x < 81 / 100 := by
  have h0 := hf _ (act_pos h hz hg0 hg)
  have hx : 1 / 2 ≤ x := by linarith only [h, hz]
  constructor
  · by_contra! h1
    rcases le_total x (77 / 100) with h2 | h2
    · linarith only [h0, val_half_neg hx h2 hg0 hg, val_mono (x := x) (g := g) hz (show z ≤ x - 1 / 2 by linarith only [h]) hx hx1 hg0 hg]
    · linarith only [h0, val_plane_neg h2 h1 hg0 hg,
        val_mono (x := x) (g := g) hz (show z ≤ (21073 / 5000 - 3 * x - 8 * g) / 7 by linarith only [hc]) hx hx1 hg0 hg]
  · by_contra! h1
    linarith only [h0, val_edge_neg h1 hx1 hg0 hg, val_mono (x := x) (g := g) hz (edge_upper h h1 hx1 hg0 hg he) hx hx1 hg0 hg]

/-! ## The two triangles -/

theorem g_lower (hz : 0 ≤ z) (hx : 79 / 100 ≤ x) (hx1 : x ≤ 81 / 100) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0)
    (h0 : 0 ≤ val x z g (17 / 25)) (hc : 3 * x + 7 * z + 8 * g < 21073 / 5000) : 79 / 100 - x ≤ g := by
  by_contra! h1
  have h2 := val_mono (x := x) (g := g) hz (show z ≤ (21073 / 5000 - 3 * x - 8 * g) / 7 by linarith only [hc]) (by linarith only [hx])
    (by linarith only [hx1]) hg0 hg
  refine absurd (h0.trans h2) (not_le.2 ?_)
  obtain ⟨u, rfl⟩ : ∃ u, x = 79 / 100 + u := ⟨x - 79 / 100, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, g = -u - v := ⟨-u - g, by ring⟩
  have hu : 0 ≤ u := by linarith only [hx]
  have hv : 0 ≤ v := by linarith only [h1]
  have hu1 : u ≤ 1 / 50 := by linarith only [hx1]
  have hv1 : v ≤ 1 / 2 := by linarith only [hx, hg0]
  unfold val
  nlinarith [mul_nonneg hu hv, sq_nonneg (u - 1 / 350), mul_nonneg hu (sub_nonneg.2 hu1), mul_nonneg hv (sub_nonneg.2 hv1),
    mul_nonneg (mul_nonneg hu hv) (sub_nonneg.2 hv1),
    mul_nonneg (mul_nonneg hu hv) (sub_nonneg.2 hu1), mul_nonneg (mul_nonneg hv hv) (sub_nonneg.2 hv1),
    mul_nonneg (mul_nonneg hv (mul_nonneg hv hv)) (sub_nonneg.2 hv1),
    mul_nonneg (mul_nonneg hu (mul_nonneg hv hv)) (sub_nonneg.2 hv1), mul_nonneg (mul_nonneg hv hv) hu, mul_nonneg (mul_nonneg hu hu) hu,
    mul_nonneg (mul_nonneg hu hu) (sub_nonneg.2 hu1)]

theorem z_lower (hz : 0 ≤ z) (hx : 79 / 100 ≤ x) (hx1 : x ≤ 81 / 100) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0)
    (h0 : 0 ≤ val x z g (17 / 25)) : 6 / 25 < z := by
  by_contra! h1
  have h2 := val_mono (x := x) (g := g) hz h1 (by linarith only [hx]) (by linarith only [hx1]) hg0 hg
  refine absurd (h0.trans h2) (not_le.2 ?_)
  unfold val
  nlinarith only [hx, hx1, mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx1), mul_nonneg (neg_nonneg.2 hg) (sub_nonneg.2 hx),
    mul_nonneg (neg_nonneg.2 hg) (show 0 ≤ g + 1 / 2 by linarith only [hg0])]

theorem act_pos' (hz : 6 / 25 ≤ z) (hx : 79 / 100 ≤ x) (hx1 : x ≤ 81 / 100) (hg0 : 79 / 100 - x ≤ g) (hg : g ≤ 0)
    (hc : 3 * x + 7 * z + 8 * g < 21073 / 5000) : 0 < act x z g (16 / 25) := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 79 / 100 + u := ⟨x - 79 / 100, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, g = -v := ⟨-g, by ring⟩
  obtain ⟨w, rfl⟩ : ∃ w, z = (21073 / 5000 - 3 * (79 / 100 + u) + 8 * v) / 7 - w := ⟨(21073 / 5000 - 3 * (79 / 100 + u) + 8 * v) / 7 - z, by ring⟩
  have hu : 0 ≤ u := by linarith only [hx]
  have hv : 0 ≤ v := by linarith only [hg]
  have hw : 0 ≤ w := by linarith only [hc]
  have hu1 : 0 ≤ 1 / 50 - u := by linarith only [hx1]
  have hv1 : 0 ≤ u - v := by linarith only [hg0]
  have hw1 : 0 ≤ 1 / 20 - w := by linarith only [hx1, hg0, hz]
  unfold act
  nlinarith only [hx, hx1, hg, hg0, hc, hu1, mul_nonneg hu hv, mul_nonneg hu hw, mul_nonneg hw hv, mul_nonneg hv hv1, mul_nonneg hu hv1,
    mul_nonneg (mul_nonneg hv hw) hw1]

theorem val_mono' {z' : ℝ} (hz : 6 / 25 ≤ z) (hzz : z ≤ z') (hx : 79 / 100 ≤ x) (hx1 : x ≤ 81 / 100) (hg0 : -3 / 100 ≤ g) (hg : g ≤ 0) :
    val x z g (16 / 25) ≤ val x z' g (16 / 25) := by
  have e : val x z' g (16 / 25) - val x z g (16 / 25) = (z' - z) * ((1762 / 625 * x - 656 / 625) + g * ((6 + 64 / 25 + 1536 / 625) * x - (5 + 768 / 625))
      + g ^ 2 * (192 / 25 * x - 87 / 25) + (z + z') * (881 / 625 + g * (1 + 32 / 25 + 256 / 625) + g ^ 2 * (32 / 25))) := by unfold val; ring
  have h1 : 0 ≤ 881 / 625 + g * (1 + 32 / 25 + 256 / 625) + g ^ 2 * (32 / 25) := by linarith only [hg0, sq_nonneg g]
  have h2 : 0 ≤ (1762 / 625 * x - 656 / 625) + g * ((6 + 64 / 25 + 1536 / 625) * x - (5 + 768 / 625)) + g ^ 2 * (192 / 25 * x - 87 / 25) := by
    linarith only [hx, hg0, mul_nonneg (sq_nonneg g) (show 0 ≤ 192 / 25 * x - 87 / 25 by linarith only [hx]),
      mul_nonneg (neg_nonneg.2 hg) (sub_nonneg.2 hx1)]
  have := mul_nonneg (sub_nonneg.2 hzz) (add_nonneg h2 (mul_nonneg (show 0 ≤ z + z' by linarith only [hz, hzz]) h1))
  linarith only [e, this]

/-- The side of the first triangle that comes from the wall `face`. -/
theorem side_face (hz : 6 / 25 ≤ z) (hx : 79 / 100 ≤ x) (hx1 : x ≤ 81 / 100) (hg0 : -3 / 100 ≤ g) (hg : g ≤ 0)
    (h0 : 0 ≤ val x z g (16 / 25)) (hc : 3 * x + 7 * z + 8 * g < 21073 / 5000) : -g * 1231 ≤ 1120 * (x - 4 / 5 + 31 / 5000) := by
  by_contra! h1
  have h2 := val_mono' (x := x) (g := g) hz (show z ≤ (21073 / 5000 - 3 * x - 8 * g) / 7 by linarith only [hc]) hx hx1 hg0 hg
  refine absurd (h0.trans h2) (not_le.2 ?_)
  obtain ⟨u, rfl⟩ : ∃ u, x = 4 / 5 + u := ⟨x - 4 / 5, by ring⟩
  obtain ⟨w, rfl⟩ : ∃ w, g = -(1120 / 1231 * (u + 31 / 5000)) - w := ⟨-(1120 / 1231 * (u + 31 / 5000)) - g, by ring⟩
  have hw : 0 < w := by linarith only [h1]
  have hw1 : w ≤ 1 / 25 := by linarith only [hx, hg0, hw]
  have hu : 0 ≤ u + 1 / 100 := by linarith only [hx]
  have hu1 : 0 ≤ 1 / 100 - u := by linarith only [hx1]
  unfold val
  nlinarith [mul_nonneg hw.le hu, mul_nonneg hw.le hu1, mul_nonneg hu hu1, mul_nonneg hw.le (sub_nonneg.2 hw1), sq_nonneg (u - 1 / 2500),
    mul_nonneg (mul_nonneg hw.le hu) hu1,
    mul_nonneg (mul_nonneg hu hu) hu1, mul_nonneg (mul_nonneg hu hu1) hu1]

/-- A second line above the wall `edge`, for large `x`. -/
theorem edge_line' (h : 1 / 2 ≤ x - z) (hx : 323 / 400 ≤ x) (hx1 : x ≤ 81 / 100) (hg0 : -1 / 50 ≤ g) (hg : g ≤ 0)
    (he : edg x z g ≤ 0) : z < 2528 / 10000 - 181 / 100 * (x - 323 / 400) - 13 / 10 * g := by
  by_contra! hc
  have h2 := edg_mono (x := x) (g := g) hc (by linarith only [hx1, hg]) (by linarith only [h]) (by linarith only [hg0]) hg
  refine absurd (h2.trans he) (not_le.2 ?_)
  obtain ⟨u, rfl⟩ : ∃ u, x = 323 / 400 + u := ⟨x - 323 / 400, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, g = -v := ⟨-g, by ring⟩
  have hu : 0 ≤ u := by linarith only [hx]
  have hu1 : 0 ≤ 1 / 400 - u := by linarith only [hx1]
  have hv : 0 ≤ v := by linarith only [hg]
  have hv1 : 0 ≤ 1 / 50 - v := by linarith only [hg0]
  unfold edg
  nlinarith [mul_nonneg hu hu1, mul_nonneg hv hv1, mul_nonneg hu hv, mul_nonneg (mul_nonneg hv hv) hv1, mul_nonneg (mul_nonneg hu hv) hu1,
    mul_nonneg (mul_nonneg hu hv) hv]

theorem x_upper (h : 1 / 2 ≤ x - z) (hz : 6 / 25 ≤ z) (hx1 : x ≤ 81 / 100) (hg0 : -1 / 50 ≤ g) (hg : g ≤ 0)
    (he : edg x z g ≤ 0) (h0 : 0 ≤ val x z g (16 / 25)) : x < 323 / 400 := by
  by_contra! hx
  have h2 := val_mono' (x := x) (g := g) hz (edge_line' h hx hx1 hg0 hg he).le (by linarith only [hx]) hx1 (by linarith only [hg0]) hg
  refine absurd (h0.trans h2) (not_le.2 ?_)
  obtain ⟨u, rfl⟩ : ∃ u, x = 323 / 400 + u := ⟨x - 323 / 400, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, g = -v := ⟨-g, by ring⟩
  have hu : 0 ≤ u := by linarith only [hx]
  have hu1 : 0 ≤ 1 / 400 - u := by linarith only [hx1]
  have hv : 0 ≤ v := by linarith only [hg]
  have hv1 : 0 ≤ 1 / 50 - v := by linarith only [hg0]
  unfold val
  nlinarith only [hx, hu1, mul_nonneg hu hu1, mul_nonneg hv hv1, mul_nonneg hu hv, mul_nonneg (mul_nonneg hv hv) hv1]

/-- The wall `edge` in the right triangle. -/
theorem edge_line (h : 1 / 2 ≤ x - z) (hx1 : x ≤ 323 / 400) (hg0 : -1 / 80 ≤ g) (hg : g ≤ 0)
    (he : edg x z g ≤ 0) (hs : -g * 93 ≤ 1120 * (x - 4 / 5 - 259 / 50000)) :
    z < 26649 / 100000 - 183 / 100 * (x - 4 / 5) - 631 / 500 * g := by
  by_contra! hc
  have h2 := edg_mono (x := x) (g := g) hc (by linarith only [hx1, hg]) (by linarith only [h]) (by linarith only [hg0]) hg
  refine absurd (h2.trans he) (not_le.2 ?_)
  obtain ⟨v, rfl⟩ : ∃ v, g = -v := ⟨-g, by ring⟩
  obtain ⟨u, rfl⟩ : ∃ u, x = 4 / 5 + 259 / 50000 + 93 / 1120 * v + u := ⟨x - (4 / 5 + 259 / 50000 + 93 / 1120 * v), by ring⟩
  have hu : 0 ≤ u := by linarith only [hs]
  have hv : 0 ≤ v := by linarith only [hg]
  have hu1 : 0 ≤ 29 / 12500 - u := by linarith only [hg, hx1]
  have hv1 : 0 ≤ 1 / 80 - v := by linarith only [hg0]
  unfold edg
  nlinarith [mul_nonneg hu hu1, mul_nonneg hv hv1, mul_nonneg hu hv, mul_nonneg (mul_nonneg hv hv) hv1, mul_nonneg (mul_nonneg hu hv) hu1,
    mul_nonneg (mul_nonneg hu hv) hv]

/-- The side of the second triangle that comes from the walls `edge` and `face`. -/
theorem side_edge (hz : 6 / 25 ≤ z) (hx : 79 / 100 ≤ x) (hx1 : x ≤ 81 / 100) (hg0 : -3 / 100 ≤ g) (hg : g ≤ 0)
    (h0 : 0 ≤ val x z g (16 / 25)) (hc : z < 26649 / 100000 - 183 / 100 * (x - 4 / 5) - 631 / 500 * g) : -g * 139 ≤ 1120 * (4 / 5 + 3 / 400 - x) := by
  by_contra! h1
  have h2 := val_mono' (x := x) (g := g) hz hc.le hx hx1 hg0 hg
  refine absurd (h0.trans h2) (not_le.2 ?_)
  obtain ⟨v, rfl⟩ : ∃ v, g = -v := ⟨-g, by ring⟩
  obtain ⟨w, rfl⟩ : ∃ w, x = 4 / 5 + 3 / 400 - 139 / 1120 * v + w := ⟨x - (4 / 5 + 3 / 400 - 139 / 1120 * v), by ring⟩
  have hv : 0 ≤ v := by linarith only [hg]
  have hw : 0 < w := by linarith only [h1]
  have hv1 : 0 ≤ 3 / 100 - v := by linarith only [hg0]
  have hw1 : 0 ≤ 1 / 100 - w := by linarith only [hg0, hx1, hw]
  unfold val
  nlinarith only [hg0, hg, h1, hw, hv1, hw1, mul_nonneg hw.le hv, mul_nonneg hw.le hw1, mul_nonneg hv hv1,
    mul_nonneg (mul_nonneg hv hv) hv1]

/-- **The two triangles.** A solid that satisfies the four walls and lies below the plane has `(x, g)` in one of two triangles, and `z` lies below the plane in the
first case and below a second plane, close to the wall `edge`, in the second case. -/
theorem triangles (h : 1 / 2 ≤ x - z) (hz : 0 ≤ z) (hx1 : x ≤ 1) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0)
    (he : edg x z g ≤ 0) (hf : ∀ r : ℝ, 0 < act x z g r → 0 ≤ val x z g r) (hc : 3 * x + 7 * z + 8 * g < 21073 / 5000) :
    6 / 25 < z ∧ ((-g * 1231 ≤ 1120 * (x - 4 / 5 + 31 / 5000) ∧ 1120 * (x - 4 / 5 - 259 / 50000) ≤ -g * 93) ∨
      (1120 * (x - 4 / 5 - 259 / 50000) ≥ -g * 93 ∧ -g * 139 ≤ 1120 * (4 / 5 + 3 / 400 - x) ∧
        z < 26649 / 100000 - 183 / 100 * (x - 4 / 5) - 631 / 500 * g)) := by
  obtain ⟨b0, b1⟩ := box h hz hx1 hg0 hg he hf hc
  have v0 := hf _ (act_pos h hz hg0 hg)
  have g0 := g_lower hz b0.le b1.le hg0 hg v0 hc
  have z0 := z_lower hz b0.le b1.le hg0 hg v0
  have v1 := hf _ (act_pos' z0.le b0.le b1.le g0 hg hc)
  have s1 := side_face z0.le b0.le b1.le (by linarith only [b1, g0]) hg v1 hc
  refine ⟨z0, ?_⟩
  rcases le_total (1120 * (x - 4 / 5 - 259 / 50000)) (-g * 93) with h1 | h1
  · exact Or.inl ⟨s1, h1⟩
  · have x1 := x_upper h z0.le b1.le (by linarith only [b1, s1]) hg he v1
    have e1 := edge_line h x1.le (by linarith only [b1, s1, x1]) hg he h1
    exact Or.inr ⟨h1, side_edge z0.le b0.le b1.le (by linarith only [b1, s1]) hg v1 e1, e1⟩

/-! ## The witness

The direction of the outer copy has a rational parameter `k`. With `e = 1-g-k`, `E = 3(1-g)/2 - k²` and `N = 2(1-g)/3 (3/2-k)² + 3e²` put
`t = 2/3 - 2e/E`, `r = 1 - 2ke/E`, `f = (2(1-g)/3 (3/2-k)² - 3e²)/N`, `L = 4(1-g)e(3/2-k)/N`. Then `r` and `L` are the two square roots, and the condition
`B0 = 0` holds. -/

/-- `E`. -/
noncomputable def hE (g k : ℝ) : ℝ := 3 / 2 * (1 - g) - k ^ 2
/-- `N`. -/
noncomputable def hN (g k : ℝ) : ℝ := 2 / 3 * (1 - g) * (3 / 2 - k) ^ 2 + 3 * (1 - g - k) ^ 2
/-- `N f`. -/
noncomputable def hF (g k : ℝ) : ℝ := 2 / 3 * (1 - g) * (3 / 2 - k) ^ 2 - 3 * (1 - g - k) ^ 2
/-- `N L`. -/
noncomputable def hL (g k : ℝ) : ℝ := 4 * (1 - g) * (1 - g - k) * (3 / 2 - k)
/-- `E r`. -/
noncomputable def hR (g k : ℝ) : ℝ := hE g k - 2 * k * (1 - g - k)
/-- `E t`. -/
noncomputable def hT (g k : ℝ) : ℝ := 2 / 3 * hE g k - 2 * (1 - g - k)
/-- `E Y`. -/
noncomputable def hY (x z g k : ℝ) : ℝ := (1 + x - z) / 3 * hE g k + (2 * x + z - 1) * hT g k
/-- `N E r U`. -/
noncomputable def hA (g k : ℝ) : ℝ := (1 - g) * hN g k * hE g k - 2 * k * (1 - g - k) * hL g k
/-- `N E r X`. -/
noncomputable def hB (x z g k : ℝ) : ℝ :=
  (1 + z - x) / 2 * hL g k * hR g k + ((1 + x - z) * (1 - g) / 2 * hT g k - (2 * x + z - 1) * (1 + 2 * g) / 3 * hE g k) * hF g k
/-- `E (1 - 2 x r)`. -/
noncomputable def polyH (x g k : ℝ) : ℝ := hE g k - 2 * x * hR g k
/-- `E (Y - r (x+z))`. -/
noncomputable def polyY (x z g k : ℝ) : ℝ := hY x z g k - hR g k * (x + z)
/-- `N E² r D0`. -/
noncomputable def polyD (x z g k : ℝ) : ℝ :=
  hA g k * hY x z g k - hB x z g k * hE g k + hR g k * (1 - z - 2 * g * x) * (hE g k - hY x z g k) * hN g k - 2 * x * hR g k * (hA g k - hB x z g k)

/-! ## The certificates: all coefficients are positive -/

/-- `x` on the triangle 1. -/
noncomputable def x1 (a b c : ℝ) : ℝ := 3969/5000 * a + 40259/50000 * b + (80611/100000) * c

/-- `g` on the triangle 1. -/
noncomputable def g1 (a b c : ℝ) : ℝ := 0 * a + 0 * b + (-7/625) * c

/-- `z` on the triangle 1. -/
noncomputable def z1 (a b c : ℝ) : ℝ := 4583/17500 * a + 89953/350000 * b + (26941/100000) * c

/-- `k` on the triangle 1. -/
noncomputable def k1 (a b c : ℝ) : ℝ := 1530907/2000000 * a + 15174217/20000000 * b + (31025273/40000000) * c

theorem polyH_1 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : 0 ≤ polyH (x1 a b c) (g1 a b c) (k1 a b c) := by
  obtain rfl : a = 1 - b - c := by linarith only [h]
  have e : polyH (x1 (1 - b - c) b c) (g1 (1 - b - c) b c) (k1 (1 - b - c) b c) =
      2308003208500030781/80000000000000000000 * c ^ 3 + 3329726493901539487/40000000000000000000 * b * c ^ 2
        + 1596305012403067783/20000000000000000000 * b ^ 2 * c + 254219559374374949/10000000000000000000 * b ^ 3
        + 361671124379295257/4000000000000000000 * (1 - b - c) * c ^ 2 + 174520908153319313/1000000000000000000 * (1 - b - c) * b * c
        + 83979402391051017/1000000000000000000 * (1 - b - c) * b ^ 2 + 18902919090578343/200000000000000000 * (1 - b - c) ^ 2 * c
        + 9150020353860687/100000000000000000 * (1 - b - c) ^ 2 * b + 329437918303619/10000000000000000 * (1 - b - c) ^ 3 := by
    unfold polyH hR hE x1 g1 k1; ring
  rw [e]
  generalize 1 - b - c = a at *
  positivity

theorem polyY_1 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : 0 ≤ polyY (x1 a b c) (z1 a b c) (g1 a b c) (k1 a b c) := by
  obtain rfl : a = 1 - b - c := by linarith
  have e : polyY (x1 (1 - b - c) b c) (z1 (1 - b - c) b c) (g1 (1 - b - c) b c) (k1 (1 - b - c) b c) =
      5919977211386773/120000000000000000000 * c ^ 3 + 45737526368016247/420000000000000000000 * b * c ^ 2
        + 2339074678930339/30000000000000000000 * b ^ 2 * c + 93974246578189/5000000000000000000 * b ^ 3
        + 82041509566861/2100000000000000000 * (1 - b - c) * c ^ 2 + 94978899258553/350000000000000000 * (1 - b - c) * b * c
        + 1827620329373/7500000000000000 * (1 - b - c) * b ^ 2 + 29525773546487/2100000000000000000 * (1 - b - c) ^ 2 * c
        + 260449884662213/1050000000000000000 * (1 - b - c) ^ 2 * b + 1272792511841/52500000000000000 * (1 - b - c) ^ 3 := by
    unfold polyY hY hR hT hE x1 z1 g1 k1; ring
  rw [e]
  generalize 1 - b - c = a at *
  positivity

set_option maxRecDepth 4000 in
theorem polyD_1 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : 0 ≤ polyD (x1 a b c) (z1 a b c) (g1 a b c) (k1 a b c) := by
  obtain rfl : a = 1 - b - c := by linarith
  have e : polyD (x1 (1 - b - c) b c) (z1 (1 - b - c) b c) (g1 (1 - b - c) b c) (k1 (1 - b - c) b c) =
      2856874945774035602593479730155424043373154345371984059/115200000000000000000000000000000000000000000000000000000000 * c ^ 10
        + 3883037851094062326912706848499923604242405109701597671/16128000000000000000000000000000000000000000000000000000000 * b * c ^ 9
        + 93072034150555177773368918014113985101527101226302682907/89600000000000000000000000000000000000000000000000000000000 * b ^ 2 * c ^ 8
        + 7387419352290097032261884059679014788093141812500025461637/2822400000000000000000000000000000000000000000000000000000000 * b ^ 3 * c ^ 7
        + 6002178326540137889361971431981323254906751590883938391953/1411200000000000000000000000000000000000000000000000000000000 * b ^ 4 * c ^ 6
        + 1090563542152509083868258400485502623522142928366232027727/235200000000000000000000000000000000000000000000000000000000 * b ^ 5 * c ^ 5
        + 240666694859946501830250113591887891118029853334622225399/70560000000000000000000000000000000000000000000000000000000 * b ^ 6 * c ^ 4
        + 291507876375827566435004036100036930095765489691279795479/176400000000000000000000000000000000000000000000000000000000 * b ^ 7 * c ^ 3
        + 14524507012796289849560654294257959794597700335088362861/29400000000000000000000000000000000000000000000000000000000 * b ^ 8 * c ^ 2
        + 384883217865312057193487745284890002095214242343962363/4900000000000000000000000000000000000000000000000000000000 * b ^ 9 * c
        + 4302987828054202839510656998922121272064780670761/980000000000000000000000000000000000000000000000000000 * b ^ 10
        + 7900714022030040900532810807629258033370422480936605361/44800000000000000000000000000000000000000000000000000000000 * (1 - b - c) * c ^ 9
        + 650649310773849807165246958592668439499426271457307776741/403200000000000000000000000000000000000000000000000000000000 * (1 - b - c) * b * c ^ 8
        + 6086169920837637400545809291418128794472834691219814964947/940800000000000000000000000000000000000000000000000000000000 * (1 - b - c) * b ^ 2 * c ^ 7
        + 7012232715616664116411368823764545329100520728562854989931/470400000000000000000000000000000000000000000000000000000000 * (1 - b - c) * b ^ 3 * c ^ 6
        + 3067492680195059902822985404103770027248904858721688809333/141120000000000000000000000000000000000000000000000000000000 * (1 - b - c) * b ^ 4 * c ^ 5
        + 348773024529157554296548556351104643489815647060375451033/16800000000000000000000000000000000000000000000000000000000 * (1 - b - c) * b ^ 5 * c ^ 4
        + 761270247940175643169949143021370385633335927211221344897/58800000000000000000000000000000000000000000000000000000000 * (1 - b - c) * b ^ 6 * c ^ 3
        + 446173691098997758832490740047457592047952889266060943099/88200000000000000000000000000000000000000000000000000000000 * (1 - b - c) * b ^ 7 * c ^ 2
        + 16384744627563001381598818313582740071790709122515617749/14700000000000000000000000000000000000000000000000000000000 * (1 - b - c) * b ^ 8 * c
        + 407754880887761719425819122416885446786647252383353/3920000000000000000000000000000000000000000000000000000 * (1 - b - c) * b ^ 9
        + 28605130212572859529385000044323675298184934164621834129/53760000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 2 * c ^ 8
        + 2672047892673031452353699352250615782412879873175222753587/564480000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 2 * b * c ^ 7
        + 562438876682722265512887043399352890554644916579430963471/31360000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 2 * c ^ 6
        + 357310215807890288919102850213487792673696452674974341129/9408000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 3 * c ^ 5
        + 695780775091391971300128814537684691079485467756407394313/14112000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 4 * c ^ 4
        + 473227694173474383833795482309485882116801251944046852787/11760000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 5 * c ^ 3
        + 39542125690764426122424563687396102337242115890438907157/1960000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 6 * c ^ 2
        + 50081720002430630848130121986652055973107419939295088941/8820000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 7 * c
        + 4033368661582041560821875117727346693073254040696211/5880000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 8
        + 99817779564837734774731265652962448015749027557457329339/112896000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 3 * c ^ 7
        + 461620104616876517776741941163675523017303717381291122971/56448000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 3 * b * c ^ 6
        + 8046107425315698262421882884551475437847966190047727447/268800000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 2 * c ^ 5
        + 54483413687979631297211971845977865349343028359052828193/940800000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 3 * c ^ 4
        + 91618800572344725644418879441690563143495260317172618557/1411200000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 4 * c ^ 3
        + 50017452821279344339816214397778562611930855216302934747/1176000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 5 * c ^ 2
        + 26730759093730609261447000442556387300015059162513668709/1764000000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 6 * c
        + 5344379236620145533633303461487804253730653670043139/2352000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 7
        + 21086877485034795863412257580162486175879643530249031/23520000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 4 * c ^ 6
        + 547078617680473192037738539658172742188656783181411527/56448000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 4 * b * c ^ 5
        + 323168679266415550615315487985120309694990978967296363/9408000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 4 * b ^ 2 * c ^ 4
        + 45771240296320235405613612439413001685596068176241821/784000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 4 * b ^ 3 * c ^ 3
        + 5293123863409503804824077226406868357882278511125109/100800000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 4 * b ^ 4 * c ^ 2
        + 142293439035401518186658396716160666053594524059020537/5880000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 4 * b ^ 5 * c
        + 176982631221701097184491001147430390628274466724029/39200000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 4 * b ^ 6
        + 3999506575270314059386290384095222715693948563123397/6272000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 5 * c ^ 5
        + 49931555316828570863347043473752223316358331525248467/5644800000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 5 * b * c ^ 4
        + 67068613793741738073450594364453908026268307555475737/2352000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 5 * b ^ 2 * c ^ 3
        + 45663939567732284839280781270805070120620089589860539/1176000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 5 * b ^ 3 * c ^ 2
        + 85754529208194801038893171349915369986925358928523261/3528000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 5 * b ^ 4 * c
        + 136054205591551500369448068388764985703254728512669/23520000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 5 * b ^ 5
        + 455878657141016890504385602499585141609118845294033/1008000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 6 * c ^ 4
        + 3269535479463265465551848059716243431501305753670251/504000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 6 * b * c ^ 3
        + 1387837920480636412981467863130024421860764364360283/84000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 6 * b ^ 2 * c ^ 2
        + 1938464180672948230768771479764266541093765738436617/126000000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 6 * b ^ 3 * c
        + 16456069391767197047245109585172718133995074731/3360000000000000000000000000000000000000000000000 * (1 - b - c) ^ 6 * b ^ 4
        + 12663414013502247516595257737331742929040825090697/33600000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 7 * c ^ 3
        + 1244832845392514360032147899502147173321417766582801/352800000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 7 * b * c ^ 2
        + 16427630522456219533197637431736639786545702652649/2800000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 7 * b ^ 2 * c
        + 212818180231595069356427547096215734799915714623/78400000000000000000000000000000000000000000000000 * (1 - b - c) ^ 7 * b ^ 3
        + 726798583740759492475123093397050722266517961673/2940000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 8 * c ^ 2
        + 10523492544379147168188954020484459929552334297697/8820000000000000000000000000000000000000000000000000 * (1 - b - c) ^ 8 * b * c
        + 11044999842458650630425004226223718112726830127/11760000000000000000000000000000000000000000000000 * (1 - b - c) ^ 8 * b ^ 2
        + 32506085110442075602766924827942161012177827563/352800000000000000000000000000000000000000000000000 * (1 - b - c) ^ 9 * c
        + 425522868925602386516264162241958802437467559/2352000000000000000000000000000000000000000000000 * (1 - b - c) ^ 9 * b
        + 280332906086887233942325844525361802020087/19600000000000000000000000000000000000000000000 * (1 - b - c) ^ 10 := by
    unfold polyD hA hB hY hN hL hF hR hT hE x1 z1 g1 k1; ring
  rw [e]
  generalize 1 - b - c = a at *
  positivity

/-- `x` on the triangle 2. -/
noncomputable def x2 (a b c : ℝ) : ℝ := 40259/50000 * a + 323/400 * b + (80611/100000) * c

/-- `g` on the triangle 2. -/
noncomputable def g2 (a b c : ℝ) : ℝ := 0 * a + 0 * b + (-7/625) * c

/-- `z` on the triangle 2. -/
noncomputable def z2 (a b c : ℝ) : ℝ := 1285053/5000000 * a + 50553/200000 * b + (2694431/10000000) * c

/-- `k` on the triangle 2. -/
noncomputable def k2 (a b c : ℝ) : ℝ := 474187/625000 * a + 3787/5000 * b + (969563/1250000) * c

theorem polyH_2 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : 0 ≤ polyH (x2 a b c) (g2 a b c) (k2 a b c) := by
  obtain rfl : a = 1 - b - c := by linarith
  have e : polyH (x2 (1 - b - c) b c) (g2 (1 - b - c) b c) (k2 (1 - b - c) b c) =
      2252760437231941/78125000000000000 * c ^ 3 + 25531793432231/312500000000000 * b * c ^ 2 + 19165249363/250000000000 * b ^ 2 * c
        + 118974013/5000000000 * b ^ 3 + 3250934746752647/39062500000000000 * (1 - b - c) * c ^ 2
        + 12225593308799/78125000000000 * (1 - b - c) * b * c + 9128439531/125000000000 * (1 - b - c) * b ^ 2
        + 1558971635916383/19531250000000000 * (1 - b - c) ^ 2 * c + 5833069207671/78125000000000 * (1 - b - c) ^ 2 * b
        + 248345508224029/9765625000000000 * (1 - b - c) ^ 3 := by
    unfold polyH hR hE x2 g2 k2; ring
  rw [e]
  generalize 1 - b - c = a at *
  positivity

theorem polyY_2 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : 0 ≤ polyY (x2 a b c) (z2 a b c) (g2 a b c) (k2 a b c) := by
  obtain rfl : a = 1 - b - c := by linarith only [h]
  have e : polyY (x2 (1 - b - c) b c) (z2 (1 - b - c) b c) (g2 (1 - b - c) b c) (k2 (1 - b - c) b c) =
      141048260579187/3906250000000000000 * c ^ 3 + 192062991985011/78125000000000000 * b * c ^ 2 + 1507009142073/312500000000000 * b ^ 2 * c
        + 3000066981/1250000000000 * b ^ 3 + 435415817303821/5859375000000000000 * (1 - b - c) * c ^ 2
        + 285309339680947/58593750000000000 * (1 - b - c) * b * c + 2254315069301/468750000000000 * (1 - b - c) * b ^ 2
        + 5656939746967/117187500000000000 * (1 - b - c) ^ 2 * c + 141774780460573/58593750000000000 * (1 - b - c) ^ 2 * b
        + 15339713534443/1464843750000000000 * (1 - b - c) ^ 3 := by
    unfold polyY hY hR hT hE x2 z2 g2 k2; ring
  rw [e]
  generalize 1 - b - c = a at *
  positivity

set_option maxRecDepth 4000 in
theorem polyD_2 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : 0 ≤ polyD (x2 a b c) (z2 a b c) (g2 a b c) (k2 a b c) := by
  obtain rfl : a = 1 - b - c := by linarith only [h]
  have e : polyD (x2 (1 - b - c) b c) (z2 (1 - b - c) b c) (g2 (1 - b - c) b c) (k2 (1 - b - c) b c) =
      4151919187506570737880761985407259143231992326771/238418579101562500000000000000000000000000000000000000 * c ^ 10
        + 29401943287376327578269248615822878280418215462049/59604644775390625000000000000000000000000000000000000 * b * c ^ 9
        + 34739389108892602983000217938750373711594700110257/9536743164062500000000000000000000000000000000000000 * b ^ 2 * c ^ 8
        + 642312496403083145917940678213838919434102032397/47683715820312500000000000000000000000000000000000 * b ^ 3 * c ^ 7
        + 5736393786198405349624941232062582195291656823/190734863281250000000000000000000000000000000000 * b ^ 4 * c ^ 6
        + 6683513666584124367432738898320777158403387/152587890625000000000000000000000000000000000 * b ^ 5 * c ^ 5
        + 52300796675027284211481946794028090516659/1220703125000000000000000000000000000000000 * b ^ 6 * c ^ 4
        + 68501260870068863663464427399309338983/2441406250000000000000000000000000000000 * b ^ 7 * c ^ 3
        + 144564911727632604737549138701998567/12207031250000000000000000000000000000 * b ^ 8 * c ^ 2
        + 570431941588929031428316243889367/195312500000000000000000000000000000 * b ^ 9 * c
        + 200285899491329635883456019201/625000000000000000000000000000000 * b ^ 10
        + 10512192074580472900763097781100179181379588719009/59604644775390625000000000000000000000000000000000000 * (1 - b - c) * c ^ 9
        + 105737579848607492549037151072331124592934305067989/23841857910156250000000000000000000000000000000000000 * (1 - b - c) * b * c ^ 8
        + 34592989469490994326948305180858924080810770885871/1192092895507812500000000000000000000000000000000000 * (1 - b - c) * b ^ 2 * c ^ 7
        + 139693938428101354489639715490515684209222520963/1490116119384765625000000000000000000000000000000 * (1 - b - c) * b ^ 3 * c ^ 6
        + 3418431072584975808175950011876264213069182523/19073486328125000000000000000000000000000000000 * (1 - b - c) * b ^ 4 * c ^ 5
        + 16582161383347116417157065948977529243605401/76293945312500000000000000000000000000000000 * (1 - b - c) * b ^ 5 * c ^ 4
        + 51870410364616269697364819300513331008749/305175781250000000000000000000000000000000 * (1 - b - c) * b ^ 6 * c ^ 3
        + 25461720669575515255699116873799113863/305175781250000000000000000000000000000 * (1 - b - c) * b ^ 7 * c ^ 2
        + 572856587910503283606442398584874467/24414062500000000000000000000000000000 * (1 - b - c) * b ^ 8 * c
        + 112962148783027841483502895417833/39062500000000000000000000000000000 * (1 - b - c) * b ^ 9
        + 566373829468939441387559141637453699217403446407451/715255737304687500000000000000000000000000000000000000 * (1 - b - c) ^ 2 * c ^ 8
        + 525199114564720793254484832731072790099281143086519/29802322387695312500000000000000000000000000000000000 * (1 - b - c) ^ 2 * b * c ^ 7
        + 90099435496021430888422039916380978790264688495349/894069671630859375000000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 2 * c ^ 6
        + 997253436668578502507837914350584423282037360629/3576278686523437500000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 3 * c ^ 5
        + 8468807208216313033066204006535422472169584717/19073486328125000000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 4 * c ^ 4
        + 49272776011092582218945477626208848799280833/114440917968750000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 5 * c ^ 3
        + 28886153973967559814459280276355672178847/114440917968750000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 6 * c ^ 2
        + 503934709765356199716024261934043399/6103515625000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 7 * c
        + 13599555717578080984788792394269287/1171875000000000000000000000000000000 * (1 - b - c) ^ 2 * b ^ 8
        + 111277133752198524617353323130875106097806504753921/53644180297851562500000000000000000000000000000000000 * (1 - b - c) ^ 3 * c ^ 7
        + 680763123465773460563549314593666635010336643817699/16763806343078613281250000000000000000000000000000000 * (1 - b - c) ^ 3 * b * c ^ 6
        + 3562381632788075471937326392167842352007528241161/17881393432617187500000000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 2 * c ^ 5
        + 2464831845112948542084706658414823308516939214439/5364418029785156250000000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 3 * c ^ 4
        + 25116689443561407349914236102822644065344138321/42915344238281250000000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 4 * c ^ 3
        + 6087816875719751868997045350906031075779337/14305114746093750000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 5 * c ^ 2
        + 28544968017449169787341431711894462196263/171661376953125000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 6 * c
        + 7467584572729063868451193957029966047/274658203125000000000000000000000000000 * (1 - b - c) ^ 3 * b ^ 7
        + 470242218706790710377250391700291852651800397207287/134110450744628906250000000000000000000000000000000000 * (1 - b - c) ^ 4 * c ^ 6
        + 801717698064891711048662485326747254884373061970967/13411045074462890625000000000000000000000000000000000 * (1 - b - c) ^ 4 * b * c ^ 5
        + 131515329968855055481152196708627628839985117664449/536441802978515625000000000000000000000000000000000 * (1 - b - c) ^ 4 * b ^ 2 * c ^ 4
        + 2429380789763038756505414761131135522035031793549/5364418029785156250000000000000000000000000000000 * (1 - b - c) ^ 4 * b ^ 3 * c ^ 3
        + 2321940261994213349613338594104078552875725503/5364418029785156250000000000000000000000000000 * (1 - b - c) ^ 4 * b ^ 4 * c ^ 2
        + 9006192606943034642350161168752792382715157/42915344238281250000000000000000000000000000 * (1 - b - c) ^ 4 * b ^ 5 * c
        + 1876810193285285102426230722160603750927/45776367187500000000000000000000000000000 * (1 - b - c) ^ 4 * b ^ 6
        + 89109510711587426772080219760947718568653990477197/22351741790771484375000000000000000000000000000000000 * (1 - b - c) ^ 5 * c ^ 5
        + 1953612339305142177403958769681650394098588749088653/33527612686157226562500000000000000000000000000000000 * (1 - b - c) ^ 5 * b * c ^ 4
        + 128911933167370647407868919980838476865172574230383/670552253723144531250000000000000000000000000000000 * (1 - b - c) ^ 5 * b ^ 2 * c ^ 3
        + 298321549295788483962326602828582149765270949051/1117587089538574218750000000000000000000000000000 * (1 - b - c) ^ 5 * b ^ 3 * c ^ 2
        + 4566889214369546321451901893962335320435684709/26822090148925781250000000000000000000000000000 * (1 - b - c) ^ 5 * b ^ 4 * c
        + 1772305417483312178639356262237604931796051/42915344238281250000000000000000000000000000 * (1 - b - c) ^ 5 * b ^ 5
        + 206252866008379441153941338450655740541564705066571/67055225372314453125000000000000000000000000000000000 * (1 - b - c) ^ 6 * c ^ 4
        + 125990930162552955358436849590838213866730219045497/3352761268615722656250000000000000000000000000000000 * (1 - b - c) ^ 6 * b * c ^ 3
        + 2620075146698463346695377614400431954562233626533/27939677238464355468750000000000000000000000000000 * (1 - b - c) ^ 6 * b ^ 2 * c ^ 2
        + 146012215195215017310541599899876600798915373647/1676380634307861328125000000000000000000000000000 * (1 - b - c) ^ 6 * b ^ 3 * c
        + 298538795938538945708660186959531192370234137/10728836059570312500000000000000000000000000000 * (1 - b - c) ^ 6 * b ^ 4
        + 26490363585583502154667326719189591151416088051803/16763806343078613281250000000000000000000000000000000 * (1 - b - c) ^ 7 * c ^ 3
        + 32368990207747754815113609723817746059669212817621/2095475792884826660156250000000000000000000000000000 * (1 - b - c) ^ 7 * b * c ^ 2
        + 1089773206612229691068138217577670753526285094939/41909515857696533203125000000000000000000000000000 * (1 - b - c) ^ 7 * b ^ 2 * c
        + 813584114530265121697906854545424839749702511/67055225372314453125000000000000000000000000000 * (1 - b - c) ^ 7 * b ^ 3
        + 2383705449047790658325048041755407655055610273/4656612873077392578125000000000000000000000000000 * (1 - b - c) ^ 8 * c ^ 2
        + 15371600372169189273830222009046614578988168857583/4190951585769653320312500000000000000000000000000000 * (1 - b - c) ^ 8 * b * c
        + 42060327574814978965185067643296850326274174909/13411045074462890625000000000000000000000000000000 * (1 - b - c) ^ 8 * b ^ 2
        + 388037069709688381144293246423244578976361606183/4190951585769653320312500000000000000000000000000000 * (1 - b - c) ^ 9 * c
        + 855203035120988743697013074661707919353754703/2235174179077148437500000000000000000000000000000 * (1 - b - c) ^ 9 * b
        + 91321050868042669141787416143680948125403009/13411045074462890625000000000000000000000000000000 * (1 - b - c) ^ 10 := by
    unfold polyD hA hB hY hN hL hF hR hT hE x2 z2 g2 k2; ring
  rw [e]
  generalize 1 - b - c = a at *
  positivity

/-! ## Both triangles -/

section Witness

variable {x z g k : ℝ}

theorem hE_pos (g1 : g ≤ 0) (k0 : 3 / 4 ≤ k) (k1 : k ≤ 39 / 50) : 89 / 100 ≤ hE g k := by unfold hE; nlinarith

theorem hE_le (g0 : -3 / 200 ≤ g) (k0 : 3 / 4 ≤ k) : hE g k ≤ 97 / 100 := by unfold hE; nlinarith only [g0, k0]

theorem hR_pos (g0 : -3 / 200 ≤ g) (g1 : g ≤ 0) (k0 : 3 / 4 ≤ k) (k1 : k ≤ 39 / 50) (e1 : 1 - g - k ≤ 1 / 4) : 0 < hR g k := by
  have := hE_pos g1 k0 k1
  have h : k * (1 - g - k) ≤ 39 / 50 * (1 / 4) := by nlinarith only [g0, k0, e1]
  unfold hR; linarith only [this, h]

theorem hN_pos (g1 : g ≤ 0) (e0 : 23 / 100 ≤ 1 - g - k) : 0 < hN g k := by
  unfold hN
  have := mul_nonneg (show 0 ≤ 2 / 3 * (1 - g) by linarith only [g1]) (sq_nonneg (3 / 2 - k))
  nlinarith only [e0, this]

theorem t_bounds (g0 : -3 / 200 ≤ g) (g1 : g ≤ 0) (k0 : 3 / 4 ≤ k) (k1 : k ≤ 39 / 50) (e0 : 23 / 100 ≤ 1 - g - k) (e1 : 1 - g - k ≤ 1 / 4) :
    1 / 10 ≤ hT g k / hE g k ∧ hT g k / hE g k ≤ 1 / 5 := by
  have h0 := hE_pos g1 k0 k1
  have h1 := hE_le g0 k0
  have h : 0 < hE g k := by linarith only [h0]
  rw [le_div_iff₀ h, div_le_iff₀ h]
  unfold hT
  constructor <;> linarith

theorem f_bounds (g0 : -3 / 200 ≤ g) (g1 : g ≤ 0) (k0 : 3 / 4 ≤ k) (k1 : k ≤ 39 / 50) (e0 : 23 / 100 ≤ 1 - g - k) (e1 : 1 - g - k ≤ 1 / 4) :
    27 / 100 ≤ hF g k / hN g k ∧ hF g k / hN g k ≤ 11 / 25 := by
  have hN := hN_pos g1 e0
  rw [le_div_iff₀ hN, div_le_iff₀ hN]
  have p0 : (18 / 25) ^ 2 ≤ (3 / 2 - k) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [k1]) 2
  have p1 : (3 / 2 - k) ^ 2 ≤ (3 / 4) ^ 2 := pow_le_pow_left₀ (by linarith only [k1]) (by linarith only [k0]) 2
  have q0 : (23 / 100) ^ 2 ≤ (1 - g - k) ^ 2 := pow_le_pow_left₀ (by norm_num) e0 2
  have q1 : (1 - g - k) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (by linarith only [g1, k1]) e1 2
  have r0 : 2 / 3 * (18 / 25) ^ 2 ≤ 2 / 3 * (1 - g) * (3 / 2 - k) ^ 2 := by
    linarith only [p0, mul_nonneg (neg_nonneg.2 g1) (sq_nonneg (3 / 2 - k))]
  have r1 : 2 / 3 * (1 - g) * (3 / 2 - k) ^ 2 ≤ 2 / 3 * (203 / 200) * (3 / 4) ^ 2 := by
    linarith only [p1, mul_nonneg (show 0 ≤ g + 3 / 200 by linarith only [g0]) (sq_nonneg (3 / 2 - k))]
  unfold hF BelowFifthPlane.hN
  constructor <;> linarith

/-- The three polynomial inequalities give the passage. -/
theorem isRupert_of_polys [DecidableEq ℝ³] {z' : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (x0 : 79 / 100 ≤ x) (x1 : x ≤ 81 / 100) (g0 : -3 / 200 ≤ g) (g1 : g ≤ 0)
    (z1 : z ≤ 7 / 25) (k0 : 3 / 4 ≤ k) (k1 : k ≤ 39 / 50) (e0 : 23 / 100 ≤ 1 - g - k) (e1 : 1 - g - k ≤ 1 / 4)
    (pH : 0 ≤ polyH x g k) (pY : 0 ≤ polyY x z g k) (pD : 0 ≤ polyD x z g k) (hz' : 6 / 25 ≤ z') (hzz : z' < z) :
    IsRupert (Finset.univ.image (cap x z' p)) := by
  have hE0 : 0 < hE g k := by linarith only [z1, hz', hzz, hE_pos g1 k0 k1]
  have hN0 := hN_pos g1 e0
  have hR0 := hR_pos g0 g1 k0 k1 e1
  obtain ⟨t0, t1⟩ := t_bounds g0 g1 k0 k1 e0 e1
  obtain ⟨f0, f1⟩ := f_bounds g0 g1 k0 k1 e0 e1
  have nE := hE0.ne'
  have nN := hN0.ne'
  have nR := hR0.ne'
  refine isRupert_below_vertex_num (r := hR g k / hE g k) (L := hL g k / hN g k) hp x0 x1 g0 g1 z1 t0 t1 f0 f1 (div_pos hR0 hE0) ?_ ?_ ?_ rfl rfl rfl ?_ ?_ ?_ hz' hzz
  · field_simp
    unfold hR hT hE; ring
  · field_simp
    unfold hR hT hF hL hE hN; ring
  · field_simp
    unfold hR hT hF hL hE hN; ring
  · have e : 2 * x * (hR g k / hE g k) = 1 - polyH x g k / hE g k := by unfold polyH; field_simp; ring
    rw [e]; linarith only [div_nonneg pH hE0.le]
  · have e : cY x z (hT g k / hE g k) = hR g k / hE g k * (x + z) + polyY x z g k / hE g k := by unfold polyY hY cY; field_simp; ring
    rw [e]; linarith only [div_nonneg pY hE0.le]
  · have eU : cU g (hT g k / hE g k) (hF g k / hN g k) (hR g k / hE g k) (hL g k / hN g k) = hA g k / (hN g k * hR g k) := by
      unfold cU
      field_simp
      unfold hA hR hT hF hL hE hN; ring
    have eX : cX x z g (hT g k / hE g k) (hF g k / hN g k) (hR g k / hE g k) (hL g k / hN g k) = hB x z g k / (hN g k * hR g k) := by
      unfold cX hB
      field_simp
    have eY : cY x z (hT g k / hE g k) = hY x z g k / hE g k := by unfold hY cY; field_simp
    have e : side2 (hR g k / hE g k) (hA g k / (hN g k * hR g k)) (hB x z g k / (hN g k * hR g k)) (hY x z g k / hE g k) (1 - z - 2 * g * x) (2 * x) =
        polyD x z g k / (hN g k * hE g k * hR g k) := by
      unfold side2 polyD
      field_simp
    rw [eU, eX, eY, e]
    exact div_nonneg pD (by positivity)

end Witness

/-- **Below the fifth plane.** A solid that satisfies the four walls and lies below the plane is Rupert. -/
theorem isRupert_of_walls [DecidableEq ℝ³] {x z g : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (h : 1 / 2 ≤ x - z) (hz : 0 ≤ z) (hx1 : x ≤ 1) (hg0 : -1 / 2 ≤ g)
    (hg : g ≤ 0)
    (he : edg x z g ≤ 0) (hf : ∀ r : ℝ, 0 < act x z g r → 0 ≤ val x z g r) (hc : 3 * x + 7 * z + 8 * g < 21073 / 5000) :
    IsRupert (Finset.univ.image (cap x z p)) := by
  obtain ⟨z0, ⟨h1, h2⟩ | ⟨h1, h2, h3⟩⟩ := triangles h hz hx1 hg0 hg he hf hc
  · -- barycentric coordinates
    obtain ⟨c, hc'⟩ : ∃ c, c = -g / (7 / 625) := ⟨_, rfl⟩
    obtain ⟨b, hb'⟩ : ∃ b, b = (x - 3969 / 5000 - 1231 / 100000 * c) / (569 / 50000) := ⟨_, rfl⟩
    obtain ⟨a, ha'⟩ : ∃ a, a = 1 - b - c := ⟨_, rfl⟩
    have hc0 : 0 ≤ c := by rw [hc']; exact div_nonneg (by linarith only [hg]) (by norm_num)
    have hb0 : 0 ≤ b := by rw [hb', hc']; refine div_nonneg ?_ (by norm_num); linarith only [h1]
    have ha0 : 0 ≤ a := by rw [ha', hb', hc']; linarith only [h2]
    have hs : a + b + c = 1 := by rw [ha']; ring
    have ex : x1 a b c = x := by unfold x1; rw [ha', hb', hc']; ring
    have eg : g1 a b c = g := by unfold g1; rw [ha', hb', hc']; ring
    have ez : z1 a b c = (21073 / 5000 - 3 * x - 8 * g) / 7 := by unfold z1; rw [ha', hb', hc']; ring
    have pH := polyH_1 ha0 hb0 hc0 hs
    have pY := polyY_1 ha0 hb0 hc0 hs
    have pD := polyD_1 ha0 hb0 hc0 hs
    have k0 : 3 / 4 ≤ k1 a b c := by unfold k1; linarith only [hg, hc, z0, h2, hc', hb', ha']
    have k1' : k1 a b c ≤ 39 / 50 := by unfold k1; linarith only [hc, z0, h1, h2, hc', hb', ha']
    have e0 : 23 / 100 ≤ 1 - g1 a b c - k1 a b c := by unfold k1 g1; linarith only [hc, z0, h1, h2, hc', hb', ha']
    have e1 : 1 - g1 a b c - k1 a b c ≤ 1 / 4 := by unfold k1 g1; linarith only [hc, z0, h1, h2, hc', hb', ha']
    have g0 : -3 / 200 ≤ g1 a b c := by unfold g1; linarith only [hc, z0, h1, h2, hc']
    have x0 : 79 / 100 ≤ x1 a b c := by unfold x1; linarith only [hg, hc, z0, h1, hb', ha']
    have x1' : x1 a b c ≤ 81 / 100 := by unfold x1; linarith only [h1, h2, hb', ha']
    have zz : z1 a b c ≤ 7 / 25 := by unfold z1; linarith only [hc, z0, h1, h2, hc', hb', ha']
    rw [ex] at pH pY pD x0 x1'
    rw [eg] at pH pY pD e0 e1 g0
    exact isRupert_of_polys hp x0 x1' g0 hg zz k0 k1' e0 e1 pH pY pD z0.le (by rw [ez]; linarith only [hc])
  · obtain ⟨c, hc'⟩ : ∃ c, c = -g / (7 / 625) := ⟨_, rfl⟩
    obtain ⟨b, hb'⟩ : ∃ b, b = (x - 40259 / 50000 - 93 / 100000 * c) / (29 / 12500) := ⟨_, rfl⟩
    obtain ⟨a, ha'⟩ : ∃ a, a = 1 - b - c := ⟨_, rfl⟩
    have hc0 : 0 ≤ c := by rw [hc']; exact div_nonneg (by linarith only [hg]) (by norm_num)
    have hb0 : 0 ≤ b := by rw [hb', hc']; refine div_nonneg ?_ (by norm_num); linarith only [h1]
    have ha0 : 0 ≤ a := by rw [ha', hb', hc']; linarith only [h2]
    have hs : a + b + c = 1 := by rw [ha']; ring
    have ex : x2 a b c = x := by unfold x2; rw [ha', hb', hc']; ring
    have eg : g2 a b c = g := by unfold g2; rw [ha', hb', hc']; ring
    have ez : z2 a b c = 26649 / 100000 - 183 / 100 * (x - 4 / 5) - 631 / 500 * g := by unfold z2; rw [ha', hb', hc']; ring
    have pH := polyH_2 ha0 hb0 hc0 hs
    have pY := polyY_2 ha0 hb0 hc0 hs
    have pD := polyD_2 ha0 hb0 hc0 hs
    have k0 : 3 / 4 ≤ k2 a b c := by unfold k2; linarith only [hg, z0, h3, hc', hb', ha']
    have k1' : k2 a b c ≤ 39 / 50 := by unfold k2; linarith only [hc, z0, h1, h2, hc', hb', ha']
    have e0 : 23 / 100 ≤ 1 - g2 a b c - k2 a b c := by unfold k2 g2; linarith only [hc, z0, h1, h2, hc', hb', ha']
    have e1 : 1 - g2 a b c - k2 a b c ≤ 1 / 4 := by unfold k2 g2; linarith only [hc, z0, h2, h3, hc', hb', ha']
    have g0 : -3 / 200 ≤ g2 a b c := by unfold g2; linarith only [hc, z0, h1, h2, hc']
    have x0 : 79 / 100 ≤ x2 a b c := by unfold x2; linarith only [hc, z0, h1, hb', ha']
    have x1' : x2 a b c ≤ 81 / 100 := by unfold x2; linarith only [z0, h2, h3, hb', ha']
    have zz : z2 a b c ≤ 7 / 25 := by unfold z2; linarith only [hc, z0, h1, h2, hc', hb', ha']
    rw [ex] at pH pY pD x0 x1'
    rw [eg] at pH pY pD e0 e1 g0
    exact isRupert_of_polys hp x0 x1' g0 hg zz k0 k1' e0 e1 pH pY pD z0.le (by rw [ez]; exact h3)

theorem cos_range {m : ℝ} (h0 : 1 / 2 ≤ m) : -1 / 2 ≤ septopertCos m ∧ septopertCos m ≤ 0 := by
  have hD : 0 < m ^ 2 + 2 := by positivity
  rw [septopertCos]
  exact ⟨by rw [le_div_iff₀ hD]; linarith only [sq_nonneg (m - 2)], div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le⟩

theorem _root_.MinimalityExtra.solidsBelowAPlaneAreRupert : SolidsBelowAPlaneAreRupert := by
  refine ⟨fun x z m ⟨⟨m0, _⟩, hz, hx, w⟩ hc => ?_, 161 / 200, 51 / 200, 10001 / 20000, septopertRegionContainsRupertSolids.2, ?_⟩
  · obtain ⟨g0, g1⟩ := cos_range m0
    exact isRupert_symmetricSeptopert (isRupert_of_walls (sym_edgesM m) w.half hz hx g0 g1 w.edge w.face hc)
  · have := (cos_range (m := 10001 / 20000) (by norm_num)).2
    linarith only [this]

end BelowFifthPlane
