module

public import MinimalityExtra
public import MinimalityExtra.SeptopertRegion

/-!
# The region of Septopert Classic lies in a small box

Proof of `SeptopertRegionIsSmall`. Here `g ≤ 0` is the cosine of the angles at the apex.

We use the wall `face` only for `r = 17 / 25`. Its first expression `faceT` is positive (`faceT_pos`), so its second expression `faceF` is not negative.
But `faceF` grows with `z` (`faceF_mono`), and `z` is at most `x - 1 / 2` by the wall `half`, and at most a linear function of `x` and `g`
by the wall `edge`. This gives a contradiction if

* `x < 0.774` (`x_lower`, wall `half`), or `x > 0.809` (`x_upper`, wall `edge`);
* `g < -0.0349` (`g_lower`, wall `half` if `x ≤ 0.8045`, wall `edge` otherwise);
* `z < 0.25` (`z_lower`). The bound `z ≤ 0.305` (`z_upper`) follows from the walls `half` and `edge` and the bound for `g`.
-/

@[expose] public section

namespace RegionBox

open ThreefoldFace SeptopertRegion MinimalityExtra

variable {x z g : ℝ}

/-! ## The wall `face` at `r = 17 / 25` -/

theorem faceT_pos (h : 1 / 2 ≤ x - z) (hz : 0 ≤ z) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0) : 0 < faceT x z g (17 / 25) := by
  have h0 : 0 < faceT x z 0 (17 / 25) := by
    simp only [faceT, faceα, faceβ]
    nlinarith [sq_nonneg (x - 12 / 17), mul_nonneg hz (sub_nonneg.2 h), sq_nonneg (x - z - 1/2)]
  have h1 : 0 < faceT x z (-1 / 2) (17 / 25) := by
    simp only [faceT, faceα, faceβ]
    nlinarith [sq_nonneg (x - z - 1 / 2)]
  have e : faceT x z g (17 / 25) = (1 + 2 * g) * faceT x z 0 (17 / 25) + (-2 * g) * faceT x z (-1 / 2) (17 / 25) := by
    simp only [faceT, faceα, faceβ]; ring
  rw [e]
  rcases hg.eq_or_lt with rfl | hg
  · simpa using h0
  · linarith [mul_nonneg (show 0 ≤ 1 + 2 * g by linarith) h0.le, mul_pos (show 0 < -2 * g by linarith) h1]

/-- The second expression grows with `z`. -/
theorem faceF_mono {z' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z') (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0) :
    faceF x z g (17 / 25) ≤ faceF x z' g (17 / 25) := by
  have e : faceF x z' g (17 / 25) - faceF x z g (17 / 25) = (z' - z) * ((1828 / 625 * x - 714 / 625) + g * (7184 / 625 * x - 3992 / 625)
      + g ^ 2 * (204 / 25 * x - 94 / 25) + (z + z') * (914 / 625 + g * (1764 / 625) + g ^ 2 * (34 / 25))) := by
    simp only [faceF, faceA, faceB, faceC]; ring
  have h1 : 0 ≤ 914 / 625 + g * (1764 / 625) + g ^ 2 * (34 / 25) := by nlinarith [sq_nonneg g]
  have h2 : 0 ≤ (1828 / 625 * x - 714 / 625) + g * (7184 / 625 * x - 3992 / 625) + g ^ 2 * (204 / 25 * x - 94 / 25) := by
    have a1 : 0 ≤ (1828 / 625 * (1 / 2) - 714 / 625) + g * (7184 / 625 * (1 / 2) - 3992 / 625) + g ^ 2 * (204 / 25 * (1 / 2) - 94 / 25) := by
      nlinarith [sq_nonneg g]
    have a2 : 0 ≤ (1828 / 625 - 714 / 625) + g * (7184 / 625 - 3992 / 625) + g ^ 2 * (204 / 25 - 94 / 25) := by
      nlinarith [sq_nonneg (g + 1 / 2)]
    nlinarith [mul_nonneg (show 0 ≤ 2 * (1 - x) by linarith) a1, mul_nonneg (show 0 ≤ 2 * x - 1 by linarith) a2]
  linarith [mul_nonneg (sub_nonneg.2 hzz) (add_nonneg h2 (mul_nonneg (show 0 ≤ z + z' by linarith) h1))]

/-- On the wall `half`, the second expression is a polynomial in `x (x - 1)` and `g`. -/
theorem faceF_half (x g : ℝ) : faceF x (x - 1 / 2) g (17 / 25) = (744 / 125 * (x * (x - 1)) + 1299 / 1250) +
    g * (14304 / 625 * (x * (x - 1)) + 4137 / 625) + g ^ 2 * (13728 / 625 * (x * (x - 1)) + 6303 / 1250) := by
  simp only [faceF, faceA, faceB, faceC]; ring

theorem x_lower (h : 1 / 2 ≤ x - z) (hz : 0 ≤ z) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0) (hF : 0 ≤ faceF x z g (17 / 25)) : 774 / 1000 ≤ x := by
  by_contra! hx
  have h0 := hF.trans (faceF_mono (x := x) hz (show z ≤ x - 1 / 2 by linarith) (by linarith) (by linarith) hg0 hg)
  refine absurd h0 (not_le.2 ?_)
  rw [faceF_half]
  have h1 : x * (x - 1) ≤ -174924 / 1000000 := by nlinarith
  have h2 : -1 / 4 ≤ x * (x - 1) := by nlinarith [sq_nonneg (x - 1 / 2)]
  generalize x * (x - 1) = y at *
  nlinarith [mul_nonneg (neg_nonneg.2 hg) (sub_nonneg.2 h2), mul_nonneg (neg_nonneg.2 hg) (sub_nonneg.2 h1),
    mul_nonneg (neg_nonneg.2 hg) (show 0 ≤ g + 1 / 2 by linarith),
    mul_nonneg (mul_nonneg (neg_nonneg.2 hg) (show 0 ≤ g + 1 / 2 by linarith)) (sub_nonneg.2 h2)]

/-! ## The wall `edge` -/

/-- The expression of the wall `edge`. -/
def edgeE (x z g : ℝ) : ℝ := (1 - g) * (x ^ 2 + 2 * x * z - x - z) + g * (2 * x + z - 1) ^ 2

/-- The expression of the wall `edge` grows with `z`. -/
theorem edgeE_strictMono {z' : ℝ} (hz : 0 ≤ z) (hzz : z < z') (hz' : z' ≤ x - 1 / 2) (hg0 : -1 / 2 ≤ g) :
    edgeE x z g < edgeE x z' g := by
  have e : edgeE x z' g - edgeE x z g = (z' - z) * ((1 + g) * (2 * x - 1) + g * (z + z')) := by unfold edgeE; ring
  have h1 : 0 < (1 + g) * (2 * x - 1) + g * (z + z') := by
    linarith [mul_pos (show 0 < 1 + g by linarith) (show 0 < (2 * x - 1) - (z + z') by linarith),
      mul_nonneg (show 0 ≤ 1 + 2 * g by linarith) (show 0 ≤ z + z' by linarith)]
  linarith [mul_pos (sub_pos.2 hzz) h1]

theorem x_upper (h : 1 / 2 ≤ x - z) (hz : 0 ≤ z) (hx1 : x ≤ 1) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0) (hE : edgeE x z g ≤ 0)
    (hF : 0 ≤ faceF x z g (17 / 25)) : x ≤ 809 / 1000 := by
  by_contra! hx
  -- the wall `edge` gives an upper bound for `z`
  have h1 : z ≤ 131 / 100 * (1 - x) - (27 / 20 + 27 / 10 * (x - 809 / 1000)) * g := by
    by_contra! hc
    have h0 : 0 ≤ 131 / 100 * (1 - x) - (27 / 20 + 27 / 10 * (x - 809 / 1000)) * g := by
      nlinarith [mul_nonneg (show 0 ≤ 27 / 20 + 27 / 10 * (x - 809 / 1000) by linarith) (neg_nonneg.2 hg)]
    refine absurd ((edgeE_strictMono h0 hc (by linarith) hg0).trans_le hE) (not_lt.2 ?_)
    obtain ⟨u, rfl⟩ : ∃ u, x = 809 / 1000 + u := ⟨x - 809 / 1000, by ring⟩
    obtain ⟨v, rfl⟩ : ∃ v, g = -v := ⟨-g, by ring⟩
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    have hu1 : 0 ≤ 191 / 1000 - u := by linarith
    have k : 0 ≤ 5879 / 100000 + 231 / 100 * u - v * (27 / 20 + 27 / 10 * u) := by linarith
    unfold edgeE
    nlinarith [mul_nonneg hu hv, mul_nonneg hu hu1, mul_nonneg hv k, mul_nonneg (mul_nonneg hv hv) k, mul_nonneg (mul_nonneg hu hv) k,
      mul_nonneg (mul_nonneg hu hv) hu1, mul_nonneg (mul_nonneg hu hv) hu, mul_nonneg (mul_nonneg hu (mul_nonneg hv hv)) k, mul_nonneg hv hv]
  refine absurd (hF.trans (faceF_mono (x := x) hz h1 (by linarith) hx1 hg0 hg)) (not_le.2 ?_)
  obtain ⟨u, rfl⟩ : ∃ u, x = 809 / 1000 + u := ⟨x - 809 / 1000, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, g = -v := ⟨-g, by ring⟩
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hu1 : u ≤ 191 / 1000 := by linarith
  have hv1 : v ≤ 1 / 2 := by linarith
  simp only [faceF, faceA, faceB, faceC]
  nlinarith [mul_nonneg hu hv, mul_nonneg hu (sub_nonneg.2 hu1), mul_nonneg hv (sub_nonneg.2 hv1), mul_nonneg (mul_nonneg hu hv) (sub_nonneg.2 hv1),
    mul_nonneg (mul_nonneg hu hv) (sub_nonneg.2 hu1), mul_nonneg (mul_nonneg hv hv) (sub_nonneg.2 hv1), mul_nonneg (mul_nonneg hv (mul_nonneg hv hv)) (sub_nonneg.2 hv1),
    mul_nonneg (mul_nonneg hu (mul_nonneg hv hv)) (sub_nonneg.2 hv1), mul_nonneg (mul_nonneg hv hv) hu, mul_nonneg (mul_nonneg hu hu) hv]

/-! ## The bounds for `g` and `z` -/

theorem g_lower (h : 1 / 2 ≤ x - z) (hz : 0 ≤ z) (hx0 : 774 / 1000 ≤ x) (hx1 : x ≤ 809 / 1000) (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0)
    (hE : edgeE x z g ≤ 0) (hF : 0 ≤ faceF x z g (17 / 25)) : -349 / 10000 ≤ g := by
  by_contra! hc
  have h0 := hF.trans (faceF_mono (x := x) hz (show z ≤ x - 1 / 2 by linarith) (by linarith) (by linarith) hg0 hg)
  rw [faceF_half] at h0
  have y0 : -174924 / 1000000 ≤ x * (x - 1) := by nlinarith
  have y1 : x * (x - 1) ≤ -154519 / 1000000 := by nlinarith
  -- a first bound from the wall `half`
  have g1 : -41 / 1000 ≤ g := by
    by_contra! hc1
    generalize x * (x - 1) = y at *
    nlinarith [mul_nonneg (sub_nonneg.2 hg0) (sub_nonneg.2 hc1.le), mul_nonneg (sub_nonneg.2 y1) (sub_nonneg.2 hc1.le),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hg0) (sub_nonneg.2 hc1.le)) (sub_nonneg.2 y1), mul_nonneg (sub_nonneg.2 y1) (sub_nonneg.2 hg0)]
  rcases le_total x (8045 / 10000) with hx | hx
  · have y2 : x * (x - 1) ≤ -15727975 / 100000000 := by nlinarith
    generalize x * (x - 1) = y at *
    nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 hc.le), mul_nonneg (sub_nonneg.2 y2) (sub_nonneg.2 hc.le),
      mul_nonneg (sub_nonneg.2 y2) (sub_nonneg.2 g1), mul_nonneg (mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 hc.le)) (sub_nonneg.2 y2)]
  · have h1 : z ≤ 3046 / 10000 - 39 / 20 * (x - 8045 / 10000) - 71 / 50 * (g + 349 / 10000) := by
      by_contra! hc1
      refine absurd ((edgeE_strictMono (by linarith) hc1 (by linarith) hg0).trans_le hE) (not_lt.2 ?_)
      obtain ⟨u, rfl⟩ : ∃ u, x = 8045 / 10000 + u := ⟨x - 8045 / 10000, by ring⟩
      obtain ⟨v, rfl⟩ : ∃ v, g = -349 / 10000 - v := ⟨-349 / 10000 - g, by ring⟩
      have hu : 0 ≤ u := by linarith
      have hv : 0 ≤ v := by linarith
      have hu1 : 0 ≤ 45 / 10000 - u := by linarith
      have hv1 : 0 ≤ 61 / 10000 - v := by linarith
      unfold edgeE
      nlinarith [mul_nonneg hu hu1, mul_nonneg hv hv1, mul_nonneg hu hv, mul_nonneg hu hv1, mul_nonneg hv hu1, mul_nonneg (mul_nonneg hu hv) hu1,
        mul_nonneg (mul_nonneg hu hv) hv1, mul_nonneg (mul_nonneg hv hv) hv1]
    refine absurd (hF.trans (faceF_mono (x := x) hz h1 (by linarith) (by linarith) hg0 hg)) (not_le.2 ?_)
    obtain ⟨u, rfl⟩ : ∃ u, x = 8045 / 10000 + u := ⟨x - 8045 / 10000, by ring⟩
    obtain ⟨v, rfl⟩ : ∃ v, g = -349 / 10000 - v := ⟨-349 / 10000 - g, by ring⟩
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    have hu1 : 0 ≤ 45 / 10000 - u := by linarith
    have hv1 : 0 ≤ 61 / 10000 - v := by linarith
    simp only [faceF, faceA, faceB, faceC]
    nlinarith [mul_nonneg hu hu1, mul_nonneg hv hv1, mul_nonneg hu hv, mul_nonneg hu hv1, mul_nonneg hv hu1, mul_nonneg (mul_nonneg hu hv) hu1,
      mul_nonneg (mul_nonneg hu hv) hv1, mul_nonneg (mul_nonneg hv hv) hv1]

theorem z_lower (hz : 0 ≤ z) (hx0 : 774 / 1000 ≤ x) (hx1 : x ≤ 809 / 1000) (hg0 : -349 / 10000 ≤ g) (hg : g ≤ 0)
    (hF : 0 ≤ faceF x z g (17 / 25)) : 1 / 4 ≤ z := by
  by_contra! hc
  refine absurd (hF.trans (faceF_mono (x := x) hz hc.le (by linarith) (by linarith) (by linarith) hg)) (not_le.2 ?_)
  simp only [faceF, faceA, faceB, faceC]
  nlinarith [mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1), mul_nonneg (neg_nonneg.2 hg) (sub_nonneg.2 hx1), mul_nonneg (neg_nonneg.2 hg) (sub_nonneg.2 hx0),
    mul_nonneg (neg_nonneg.2 hg) (sub_nonneg.2 hg0), mul_nonneg (mul_nonneg (neg_nonneg.2 hg) (sub_nonneg.2 hx0)) (sub_nonneg.2 hx1),
    mul_nonneg (mul_nonneg (neg_nonneg.2 hg) (sub_nonneg.2 hx1)) (sub_nonneg.2 hg0)]

theorem z_upper (h : 1 / 2 ≤ x - z) (hx1 : x ≤ 809 / 1000) (hg0 : -349 / 10000 ≤ g) (hg : g ≤ 0) (hE : edgeE x z g ≤ 0) : z ≤ 305 / 1000 := by
  by_contra! hc
  refine absurd ((edgeE_strictMono (by norm_num) hc (by linarith) (by linarith)).trans_le hE) (not_lt.2 ?_)
  unfold edgeE
  nlinarith [mul_nonneg (show 0 ≤ x - 805 / 1000 by linarith) (sub_nonneg.2 hx1), mul_nonneg (neg_nonneg.2 hg) (show 0 ≤ x - 805 / 1000 by linarith),
    mul_nonneg (sub_nonneg.2 hg0) (show 0 ≤ x - 805 / 1000 by linarith),
    mul_nonneg (mul_nonneg (neg_nonneg.2 hg) (show 0 ≤ x - 805 / 1000 by linarith)) (sub_nonneg.2 hx1)]

/-! ## The box -/

/-- The bounds in terms of the cosine `g`. -/
theorem bounds (hg0 : -1 / 2 ≤ g) (hg : g ≤ 0) (hz : 0 ≤ z) (hx1 : x ≤ 1) (H : SeptopertWalls x z g) :
    (774 / 1000 ≤ x ∧ x ≤ 809 / 1000) ∧ (1 / 4 ≤ z ∧ z ≤ 305 / 1000) ∧ -349 / 10000 ≤ g := by
  have hF := face_iff H _ (faceT_pos H.half hz hg0 hg)
  have x0 := x_lower H.half hz hg0 hg hF
  have x1 := x_upper H.half hz hx1 hg0 hg H.edge hF
  have g0 := g_lower H.half hz x0 x1 hg0 hg H.edge hF
  exact ⟨⟨x0, x1⟩, ⟨z_lower hz x0 x1 g0 hg hF, z_upper H.half x1 g0 hg H.edge⟩, g0⟩

theorem m_upper {m : ℝ} (h2 : m ≤ 2) (h : -349 / 10000 ≤ septopertCos m) : m ≤ 54 / 100 := by
  by_contra! hc
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ m ^ 2 + 2 by positivity)
  rw [cos_mul] at h1
  nlinarith [mul_nonneg (sub_nonneg.2 hc.le) (sub_nonneg.2 h2)]

theorem mem_box {x z m : ℝ} (hc : (x, z, m) ∈ septopertRegion) :
    (0.774 ≤ x ∧ x ≤ 0.809) ∧ (0.25 ≤ z ∧ z ≤ 0.305) ∧ (0.5 ≤ m ∧ m ≤ 0.54) := by
  obtain ⟨⟨h1, h2⟩, hz, hx, H⟩ := hc
  dsimp only at h1 h2 hz hx H
  obtain ⟨⟨x0, x1⟩, ⟨z0, z1⟩, g0⟩ := bounds (by linarith [cos_ge m]) (cos_nonpos h1) hz hx H
  have m1 := m_upper h2 g0
  norm_num at *
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem _root_.MinimalityExtra.septopertRegionIsSmall : SeptopertRegionIsSmall := by
  refine ⟨isCompact_region, fun ⟨x, z, m⟩ hc => mem_box hc, fun a p q H hL => ?_⟩
  obtain ⟨⟨x, z, m⟩, hc, s, g, hs, h⟩ := symmetricNopertsLieInRegion a p q H hL
  obtain ⟨hx, hz, hm⟩ := mem_box hc
  exact ⟨x, z, m, hx, hz, hm, s, g, hs, h⟩

end RegionBox
