module

public import Minimality.Cell2E9
public import Minimality.RimFromSigns
public import Minimality.Tilt
public import Minimality.E1Endpoint
public import Minimality.Type24HoleAtlas
public import Minimality.Type24A1Tie
public import Minimality.Cell2Corner

@[expose] public section

/-!
# K1 switch (Astra A7 sec. 1): the strict K1 corner `<N_0345, b'> < 0` gives `LexAny`

View in the plane of the quad `0345`: `W0 = c (x5 - x0) - f (x4 - x0)` (parallel to `012`), tilted by
`δ (x5 - x0)`.  At `w = W0 + δ (x5 - x0)` (small `δ > 0`) the facet signs are `025, 235 > 0`, `0345 = 0`, all
others `< 0`.  The two cells across the quad have the 4-rims `0-2-3-4` (`0345` up) and `0-2-3-5` (`0345` down).
If both rims were crowns at `w`, the quad decomposition `z3 - z0 = s (z4 - z0) + t (z5 - z0)` (`s, t > 0`,
`s + t > 1`) would force `z3 = z0`; and `z3 ≠ z0` holds for small `δ` (else `x3 = x0`).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC

namespace Minimality.K1Switch

variable {x : Fin 7 → ℝ³}

/-- Two crowns on the rims `0-2-3-4` and `0-2-3-5` contradict the quad decomposition when `z3 ≠ z0`. -/
private theorem two_crowns_false {z0 z2 z3 z4 z5 s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hq : z3 - z0 = s * (z4 - z0) + t * (z5 - z0)) (hv : z3 ≠ z0)
    (h4 : (z2 ≤ z0 ∧ z2 ≤ z3 ∧ z4 ≤ z0 ∧ z4 ≤ z3) ∨ (z0 ≤ z2 ∧ z0 ≤ z4 ∧ z3 ≤ z2 ∧ z3 ≤ z4))
    (h5 : (z2 ≤ z0 ∧ z2 ≤ z3 ∧ z5 ≤ z0 ∧ z5 ≤ z3) ∨ (z0 ≤ z2 ∧ z0 ≤ z5 ∧ z3 ≤ z2 ∧ z3 ≤ z5)) :
    False := by
  rcases lt_or_gt_of_ne hv with hv | hv
  · rcases h4 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases h5 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
    · nlinarith only [mul_le_mul_of_nonneg_left (show z4 - z0 ≤ z3 - z0 by linarith) hs.le, mul_le_mul_of_nonneg_left (show z5 - z0 ≤ z3 - z0 by linarith) ht.le, a4, hq, hs, b4, ht, hst, hv]
    · linarith
    · linarith
    · linarith only [mul_nonneg hs.le (show 0 ≤ z4 - z0 by linarith), mul_nonneg ht.le (show 0 ≤ z5 - z0 by linarith), a2, hq, hv, hs, ht, b2]
  · rcases h4 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases h5 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
    · linarith only [mul_nonneg hs.le (show 0 ≤ z0 - z4 by linarith), mul_nonneg ht.le (show 0 ≤ z0 - z5 by linarith), a3, hq, hv, hs, ht, b3]
    · linarith
    · linarith
    · nlinarith only [mul_le_mul_of_nonneg_left (show z3 - z0 ≤ z4 - z0 by linarith) hs.le, mul_le_mul_of_nonneg_left (show z3 - z0 ≤ z5 - z0 by linarith) ht.le, a4, hq, hs, b4, ht, hst, hv]

/-- An open cell next to a view `w` with the prescribed weak/strict signs (tilt by `ε d`). -/
theorem exists_cellAt_tilt (F : S0xFac 9 s0x_S24 x) (U Dn : Finset (Fin 9)) (w d : ℝ³)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, w⟫ ∨ (⟪F.N t, w⟫ = 0 ∧ 0 < ⟪F.N t, d⟫))
    (hD : ∀ t ∈ Dn, 0 < -⟪F.N t, w⟫ ∨ (-⟪F.N t, w⟫ = 0 ∧ 0 < -⟪F.N t, d⟫)) :
    ∃ a, CellAt F U Dn a := by
  have e : ∀ t (ε : ℝ), ⟪F.N t, w + ε • d⟫ = ⟪F.N t, w⟫ + ε * ⟪F.N t, d⟫ := fun t ε => by
    rw [inner_add_right, real_inner_smul_right]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn (w + ε • d) := by
    refine (Filter.eventually_all_finset U |>.2 fun t ht => ?_).and
      (Filter.eventually_all_finset Dn |>.2 fun t ht => ?_)
    · exact (eventually_pos_affine (hU t ht)).mono fun ε hε => by rw [e]; exact hε
    · exact (eventually_pos_affine (hD t ht)).mono fun ε hε => by
        rw [e]; have h := hε; simp only [mul_neg] at h; linarith
  obtain ⟨ε, hε⟩ := hev.exists
  exact ⟨_, hε⟩

/-- the 4-rim `0-2-3-5` (up facets `025, 235`) -/
def c0235 : ZMod 4 → Fin 7 := ![0, 2, 3, 5]
private theorem cyc0235 : S0xCycUD s0x_S24 c0235 {2, 6} {0, 1, 3, 4, 5, 7, 8} := by decide
private theorem c0235_inj : Function.Injective c0235 := by decide

private theorem n3_x01 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
  rw [← F.hN, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

/-- **Two-rim switch at a quad-plane view.**  Facet signs `025, 235 > 0`, `0345 = 0`, the other six `< 0`, and
`z3 ≠ z0` at `w`: one of the rims `0-2-3-4`, `0-2-3-5` is robustly unimodal, so `LexAny`. -/
theorem switch_core (F : S0xFac 9 s0x_S24 x) {w : ℝ³}
    (h0 : ⟪F.N 0, w⟫ < 0) (h1 : ⟪F.N 1, w⟫ < 0) (h2 : 0 < ⟪F.N 2, w⟫) (h3 : ⟪F.N 3, w⟫ = 0)
    (h4 : ⟪F.N 4, w⟫ < 0) (h5 : ⟪F.N 5, w⟫ < 0) (h6 : 0 < ⟪F.N 6, w⟫) (h7 : ⟪F.N 7, w⟫ < 0)
    (h8 : ⟪F.N 8, w⟫ < 0) (hv : ⟪x 3, w⟫ ≠ ⟪x 0, w⟫) : Gen.LexAny F := by
  by_contra hL
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hq : ⟪x 3, w⟫ - ⟪x 0, w⟫ = s * (⟪x 4, w⟫ - ⟪x 0, w⟫) + t * (⟪x 5, w⟫ - ⟪x 0, w⟫) := by
    rw [← inner_sub_left, hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_left, inner_sub_left]
  have n3p := n3_x01 F
  have c4 : (⟪x 2, w⟫ ≤ ⟪x 0, w⟫ ∧ ⟪x 2, w⟫ ≤ ⟪x 3, w⟫ ∧ ⟪x 4, w⟫ ≤ ⟪x 0, w⟫ ∧ ⟪x 4, w⟫ ≤ ⟪x 3, w⟫) ∨
      (⟪x 0, w⟫ ≤ ⟪x 2, w⟫ ∧ ⟪x 0, w⟫ ≤ ⟪x 4, w⟫ ∧ ⟪x 3, w⟫ ≤ ⟪x 2, w⟫ ∧ ⟪x 3, w⟫ ≤ ⟪x 4, w⟫) := by
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨a, ha⟩ := exists_cellAt_tilt F Cell0234.U0234 Cell0234.Dn0234 w (x 0 - x 1) (fun t ht => by
        have : t = 2 ∨ t = 3 ∨ t = 6 := by revert ht; revert t; decide
        rcases this with rfl | rfl | rfl
        · exact Or.inl h2
        · exact Or.inr ⟨h3, n3p⟩
        · exact Or.inl h6) (fun t ht => by
        have : t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith only [h0, h1, h4, h5, h7, h8]))
    have hle : CellLe F Cell0234.U0234 Cell0234.Dn0234 w := by
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have : t = 2 ∨ t = 3 ∨ t = 6 := by revert ht; revert t; decide
        rcases this with rfl | rfl | rfl <;> linarith only [h2, h3, h6]
      · have : t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h0, h1, h4, h5, h7, h8]
    have hR : RobUni (fun i => ⟪x (Cell0234.c0234 i), w⟫) :=
      E1Endpoint.robUni_four_of_pairs (by simpa [Cell0234.c0234] using hcon.1)
        (by simpa [Cell0234.c0234] using hcon.2)
    exact hL (Atlas.closedCell_lexAny (by norm_num) F C2E9.c0234_inj Cell0234.cyc0234 ha hle hR)
  have c5 : (⟪x 2, w⟫ ≤ ⟪x 0, w⟫ ∧ ⟪x 2, w⟫ ≤ ⟪x 3, w⟫ ∧ ⟪x 5, w⟫ ≤ ⟪x 0, w⟫ ∧ ⟪x 5, w⟫ ≤ ⟪x 3, w⟫) ∨
      (⟪x 0, w⟫ ≤ ⟪x 2, w⟫ ∧ ⟪x 0, w⟫ ≤ ⟪x 5, w⟫ ∧ ⟪x 3, w⟫ ≤ ⟪x 2, w⟫ ∧ ⟪x 3, w⟫ ≤ ⟪x 5, w⟫) := by
    by_contra hcon
    simp only [not_or] at hcon
    have n3m : 0 < -⟪F.N 3, x 1 - x 0⟫ := by
      rw [← F.hN, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
    obtain ⟨a, ha⟩ := exists_cellAt_tilt F {2, 6} {0, 1, 3, 4, 5, 7, 8} w (x 1 - x 0) (fun t ht => by
        have : t = 2 ∨ t = 6 := by revert ht; revert t; decide
        rcases this with rfl | rfl
        · exact Or.inl h2
        · exact Or.inl h6) (fun t ht => by
        have : t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by rw [h3]; simp, n3m⟩
        all_goals exact Or.inl (by linarith only [h4, h5, h7, h8]))
    have hle : CellLe F {2, 6} {0, 1, 3, 4, 5, 7, 8} w := by
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have : t = 2 ∨ t = 6 := by revert ht; revert t; decide
        rcases this with rfl | rfl <;> linarith
      · have : t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h0, h1, h3, h4, h5, h7, h8]
    have hR : RobUni (fun i => ⟪x (c0235 i), w⟫) :=
      E1Endpoint.robUni_four_of_pairs (by simpa [c0235] using hcon.1)
        (by simpa [c0235] using hcon.2)
    exact hL (Atlas.closedCell_lexAny (by norm_num) F c0235_inj cyc0235 ha hle hR)
  exact two_crowns_false hs ht hst hq hv c4 c5

/-! ### The quad-plane view `W0` and its facet signs -/

/-- `W0 = c (x5 - x0) - f (x4 - x0)`: in the quad plane, parallel to facet `012`. -/
noncomputable def W0 (x : Fin 7 → ℝ³) : ℝ³ := oblX6 x 4 • (x 5 - x 0) - oblX6 x 5 • (x 4 - x 0)

theorem inner_W0 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, W0 x⟫ = oblX6 x 4 * (F.f t (x 5) - F.f t (x 0)) - oblX6 x 5 * (F.f t (x 4) - F.f t (x 0)) := by
  rw [W0, inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← F.hN, ← F.hN]

/-- `W0` in frame coordinates: `(K, D, 0)` with `K = c (d - 1) - f (a - 1)`, `D = c e - b f`. -/
theorem inner_W0_cap (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, W0 x⟫ = (oblX6 x 4 * (oblX0 x 5 - 1) - oblX6 x 5 * (oblX0 x 4 - 1)) * (F.f t (x 0) - F.f t (x 1)) +
      (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) * (F.f t (x 2) - F.f t (x 1)) := by
  rw [inner_W0]
  linear_combination oblX6 x 4 * T24.M4.fac_eval F t 5 - oblX6 x 5 * T24.M4.fac_eval F t 4

/-- the facet-`0345` relation `α K = -D β` (`α = -f3(x1)`, `β = f3(x2) - f3(x1)`). -/
theorem key3 (F : S0xFac 9 s0x_S24 x) :
    (-F.f 3 (x 1)) * (oblX6 x 4 * (oblX0 x 5 - 1) - oblX6 x 5 * (oblX0 x 4 - 1)) =
      -(oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) * (F.f 3 (x 2) - F.f 3 (x 1)) := by
  have h := inner_W0_cap F 3
  rw [inner_W0, F.zero 3 0 (by decide), F.zero 3 4 (by decide), F.zero 3 5 (by decide)] at h
  linear_combination -h

theorem k3_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, C2E9.bE9 x⟫ = -F.f 3 (x 1) + omega3 x * (F.f 3 (x 2) - F.f 3 (x 1)) := by
  rw [C2E9.bE9, Belt.inner_cap, F.zero 3 0 (by decide)]; ring

private theorem alg_K_pos {α β K D ω : ℝ} (hα : 0 < α) (hD : 0 < D) (hω : 0 < ω) (hk : α + ω * β < 0)
    (key : α * K = -D * β) : 0 < K := by
  have hβ : β < 0 := by
    by_contra h; push Not at h; linarith only [mul_nonneg hω.le h, hα, hk, hω, h]
  by_contra h; push Not at h
  linarith only [mul_nonpos_of_nonneg_of_nonpos hα.le h, mul_pos hD (neg_pos.2 hβ), key, hα, h, hD,
    hβ]

theorem alg_K7_pos {α β K D ω : ℝ} (hα : 0 < α) (hD : 0 < D) (hk : α + ω * β < 0)
    (key : α * K = -D * β) : 0 < K * ω - D := by
  have e : α * (K * ω - D) = -D * (α + ω * β) := by linear_combination ω * key
  have : 0 < α * (K * ω - D) := by rw [e]; linarith only [mul_pos hD (neg_pos.2 hk), hD, hk]
  by_contra h; push Not at h
  linarith only [mul_nonpos_of_nonneg_of_nonpos hα.le h, this, hα, h]

/-- `r = s c + t f` from the coordinate facet `012`. -/
theorem r_decomp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  have h := congrArg (fun v => ⟪F.N 0, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right, ← F.hN] at h
  have e3 := T24.M4.fac_eval F 0 3
  have e4 := T24.M4.fac_eval F 0 4
  have e5 := T24.M4.fac_eval F 0 5
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e3 e4 e5
  rw [F.zero 0 0 (by decide)] at h
  have n6 := F.neg 0 6 (by decide)
  have : (oblX6 x 3 - (s * oblX6 x 4 + t * oblX6 x 5)) * F.f 0 (x 6) = 0 := by
    linear_combination h - e3 + s * e4 + t * e5
  rcases mul_eq_zero.1 this with h' | h'
  · linarith only [h']
  · linarith

/-- **K1 switch (Astra A7 sec. 1).**  `ω3 > 0`, the strict K1 corner `<N_0345, b'> < 0`, `f ≤ r` (NoCell row)
and `c < r`: `LexAny`. -/
theorem k1_switch (F : S0xFac 9 s0x_S24 x) (hω : 0 < omega3 x) (hk : ⟪F.N 3, C2E9.bE9 x⟫ < 0)
    (hfr : oblX6 x 5 ≤ oblX6 x 3) (hcr : oblX6 x 4 < oblX6 x 3) : Gen.LexAny F := by
  have T := T24.M4.type24OfFac F
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hD := T24.A1.D45_pos F
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hr := r_decomp F hdec
  -- facet values of `x3 - x0` through the decomposition
  have dq : ∀ u : Fin 9, F.f u (x 3) - F.f u (x 0) =
      s * (F.f u (x 4) - F.f u (x 0)) + t * (F.f u (x 5) - F.f u (x 0)) := fun u => by
    rw [F.hN, F.hN, F.hN, hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hα : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have hk' : -F.f 3 (x 1) + omega3 x * (F.f 3 (x 2) - F.f 3 (x 1)) < 0 := by rw [← k3_eq F]; exact hk
  have hK := alg_K_pos hα hD hω hk' (key3 F)
  have hK7 := alg_K7_pos hα hD hk' (key3 F)
  -- signs at W0
  have s0 : ⟪F.N 0, W0 x⟫ = 0 := by
    rw [inner_W0_cap, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]; ring
  have s1 : ⟪F.N 1, W0 x⟫ < 0 := by
    rw [inner_W0_cap, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]
    linarith only [mul_pos hD (neg_pos.2 (F.neg 1 2 (by decide))), hD]
  have s2 : 0 < ⟪F.N 2, W0 x⟫ := by
    rw [inner_W0, F.zero 2 0 (by decide), F.zero 2 5 (by decide)]
    linarith only [mul_pos hf (neg_pos.2 (F.neg 2 4 (by decide))), hf]
  have s3 : ⟪F.N 3, W0 x⟫ = 0 := by
    rw [inner_W0, F.zero 3 0 (by decide), F.zero 3 4 (by decide), F.zero 3 5 (by decide)]; ring
  have s4 : ⟪F.N 4, W0 x⟫ < 0 := by
    rw [inner_W0, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]
    linarith only [mul_pos hc (neg_pos.2 (F.neg 4 5 (by decide))), hc]
  have s5 : ⟪F.N 5, W0 x⟫ < 0 := by
    rw [inner_W0_cap, F.zero 5 1 (by decide), F.zero 5 2 (by decide)]
    linarith only [mul_pos hK (neg_pos.2 (F.neg 5 0 (by decide))), hK]
  have s6 : 0 ≤ ⟪F.N 6, W0 x⟫ := by
    have d6 := dq 6
    rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at d6
    have e : s * ⟪F.N 6, W0 x⟫ = F.f 6 (x 0) * (oblX6 x 5 - oblX6 x 3) := by
      rw [inner_W0, F.zero 6 5 (by decide), hr]; linear_combination oblX6 x 5 * d6
    have n0 := F.neg 6 0 (by decide)
    by_contra h; push Not at h
    linarith only [mul_nonneg (neg_pos.2 n0).le (sub_nonneg.2 hfr), mul_pos hs (neg_pos.2 h), e,
      n0, hfr, hs, h]
  have s7 : ⟪F.N 7, W0 x⟫ < 0 := by
    have e : ⟪F.N 7, W0 x⟫ = F.f 7 (x 1) *
        ((oblX6 x 4 * (oblX0 x 5 - 1) - oblX6 x 5 * (oblX0 x 4 - 1)) * omega3 x -
          (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5)) := by
      rw [inner_W0_cap, F.zero 7 2 (by decide), Belt.f7_rel F]; ring
    rw [e]; exact mul_neg_of_neg_of_pos (F.neg 7 1 (by decide)) hK7
  have s8 : ⟪F.N 8, W0 x⟫ < 0 := by
    have d8 := dq 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at d8
    have e : t * ⟪F.N 8, W0 x⟫ = F.f 8 (x 0) * (oblX6 x 3 - oblX6 x 4) := by
      rw [inner_W0, F.zero 8 4 (by decide), hr]; linear_combination (-oblX6 x 4) * d8
    have n0 := F.neg 8 0 (by decide)
    by_contra h; push Not at h
    linarith only [mul_pos (neg_pos.2 n0) (sub_pos.2 hcr), mul_nonneg ht.le h, e, n0, hcr, ht, h]
  -- the tilt `x5 - x0`
  have q : ∀ u : Fin 9, ⟪F.N u, x 5 - x 0⟫ = F.f u (x 5) - F.f u (x 0) := fun u => (F.hN u _ _).symm
  have ew : ∀ u : Fin 9, ∀ δ : ℝ, ⟪F.N u, W0 x + δ • (x 5 - x 0)⟫ =
      ⟪F.N u, W0 x⟫ + (F.f u (x 5) - F.f u (x 0)) * δ := fun u δ => by
    rw [inner_add_right, real_inner_smul_right, q]; ring
  -- `z3 ≠ z0` for small δ
  have hAB : ⟪x 3 - x 0, W0 x⟫ ≠ 0 ∨ ⟪x 3 - x 0, x 5 - x 0⟫ ≠ 0 := by
    by_contra hcon; push Not at hcon
    have hP : oblX6 x 5 • (x 4 - x 0) = oblX6 x 4 • (x 5 - x 0) - W0 x := by rw [W0]; abel
    have h4 : oblX6 x 5 * ⟪x 3 - x 0, x 4 - x 0⟫ = 0 := by
      rw [← real_inner_smul_right, hP, inner_sub_right, real_inner_smul_right, hcon.1, hcon.2]; ring
    have h4' : ⟪x 3 - x 0, x 4 - x 0⟫ = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · linarith
      · exact h
    have hz : ⟪x 3 - x 0, x 3 - x 0⟫ = 0 := by
      rw [show ⟪x 3 - x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, s • (x 4 - x 0) + t • (x 5 - x 0)⟫ by rw [← hdec],
        inner_add_right, real_inner_smul_right, real_inner_smul_right, h4', hcon.2]; ring
    have h30 : x 3 - x 0 = 0 := inner_self_eq_zero.1 hz
    have := F.neg 2 3 (by decide)
    rw [show x 3 = x 0 from sub_eq_zero.1 h30, F.zero 2 0 (by decide)] at this
    exact lt_irrefl _ this
  have hvev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ⟪x 3, W0 x + δ • (x 5 - x 0)⟫ ≠ ⟪x 0, W0 x + δ • (x 5 - x 0)⟫ := by
    have e : ∀ δ : ℝ, ⟪x 3, W0 x + δ • (x 5 - x 0)⟫ - ⟪x 0, W0 x + δ • (x 5 - x 0)⟫ =
        ⟪x 3 - x 0, W0 x⟫ + ⟪x 3 - x 0, x 5 - x 0⟫ * δ := fun δ => by
      rw [← inner_sub_left, inner_add_right, real_inner_smul_right]; ring
    rcases hAB with hA | hB
    · rcases lt_or_gt_of_ne hA with hA | hA
      · exact (Belt.ev_neg _ ⟪x 3 - x 0, x 5 - x 0⟫ hA).mono fun δ hδ h => by
          have := e δ; rw [h, sub_self] at this; linarith
      · exact (Belt.ev_pos _ ⟪x 3 - x 0, x 5 - x 0⟫ hA).mono fun δ hδ h => by
          have := e δ; rw [h, sub_self] at this; linarith
    · by_cases hA : ⟪x 3 - x 0, W0 x⟫ = 0
      · exact Belt.ev_gt0.mono fun δ hδ h => by
          have := e δ; rw [h, sub_self, hA, zero_add] at this
          exact hB (by rcases mul_eq_zero.1 this.symm with h' | h'
                       · exact h'
                       · exact absurd h' hδ.ne')
      · rcases lt_or_gt_of_ne hA with hA | hA
        · exact (Belt.ev_neg _ ⟪x 3 - x 0, x 5 - x 0⟫ hA).mono fun δ hδ h => by
            have := e δ; rw [h, sub_self] at this; linarith
        · exact (Belt.ev_pos _ ⟪x 3 - x 0, x 5 - x 0⟫ hA).mono fun δ hδ h => by
            have := e δ; rw [h, sub_self] at this; linarith
  obtain ⟨δ, e1, e2, e4, e5, e7, e8, ev, hδ⟩ :=
    ((Belt.ev_neg _ (F.f 1 (x 5) - F.f 1 (x 0)) s1).and
      ((Belt.ev_pos _ (F.f 2 (x 5) - F.f 2 (x 0)) s2).and
      ((Belt.ev_neg _ (F.f 4 (x 5) - F.f 4 (x 0)) s4).and
      ((Belt.ev_neg _ (F.f 5 (x 5) - F.f 5 (x 0)) s5).and
      ((Belt.ev_neg _ (F.f 7 (x 5) - F.f 7 (x 0)) s7).and
      ((Belt.ev_neg _ (F.f 8 (x 5) - F.f 8 (x 0)) s8).and
      (hvev.and Belt.ev_gt0))))))).exists
  refine switch_core F (w := W0 x + δ • (x 5 - x 0)) ?_ (by rw [ew]; exact e1) (by rw [ew]; exact e2) ?_
    (by rw [ew]; exact e4) (by rw [ew]; exact e5) ?_ (by rw [ew]; exact e7) (by rw [ew]; exact e8) ev
  · rw [ew, s0, F.zero 0 0 (by decide)]
    linarith only [mul_pos (neg_pos.2 (F.neg 0 5 (by decide))) hδ, hδ]
  · rw [ew, s3, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
  · rw [ew, F.zero 6 5 (by decide)]
    linarith only [mul_pos (neg_pos.2 (F.neg 6 0 (by decide))) hδ, s6, hδ]

/-- Cell-2 form (`r > 1` gives `ω3 > 0`). -/
private theorem k1_switch_r (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ < 0)
    (hfr : oblX6 x 5 ≤ oblX6 x 3) (hcr : oblX6 x 4 < oblX6 x 3) : Gen.LexAny F :=
  k1_switch F (C2E9.omega3_pos_of_r F hr) hk hfr hcr

/-- `HoleLeaf` form: the strict K1 corner is empty in Cell 2 under `f ≤ r`, `c < r`. -/
theorem k1_switch_hl (F : S0xFac 9 s0x_S24 x) (h : HoleLeaf x F) (hr : 1 < oblX6 x 3)
    (hk : ⟪F.N 3, C2E9.bE9 x⟫ < 0) (hfr : oblX6 x 5 ≤ oblX6 x 3) (hcr : oblX6 x 4 < oblX6 x 3) : False :=
  h.2.2.2.1 (k1_switch_r F hr hk hfr hcr)

/-! ### A7 sec. 2: crown (B) at `b'` with `z0 <= z1` and `c > r` (the K3 argument) -/

/-- algebraic core: `z3 - z4 = (p - a) z0 + (q - b) z2 + (r - c) z6 > 0`. -/
private theorem core_B_z0 {p q r a b c o z0 z2 z6 : ℝ} (ho : 0 < o) (hop : o * p = q + r - 1)
    (h236 : 0 < 1 + a * o - b - c) (hbq : b ≤ q) (hcr : r < c) (hz0 : z0 ≤ 0) (hpd : 0 < z0 + o * z2)
    (hz6 : z6 ≤ 0) (hcase : z0 < 0 ∨ b < q ∨ z6 < 0) :
    a * z0 + b * z2 + c * z6 < p * z0 + q * z2 + r * z6 := by
  have e : o * ((p * z0 + q * z2 + r * z6) - (a * z0 + b * z2 + c * z6)) =
      (-z0) * (1 + a * o - b - c) + (-z0) * (c - r) + (q - b) * (z0 + o * z2) + o * (c - r) * (-z6) := by
    linear_combination z0 * hop
  have t1 := mul_nonneg (neg_nonneg.2 hz0) h236.le
  have t2 := mul_nonneg (neg_nonneg.2 hz0) (sub_pos.2 hcr).le
  have t3 := mul_nonneg (sub_nonneg.2 hbq) hpd.le
  have t4 := mul_nonneg (mul_pos ho (sub_pos.2 hcr)).le (neg_nonneg.2 hz6)
  have hpos : 0 < o * ((p * z0 + q * z2 + r * z6) - (a * z0 + b * z2 + c * z6)) := by
    rw [e]
    rcases hcase with h | h | h
    · linarith only [mul_pos (neg_pos.2 h) h236, t2, t3, t4, h, h236]
    · linarith only [mul_pos (sub_pos.2 h) hpd, t1, t2, t4, h, hpd]
    · linarith only [mul_pos (mul_pos ho (sub_pos.2 hcr)) (neg_pos.2 h), t1, t2, t3, ho, hcr, h]
  by_contra hn; push Not at hn
  linarith only [mul_nonpos_of_nonneg_of_nonpos ho.le (sub_nonpos.2 hn), hpos, ho, hn]

/-- **Crown (B) at `b'` with `z0 <= z1`, `c > r` (A7 sec. 2).**  `ω3 > 0`, `b <= q` (NoCell), `c > r`,
`z6 <= z1` (OB1), `z0 <= z1`, and one of `z0 < z1`, `b < q`, `z6 < z1`: `z4 < z3`, so no crown (B). -/
theorem z4_lt_z3_of_z0_nonpos (F : S0xFac 9 s0x_S24 x) (hω : 0 < omega3 x)
    (hbq : oblX2 x 4 ≤ oblX2 x 3) (hcr : oblX6 x 3 < oblX6 x 4)
    (hz0 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 1, C2E9.bE9 x⟫) (hz6 : ⟪x 6, C2E9.bE9 x⟫ ≤ ⟪x 1, C2E9.bE9 x⟫)
    (hcase : ⟪x 0, C2E9.bE9 x⟫ < ⟪x 1, C2E9.bE9 x⟫ ∨ oblX2 x 4 < oblX2 x 3 ∨
      ⟪x 6, C2E9.bE9 x⟫ < ⟪x 1, C2E9.bE9 x⟫) :
    ⟪x 4, C2E9.bE9 x⟫ < ⟪x 3, C2E9.bE9 x⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hop : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by unfold omega3; field_simp
  have h236 : 0 < 1 + oblX0 x 4 * omega3 x - oblX2 x 4 - oblX6 x 4 := by
    have ev := T24.M4.fac_eval F 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev
    have r7 := Belt.f7_rel F
    have n4 := F.neg 7 4 (by decide)
    have n1 := F.neg 7 1 (by decide)
    have e : F.f 7 (x 4) = F.f 7 (x 1) * (1 + oblX0 x 4 * omega3 x - oblX2 x 4 - oblX6 x 4) := by
      linear_combination ev + oblX0 x 4 * r7
    by_contra hn; push Not at hn
    linarith only [mul_nonneg_of_nonpos_of_nonpos n1.le hn, n4, e, n1, hn]
  have hpd : 0 < (⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫) + omega3 x * (⟪x 2, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫) := by
    rw [C2E9.bE9_z0, C2E9.bE9_z2]
    have hg := C2E9.c2_G00_pos F
    have hC := C2E9.c2_gram_pos F
    have e : C2E9.cG00 x * (C2E9.cG00 x - omega3 x * C2E9.ch01 x + omega3 x * (omega3 x * C2E9.cG11 x - C2E9.ch01 x)) =
        (C2E9.cG00 x - omega3 x * C2E9.ch01 x) ^ 2 + omega3 x ^ 2 * (C2E9.cG00 x * C2E9.cG11 x - C2E9.ch01 x ^ 2) := by
      ring
    have : 0 < C2E9.cG00 x * (C2E9.cG00 x - omega3 x * C2E9.ch01 x + omega3 x * (omega3 x * C2E9.cG11 x - C2E9.ch01 x)) := by
      rw [e]; linarith only [sq_nonneg (C2E9.cG00 x - omega3 x * C2E9.ch01 x), mul_pos (pow_pos hω 2) hC, hω, hC]
    by_contra hn; push Not at hn
    linarith only [mul_nonpos_of_nonneg_of_nonpos hg.le hn, this, hg, hn]
  have d3 := C2E9.depth_rel F (C2E9.bE9 x) 3
  have d4 := C2E9.depth_rel F (C2E9.bE9 x) 4
  have key := core_B_z0 (p := oblX0 x 3) (q := oblX2 x 3) (r := oblX6 x 3) (a := oblX0 x 4) (b := oblX2 x 4)
    (c := oblX6 x 4) hω hop h236 hbq hcr (sub_nonpos.2 hz0) hpd (sub_nonpos.2 hz6)
    (by rcases hcase with h | h | h
        · exact Or.inl (sub_neg.2 h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (sub_neg.2 h)))
  linarith

end Minimality.K1Switch
