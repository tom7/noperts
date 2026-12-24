module

public import Minimality.OffBandDepths
public import Minimality.FaceCircle
public import Minimality.LeafB24b

@[expose] public section

/-!
# The off-band ties `z2 = z6` (T1) and `sigma542 = 0` (T2)

* `hasInwardMotion_view36_tie32`: at view `u₀ = x 6 - x 3` with `z5, z0, z4 < z6 = z2`, a parallel pair
  `(3, 2)` of the rim `0 4 6 2 5` along the tilts `c (x 4 - x 3) + (x 2 - x 3)` (`c > 0`) gives
  an inward motion: the tilt with `c = l μ` (`l ∈ {1, 2}`, `μ` small) puts `u₀ + ε d` in the open cell
  `ULink3 / DLink3` (facets 7, 8 back), breaks the tie (`⟪x 2 - x 6, d⟫ > 0`) and keeps the torque
  nonzero.  (One may also use `b₁ = x 2 - x 6`; `x 2 - x 3 = b₁ + u₀` gives the same views.)
* T1: `offBandTie26_proof : OffBandDepths.OffBandTie26` (ALL of `z2 = z6`, not only the low part).
* T2 (`sigma542 = 0`): both parallel pairs `(1, 3)`, `(3, 2)` are degenerate at `u₀` (vertex 5,
  resp. 4, is level with the corner: `x 6 - x 4`, `x 2 - x 5`, `u₀` are all parallel to facet 8).
  The tilt restores both iff `K < 0` where `t K = (1 - b) (s + t - 1)`, `b` = the `x 5` coefficient
  of `x 2 - x 0`, i.e. iff `F.f 4 (x 2) < F.f 4 (x 5)` (`x 2` deeper behind facet `046` than `x 5`).
  That half closes (`offBandETie_hi`); the rest is the named Prop `OffBandETieLow`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandTies

open scoped RealInnerProductSpace Topology Matrix
open Filter Finset Minimality Minimality.RimCell Minimality.T24 Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.OffBandWlog
  Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner Minimality.Frame Minimality.H21
  Minimality.T24.Stmt Minimality.TailWire Minimality.T24.ChamberAssembly Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.TailMirror Minimality.OpenSeven Minimality.T24.M4
  Minimality.TailEVT Minimality.OffBandView36 Minimality.OffBandShape Minimality.OffBandDepths

/-! ### Real helpers -/

private theorem det3_tilt574 (E V u w v : ℝ³) (c ε : ℝ) :
    Minimality.det3 E V (u + ε • (c • w + v)) =
      Minimality.det3 E V u + ε * (c * Minimality.det3 E V w + Minimality.det3 E V v) := by
  simp only [Minimality.det3, inner_add_right, real_inner_smul_right]

private theorem ev_prod_neg {A A' B B' : ℝ} (h : A * B < 0 ∨ (A = 0 ∧ A' * B < 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (A + ε * A') * (B + ε * B') < 0 := by
  rcases h with h | ⟨hA, h⟩
  · have hc : Continuous fun ε : ℝ => (A + ε * A') * (B + ε * B') := by fun_prop
    exact (hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds (by simpa using h))).filter_mono
      nhdsWithin_le_nhds
  · have hc : Continuous fun ε : ℝ => A' * B + ε * (A' * B') := by fun_prop
    have h2 := (hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds (by simpa using h))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [self_mem_nhdsWithin, h2] with ε hε h2
    have e : (A + ε * A') * (B + ε * B') = ε * (A' * B + ε * (A' * B')) := by rw [hA]; ring
    rw [e]
    exact mul_neg_of_pos_of_neg hε h2

/-- One entry of a parallel pair along the tilt `u + ε (c w + v)`. -/
private theorem ev_pp_entry {E V V' u w v : ℝ³} {c : ℝ}
    (h : Minimality.det3 E V u * Minimality.det3 E V' u < 0 ∨
      (Minimality.det3 E V u = 0 ∧
        (c * Minimality.det3 E V w + Minimality.det3 E V v) * Minimality.det3 E V' u < 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Minimality.det3 E V (u + ε • (c • w + v)) *
      Minimality.det3 E V' (u + ε • (c • w + v)) < 0 := by
  simp only [det3_tilt574]
  exact ev_prod_neg h

private theorem prod_sq_neg {p q D : ℝ} (h : p * q < 0) (hD : D ≠ 0) : (p * D) * (q * D) < 0 := by
  have : (p * D) * (q * D) = (p * q) * D ^ 2 := by ring
  rw [this]; exact mul_neg_of_neg_of_pos h (by positivity)

/-! ### Depth-separation patterns of the rim `0 4 6 2 5` at any view -/

section facets
variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)

/-- Pair `(3, 2)`: `z5, z0, z4 < z6 < z2`. -/
private theorem dsz32 (u : ℝ³) (hz5 : ⟪x 5, u⟫ < ⟪x 6, u⟫) (hz0 : ⟪x 0, u⟫ < ⟪x 6, u⟫)
    (hz4 : ⟪x 4, u⟫ < ⟪x 6, u⟫) (hz2 : ⟪x 6, u⟫ < ⟪x 2, u⟫) :
    DepthSepZ (fun i => ⟪x (cLink3 i), u⟫) 3 2 := by
  left
  have hval : ((3 - 2 : ZMod 5).val) = 1 := by decide
  rw [hval]
  refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs5 => ?_⟩
  · interval_cases s; push_cast
    · simpa only [show cLink3 (2 + 1) = 2 by decide, show cLink3 2 = 6 by decide] using hz2
  · interval_cases s <;> push_cast
    · simpa only [show cLink3 (2 + 2) = 5 by decide, show cLink3 2 = 6 by decide] using hz5
    · simpa only [show cLink3 (2 + 3) = 0 by decide, show cLink3 2 = 6 by decide] using hz0
    · simpa only [show cLink3 (2 + 4) = 4 by decide, show cLink3 2 = 6 by decide] using hz4

/-- Pair `(1, 3)`: `z4, z0, z5 < z2 < z6`. -/
private theorem dsz13 (u : ℝ³) (hz4 : ⟪x 4, u⟫ < ⟪x 2, u⟫) (hz0 : ⟪x 0, u⟫ < ⟪x 2, u⟫)
    (hz5 : ⟪x 5, u⟫ < ⟪x 2, u⟫) (hz6 : ⟪x 2, u⟫ < ⟪x 6, u⟫) :
    DepthSepZ (fun i => ⟪x (cLink3 i), u⟫) 1 3 := by
  right
  have hval : ((1 - 3 : ZMod 5).val) = 3 := by decide
  rw [hval]
  refine ⟨fun s hs0 hs3 => ?_, fun s hs3 hs5 => ?_⟩
  · interval_cases s <;> push_cast
    · simpa only [show cLink3 (3 + 1) = 5 by decide, show cLink3 3 = 2 by decide] using hz5
    · simpa only [show cLink3 (3 + 2) = 0 by decide, show cLink3 3 = 2 by decide] using hz0
    · simpa only [show cLink3 (3 + 3) = 4 by decide, show cLink3 3 = 2 by decide] using hz4
  · interval_cases s; push_cast
    · simpa only [show cLink3 (3 + 4) = 6 by decide, show cLink3 3 = 2 by decide] using hz6

/-! ### The engine: the tilted-view criterion along the tilt `c (x 4 - x 3) + (x 2 - x 3)` -/

/-- View `u₀ = x 6 - x 3`, rim `0 4 6 2 5`, tilt `d c = c (x 4 - x 3) + (x 2 - x 3)` (`c > 0`): the up
facets `1 2 4 5` strictly up at `u₀`, `3 6` strictly down, `7 8` edge-on and back along `d c`.
A pair depth-separated along the tilts `d (l μ)`, `l ∈ {1, 2}`, gives an inward motion. -/
private theorem engine (hC : 0 < ⟪F.N 2, x 6 - x 3⟫) {μ : ℝ} (hμ : 0 < μ) {a b : ZMod 5}
    (hds : ∀ l : ℝ, (l = 1 ∨ l = 2) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      DepthSepAt (fun i => x (cLink3 i))
        (x 6 - x 3 + ε • ((l * μ) • (x 4 - x 3) + (x 2 - x 3))) a b) :
    HasInwardMotion (univ.image x) := by
  have hW0 : Wv (x (cLink3 (a + 1)) - x (cLink3 a)) (x (cLink3 b) - x (cLink3 a)) ≠ 0 := by
    obtain ⟨ε, hε⟩ := (hds 1 (Or.inl rfl)).exists
    exact Wv_ne_zero_of_parPairAt (p := fun i => x (cLink3 i)) (by norm_num)
      (hε.1 : ParPairAt (fun i => x (cLink3 i)) _ a b)
  have hJp : x 6 ≠ x 3 := fun h => absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)
  have hfr : ⟪Wv (x (cLink3 (a + 1)) - x (cLink3 a)) (x (cLink3 b) - x (cLink3 a)), x 6 - x 3⟫ = 0 →
      ⟪Wv (x (cLink3 (a + 1)) - x (cLink3 a)) (x (cLink3 b) - x (cLink3 a)), μ • (x 4 - x 3)⟫ = 0 →
      ⟪Wv (x (cLink3 (a + 1)) - x (cLink3 a)) (x (cLink3 b) - x (cLink3 a)), x 2 - x 3⟫ = 0 →
      Wv (x (cLink3 (a + 1)) - x (cLink3 a)) (x (cLink3 b) - x (cLink3 a)) = 0 := by
    intro h1 h2 h3
    rw [real_inner_smul_right] at h2
    exact eq_zero_of_perp_edgeFrame F (F₁ := 7) (F₂ := 8) (p := 3) (J := 6) (v₁ := 4) (v₂ := 2)
      hJp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      h1 ((mul_eq_zero.1 h2).resolve_left hμ.ne') h3
  obtain ⟨l, hl, hW⟩ := exists_tilt_Wv_ne hW0 hfr
  have e : l • (μ • (x 4 - x 3)) + (x 2 - x 3) = (l * μ) • (x 4 - x 3) + (x 2 - x 3) := by
    rw [smul_smul]
  rw [e] at hW
  have hlμ : 0 < l * μ := mul_pos (by rcases hl with rfl | rfl <;> norm_num) hμ
  refine hasInwardMotion_of_cellTilt_depthSep_torque F (EdgeViewLink.inj_of_fac24 F) (k := 5) (by norm_num)
    inj_cLink3 cyc_cLink3 (ev_cellAt_tilt F ?_ ?_) (hds l hl) hW
  · intro t ht
    simp only [ULink3, Finset.mem_insert, Finset.mem_singleton] at ht
    left
    rcases ht with rfl | rfl | rfl | rfl
    · exact up552 F 1 (by decide) (by decide)
    · exact hC
    · exact up552 F 4 (by decide) (by decide)
    · exact up552 F 5 (by decide) (by decide)
  · intro t ht
    simp only [DLink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · left; exact dn552 F 3 (by decide) (by decide)
    · left; exact dn552 F 6 (by decide) (by decide)
    · right
      refine ⟨?_, evTilt_back₁ F (t := 7) (p := 3) (v₁ := 4) (by decide) (by decide) 2 hlμ⟩
      rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 3 (by decide)]; simp
    · right
      refine ⟨?_, evTilt_back₂ F (t := 8) (p := 3) (v₂ := 2) (by decide) 4 (by decide) hlμ.le⟩
      rw [F.inner_sub, F.zero 8 6 (by decide), F.zero 8 3 (by decide)]; simp

/-- **The tie `z2 = z6` at view `x 6 - x 3`**: pair `(3, 2)` along the tilt. -/
private theorem hasInwardMotion_view36_tie32 (hC : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (hpp : ∀ c : ℝ, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt (fun i => x (cLink3 i))
      (x 6 - x 3 + ε • (c • (x 4 - x 3) + (x 2 - x 3))) 3 2)
    (hz5 : ⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫)
    (hz0 : ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫)
    (hz4 : ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫)
    (h26 : ⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫) :
    HasInwardMotion (univ.image x) := by
  have h26' : x 2 ≠ x 6 := fun h => absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)
  set B := x 2 - x 6 with hBdef
  set P := ⟪B, x 4 - x 3⟫ with hP
  have hBB : 0 < ⟪B, B⟫ := real_inner_self_pos.2 (sub_ne_zero.2 h26')
  have hBu : ⟪B, x 6 - x 3⟫ = 0 := by rw [hBdef, inner_sub_left, h26, sub_self]
  set μ := ⟪B, B⟫ / (4 * (|P| + 1)) with hμdef
  have hden : 0 < 4 * (|P| + 1) := by positivity
  have hμ : 0 < μ := div_pos hBB hden
  have h3 : 4 * (μ * |P|) + 4 * μ = ⟪B, B⟫ := by
    rw [hμdef]; field_simp
  refine engine F hC hμ (a := 3) (b := 2) fun l hl => ?_
  have hl0 : 0 < l := by rcases hl with rfl | rfl <;> norm_num
  have hl2 : l ≤ 2 := by rcases hl with rfl | rfl <;> norm_num
  set d := (l * μ) • (x 4 - x 3) + (x 2 - x 3) with hd
  have hpos : ⟪x 6, d⟫ < ⟪x 2, d⟫ := by
    have e1 : ⟪x 2, d⟫ - ⟪x 6, d⟫ = (l * μ) * P + ⟪B, B⟫ := by
      have hx : x 2 - x 3 = B + (x 6 - x 3) := by rw [hBdef]; abel
      rw [← inner_sub_left, hd, inner_add_right, real_inner_smul_right, hx, inner_add_right, hBu]
      ring
    have h1 : -((l * μ) * |P|) ≤ (l * μ) * P := by
      nlinarith [neg_abs_le P, mul_pos hl0 hμ]
    have h2 : (l * μ) * |P| ≤ 2 * (μ * |P|) := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hl2) hμ.le) (abs_nonneg P)]
    linarith
  filter_upwards [hpp (l * μ) (mul_pos hl0 hμ),
    LeafB24.ev_inner_lt (a := x 5) (b := x 6) (u := x 6 - x 3) d (Or.inl hz5),
    LeafB24.ev_inner_lt (a := x 0) (b := x 6) (u := x 6 - x 3) d (Or.inl hz0),
    LeafB24.ev_inner_lt (a := x 4) (b := x 6) (u := x 6 - x 3) d (Or.inl hz4),
    LeafB24.ev_inner_lt (a := x 6) (b := x 2) (u := x 6 - x 3) d (Or.inr ⟨h26.symm, hpos⟩)]
    with ε hp h5 h0 h4 h2
  exact depthSepAt_of hp (dsz32 _ h5 h0 h4 h2)

end facets

/-! ### T1: the whole tie `z2 = z6` on the strict off-band half -/

/-- **General form of T1.**  `⟪N0, x3 - x6⟫ < 0`, `0 ≤ ⟪N2, x6 - x3⟫` and `sigma ≤ tau` are not
needed (`g' < 0` gives the strict `0 < ⟪N2, x6 - x3⟫`). -/
private theorem offBandTie26_gen {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x) (hLD : 0 ≤ LamD (Yf x))
    (hg' : gdet (x ∘ pi24) < 0) (hσ : sigma542 F < 0)
    (h26 : ⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫) : HasInwardMotion (univ.image x) := by
  rcases offBand4 hdom hT hL hLD hg' with hR | ⟨_, h46, h52, h06⟩
  · exact hR
  have C := tailCtx_of hdom hT
  have hpp := parPair32_of F C.hs C.ht C.hx3 hσ
  exact hasInwardMotion_view36_tie32 F (n2u_pos F hg') (fun c _ => FaceCircle.ev_parPairAt _ hpp)
    (by linarith) h06 h46 h26

private theorem offBandTie26_proof : OffBandDepths.OffBandTie26 :=
  fun _ _ _ _ hdom hT _ hL _ hLD hg' _ hσ h26 => offBandTie26_gen hdom hT hL hLD hg' hσ h26

private theorem offBandStrict_proof : OffBandShape.OffBandStrict :=
  offBandStrict_of_tie26 offBandTie26_proof

/-! ### T2: `sigma542 = 0` -/

section tie
variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)

/-- Frame data at `sigma = 0`: `d4 = 0`, `D2 = s + t - 1`, `s > 1` (from the strict off-band
sign), and `b > 1` iff `F.f 4 (x 2) < F.f 4 (x 5)`. -/
theorem tie_data {s t a b g : ℝ} (R : Rel F s t a b g) (hσ : sigma542 F = 0)
    (hC : 0 < ⟪F.N 2, x 6 - x 3⟫) :
    (1 - b) * (s - 1) + t * (a + g) = 0 ∧ t * (1 - a - g) + (s - 1) * b = s + t - 1 ∧ 1 < s := by
  have n85 := F.neg 8 5 (by decide)
  have hk := R.hk
  have hd4 : (1 - b) * (s - 1) + t * (a + g) = 0 := by
    have h := alg_d4 F R
    rw [hσ, mul_zero] at h
    rcases mul_eq_zero.1 h.symm with h | h
    · exact absurd (neg_eq_zero.1 h) n85.ne
    · exact h
  have hD2 : t * (1 - a - g) + (s - 1) * b = s + t - 1 := by
    have h := alg_D2 F R
    have h8 : F.f 8 (x 2) = F.f 8 (x 5) := by unfold sigma542 at hσ; linarith
    rw [h8] at h
    have := mul_left_cancel₀ n85.ne (h.trans (mul_comm _ _))
    exact this
  refine ⟨hd4, hD2, ?_⟩
  -- strict `a + g s > 0` from the strict off-band sign
  have hags : 0 < a + g * s := by
    rw [F.inner_sub] at hC
    have e22 := R.e22
    have e23 := R.e23
    have n24 := F.neg 2 4 (by decide)
    have hg := R.hg
    by_contra hn
    push Not at hn
    have : 0 ≤ (a + g * s) * F.f 2 (x 4) := mul_nonneg_of_nonpos_of_nonpos hn n24.le
    nlinarith [mul_pos hg hC]
  have h2 := d2c_pos F R
  have key : (s - 1) * (a * (1 - t) - s + b * s + g * s) + s * ((1 - b) * (s - 1) + t * (a + g))
      = (s + t - 1) * (a + g * s) := by ring
  rw [hd4, mul_zero, add_zero] at key
  by_contra hn
  push Not at hn
  have : (s - 1) * (a * (1 - t) - s + b * s + g * s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
  nlinarith [mul_pos hk hags]

private theorem b_gt_one {s t a b g : ℝ} (R : Rel F s t a b g) (hb : F.f 4 (x 2) < F.f 4 (x 5)) : 1 < b := by
  have e42 := R.e42
  have n45 := F.neg 4 5 (by decide)
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (sub_nonneg.2 hn) (neg_nonneg.2 n45.le)]

/-- `sigma = 0`, `F.f 4 (x 2) < F.f 4 (x 5)`: the pair `(3, 2)` along every tilt `c (x4-x3) + (x2-x3)`. -/
private theorem ev_pp32_tie {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hC : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (hσ : sigma542 F = 0) (hb : F.f 4 (x 2) < F.f 4 (x 5)) (c : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt (fun i => x (cLink3 i))
      (x 6 - x 3 + ε • (c • (x 4 - x 3) + (x 2 - x 3))) 3 2 := by
  obtain ⟨a, b, g, hx2, R⟩ := rel_of F ht hx3
  have hΔ := delta_ne F
  have hk := R.hk
  obtain ⟨hd4, -, -⟩ := tie_data F R hσ hC
  have hb1 := b_gt_one F R hb
  have h2 := d2c_pos F R
  set d2c := a * (1 - t) - s + b * s + g * s with hd2c
  have hd0 : a * t + s - b * s < 0 := by
    have : (s + t - 1) * (a * t + s - b * s) = s * ((1 - b) * (s - 1) + t * (a + g)) - t * d2c := by
      simp only [hd2c]; ring
    rw [hd4, mul_zero, zero_sub] at this
    nlinarith [mul_pos ht h2]
  have hK : (-(a + g) * (b - t) - (1 - b) * (a + g - s)) < 0 := by
    have : t * (-(a + g) * (b - t) - (1 - b) * (a + g - s)) = -(b - 1) * (s + t - 1) := by
      linear_combination (t - 1) * hd4
    nlinarith [mul_pos (sub_pos.2 hb1) hk]
  have c2 : Minimality.det3 (x 5 - x 2) (x 6 - x 2) (x 6 - x 3) =
      d2c * Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    rw [det3_pts hx2 hx3 5 2 6 2 6 3 (by decide)]; congr 1; simp [cf, hd2c]; ring
  refine Filter.eventually_all.2 fun j => LeafB24.ev_imp fun hj => ?_
  have hj' : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 := by revert j hj; decide
  rcases hj' with rfl | rfl | rfl | rfl
  · show ∀ᶠ ε in 𝓝[>] (0 : ℝ), Minimality.det3 (x 5 - x 2) (x 0 - x 6) _ *
      Minimality.det3 (x 5 - x 2) (x 6 - x 2) _ < 0
    refine ev_pp_entry (Or.inl ?_)
    rw [det3_pts hx2 hx3 5 2 0 6 6 3 (by decide), c2]
    refine prod_sq_neg ?_ hΔ
    norm_num [cf]
    nlinarith [mul_pos (neg_pos.2 hd0) h2]
  · show ∀ᶠ ε in 𝓝[>] (0 : ℝ), Minimality.det3 (x 5 - x 2) (x 4 - x 6) _ *
      Minimality.det3 (x 5 - x 2) (x 6 - x 2) _ < 0
    refine ev_pp_entry (Or.inr ⟨?_, ?_⟩)
    · rw [det3_pts hx2 hx3 5 2 4 6 6 3 (by decide)]
      norm_num [cf]
      left; linear_combination hd4
    · have dA : Minimality.det3 (x 5 - x 2) (x 4 - x 6) (x 4 - x 3) = 0 := by
        rw [det3_pts hx2 hx3 5 2 4 6 4 3 (by decide)]
        refine mul_eq_zero_of_left ?_ _
        simp [cf]
        linear_combination hd4
      have dB : Minimality.det3 (x 5 - x 2) (x 4 - x 6) (x 2 - x 3) =
          (-(a + g) * (b - t) - (1 - b) * (a + g - s)) *
            Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
        rw [det3_pts hx2 hx3 5 2 4 6 2 3 (by decide)]; congr 1; simp [cf]; ring
      rw [dA, dB, c2, mul_zero, zero_add]
      exact prod_sq_neg (mul_neg_of_neg_of_pos hK h2) hΔ
  · show ∀ᶠ ε in 𝓝[>] (0 : ℝ), Minimality.det3 (x 5 - x 2) (x 2 - x 6) _ *
      Minimality.det3 (x 5 - x 2) (x 6 - x 2) _ < 0
    refine ev_pp_entry (Or.inl ?_)
    rw [det3_pts hx2 hx3 5 2 2 6 6 3 (by decide), c2]
    refine prod_sq_neg ?_ hΔ
    norm_num [cf]
    nlinarith [mul_pos h2 h2]
  · show ∀ᶠ ε in 𝓝[>] (0 : ℝ), Minimality.det3 (x 5 - x 2) (x 5 - x 6) _ *
      Minimality.det3 (x 5 - x 2) (x 6 - x 2) _ < 0
    refine ev_pp_entry (Or.inl ?_)
    rw [det3_pts hx2 hx3 5 2 5 6 6 3 (by decide), c2]
    refine prod_sq_neg ?_ hΔ
    norm_num [cf]
    nlinarith [mul_pos h2 h2]

/-- `sigma = 0`, `F.f 4 (x 2) < F.f 4 (x 5)`: the pair `(1, 3)` along every tilt. -/
private theorem ev_pp13_tie {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hC : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (hσ : sigma542 F = 0) (hb : F.f 4 (x 2) < F.f 4 (x 5)) (c : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt (fun i => x (cLink3 i))
      (x 6 - x 3 + ε • (c • (x 4 - x 3) + (x 2 - x 3))) 1 3 := by
  obtain ⟨a, b, g, hx2, R⟩ := rel_of F ht hx3
  have hΔ := delta_ne F
  have hk := R.hk
  obtain ⟨hd4, hD2, hs1⟩ := tie_data F R hσ hC
  have hb1 := b_gt_one F R hb
  have hK : (-(a + g) * (b - t) - (1 - b) * (a + g - s)) < 0 := by
    have : t * (-(a + g) * (b - t) - (1 - b) * (a + g - s)) = -(b - 1) * (s + t - 1) := by
      linear_combination (t - 1) * hd4
    nlinarith [mul_pos (sub_pos.2 hb1) hk]
  have d2 : Minimality.det3 (x 6 - x 4) (x 2 - x 4) (x 6 - x 3) =
      (s + t - 1) * Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    rw [det3_pts hx2 hx3 6 4 2 4 6 3 (by decide)]; congr 1; simp [cf]; linear_combination hD2
  refine Filter.eventually_all.2 fun j => LeafB24.ev_imp fun hj => ?_
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 := by revert j hj; decide
  rcases hj' with rfl | rfl | rfl | rfl
  · show ∀ᶠ ε in 𝓝[>] (0 : ℝ), Minimality.det3 (x 6 - x 4) (x 0 - x 2) _ *
      Minimality.det3 (x 6 - x 4) (x 2 - x 4) _ < 0
    refine ev_pp_entry (Or.inl ?_)
    rw [det3_pts hx2 hx3 6 4 0 2 6 3 (by decide), d2]
    refine prod_sq_neg ?_ hΔ
    norm_num [cf]
    nlinarith [mul_pos (sub_pos.2 hs1) hk]
  · show ∀ᶠ ε in 𝓝[>] (0 : ℝ), Minimality.det3 (x 6 - x 4) (x 4 - x 2) _ *
      Minimality.det3 (x 6 - x 4) (x 2 - x 4) _ < 0
    refine ev_pp_entry (Or.inl ?_)
    rw [det3_pts hx2 hx3 6 4 4 2 6 3 (by decide), d2]
    refine prod_sq_neg ?_ hΔ
    norm_num [cf]
    nlinarith [mul_pos hk hk]
  · show ∀ᶠ ε in 𝓝[>] (0 : ℝ), Minimality.det3 (x 6 - x 4) (x 6 - x 2) _ *
      Minimality.det3 (x 6 - x 4) (x 2 - x 4) _ < 0
    refine ev_pp_entry (Or.inl ?_)
    rw [det3_pts hx2 hx3 6 4 6 2 6 3 (by decide), d2]
    refine prod_sq_neg ?_ hΔ
    norm_num [cf]
    nlinarith [mul_pos hk hk]
  · show ∀ᶠ ε in 𝓝[>] (0 : ℝ), Minimality.det3 (x 6 - x 4) (x 5 - x 2) _ *
      Minimality.det3 (x 6 - x 4) (x 2 - x 4) _ < 0
    refine ev_pp_entry (Or.inr ⟨?_, ?_⟩)
    · rw [det3_pts hx2 hx3 6 4 5 2 6 3 (by decide)]
      refine mul_eq_zero_of_left ?_ _
      simp [cf]
      linear_combination hd4
    · have dA : Minimality.det3 (x 6 - x 4) (x 5 - x 2) (x 4 - x 3) = 0 := by
        rw [det3_pts hx2 hx3 6 4 5 2 4 3 (by decide)]
        refine mul_eq_zero_of_left ?_ _
        simp [cf]
        linear_combination hd4
      have dB : Minimality.det3 (x 6 - x 4) (x 5 - x 2) (x 2 - x 3) =
          (-(a + g) * (b - t) - (1 - b) * (a + g - s)) *
            Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
        rw [det3_pts hx2 hx3 6 4 5 2 2 3 (by decide)]; congr 1; simp [cf]; ring
      rw [dA, dB, d2, mul_zero, zero_add]
      exact prod_sq_neg (mul_neg_of_neg_of_pos hK hk) hΔ

end tie

/-- The open piece of T2: `sigma = 0`, `x 2` NOT deeper behind facet `046` than `x 5`
(`F.f 4 (x 5) ≤ F.f 4 (x 2)`, i.e. `b ≤ 1`), the four strict depth facts at `x 6 - x 3`, and one
of the three depth patterns that the lex cell of `lexAny_view36` does not close.
Satisfiability (EXACT frame data + SAMPLED metric): all 344 sampled T2 shapes
(e.g. `F2_11717`) have `sigma = 0` and `b ≤ 1` exactly (b = 0.854 at
`F2_11717`); sampling found OB1 + PD Grams meeting the OffBandDepths rows (hence the depth facts) before
its conv-pair pool rows were added. -/
def OffBandETieLow : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) →
      HasInwardMotion (univ.image x)

/-- The depth trichotomy at view `x 6 - x 3` (four strict facts): the lex cell, or one of the
three residual patterns. -/
private theorem view36_cases {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) (h46 : ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫)
    (h52 : ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) (h06 : ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) :
    HasInwardMotion (univ.image x) ∨
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) := by
  set zf : Fin 5 → ℝ := fun i => ⟪x (idx552 i), x 6 - x 3⟫ with hzf
  have lex : NoViol (rk552 zf) → HasInwardMotion (univ.image x) := fun hnv =>
    Gen.lexAny_hasInwardMotion F (EdgeViewLink.inj_of_fac24 F) (lexAny_view36 F hC hnv)
  by_cases h26 : ⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫
  · by_cases hlow : ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧ ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫
    · exact Or.inr (Or.inr (Or.inr ⟨h26, hlow⟩))
    left
    have heq : rk552 zf 1 = rk552 zf 4 := by
      have h14 : zf 1 = zf 4 := h26
      apply Fin.ext
      simp only [rk552]
      rw [h14]
    have hor : rk552 zf 0 < rk552 zf 2 ∨ rk552 zf 0 < rk552 zf 3 := by
      rw [not_and_or, not_le, not_le] at hlow
      rcases hlow with h4 | h5
      · exact Or.inl ((rk552_lt_iff zf 0 2).1 h4)
      · exact Or.inr ((rk552_lt_iff zf 0 3).1 h5)
    exact lex (fin_tie (rk552 zf) ((rk552_lt_iff zf 0 1).1 h02) ((rk552_lt_iff zf 2 4).1 h46)
      ((rk552_lt_iff zf 3 1).1 h52) ((rk552_lt_iff zf 0 4).1 h06) heq hor)
  · have hne : rk552 zf 1 ≠ rk552 zf 4 := fun h => h26 (rk552_eq_of_eq zf 1 4 h)
    rcases fin_cover (rk552 zf) ((rk552_lt_iff zf 0 1).1 h02) ((rk552_lt_iff zf 2 4).1 h46)
        ((rk552_lt_iff zf 3 1).1 h52) ((rk552_lt_iff zf 0 4).1 h06) hne with hnv | ⟨a1, a2⟩ | ⟨a3, a4⟩
    · exact Or.inl (lex hnv)
    · exact Or.inr (Or.inl ⟨(rk552_lt_iff zf 2 1).2 a1, (rk552_lt_iff zf 1 4).2 a2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(rk552_lt_iff zf 3 4).2 a3, (rk552_lt_iff zf 4 1).2 a4⟩))

/-- **T2, closed half**: `sigma = 0` and `F.f 4 (x 2) < F.f 4 (x 5)`. -/
private theorem offBandETie_hi {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x) (hLD : 0 ≤ LamD (Yf x))
    (hg' : gdet (x ∘ pi24) < 0) (hσ : sigma542 F = 0) (hb : F.f 4 (x 2) < F.f 4 (x 5)) :
    HasInwardMotion (univ.image x) := by
  rcases offBand4 hdom hT hL hLD hg' with hR | ⟨h02, h46, h52, h06⟩
  · exact hR
  have C := tailCtx_of hdom hT
  have hC := n2u_pos F hg'
  have pp32 := ev_pp32_tie F C.ht C.hx3 hC hσ hb
  have pp13 := ev_pp13_tie F C.hs C.ht C.hx3 hC hσ hb
  rcases view36_cases F hC h02 h46 h52 h06 with hR | ⟨a1, a2⟩ | ⟨a3, a4⟩ | ⟨h26, -⟩
  · exact hR
  · refine engine F hC one_pos (a := 1) (b := 3) fun l _ => ?_
    filter_upwards [pp13 (l * 1), FaceCircle.ev_depthSepZ (p := fun i => x (cLink3 i))
      ((l * 1) • (x 4 - x 3) + (x 2 - x 3)) (dsz13 (x 6 - x 3) a1 h02 h52 a2)] with ε h1 h2
    exact depthSepAt_of h1 h2
  · refine engine F hC one_pos (a := 3) (b := 2) fun l _ => ?_
    filter_upwards [pp32 (l * 1), FaceCircle.ev_depthSepZ (p := fun i => x (cLink3 i))
      ((l * 1) • (x 4 - x 3) + (x 2 - x 3)) (dsz32 (x 6 - x 3) a3 h06 h46 a4)] with ε h1 h2
    exact depthSepAt_of h1 h2
  · exact hasInwardMotion_view36_tie32 F hC (fun c _ => pp32 c) (by linarith) h06 h46 h26

private theorem offBandETie_of_low (h : OffBandETieLow) : OffBandShape.OffBandETie := by
  intro x F s t hdom hT hN0 hL hC hLD hg' hst hσ
  by_cases hb : F.f 4 (x 2) < F.f 4 (x 5)
  · exact offBandETie_hi hdom hT hL hLD hg' hσ hb
  rcases offBand4 hdom hT hL hLD hg' with hR | ⟨h02, h46, h52, h06⟩
  · exact hR
  rcases view36_cases F (n2u_pos F hg') h02 h46 h52 h06 with hR | hpat
  · exact hR
  exact h x F s t hdom hT hN0 hL hC hLD hg' hst hσ (not_lt.1 hb) h02 h46 h52 h06 hpat

theorem offBandHalf_of_etieLow (h : OffBandETieLow) : OffBandWlog.OffBandHalf :=
  offBandHalf_of2 offBandStrict_proof (offBandETie_of_low h)

end Minimality.OffBandTies
