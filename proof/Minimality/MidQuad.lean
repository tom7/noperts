import Minimality.TailEVT

set_option autoImplicit false

/-!
# Middle Piece: Edge View `23 / 32` Quad Rule & Piercing (`MidQuad.lean`, HT145)

For `F : S0xFac 9 s0x_S24 x` with `hB' : ⟪F.N 1, x 3 - x 2⟫ < 0` (`b₃ > 1`, facet `B` down at
`x 3 - x 2`) and `hE' : 0 < ⟪F.N 4, x 3 - x 2⟫` (`g > 0`, facet `E` up at `x 3 - x 2`):
* **Part A**: `isRupert_mid_23` and `isRupert_mid_32` (`isRupert_edgeView_link_torque` instances on
  the 4-cycles `cQuad23 = ![0, 5, 3, 6]` and `cQuad32 = ![0, 5, 2, 6]` for any valid pair `(a, b)`).
* **Part B**: `isRupert_mid_quad`: if `hs1 : det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) ≠ 0`,
  `hs2 : det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) ≠ 0`, `hpierce` (segment `[x 5, x 6]` pierces
  triangle `[x 0, x 2, x 3]`), and `hdist` (all 9 depth differences `⟪x i - x j, x 3 - x 2⟫` for
  `i, j ∈ {0, 5, 6, 2, 3}`, `{i, j} ≠ {2, 3}` are nonzero), then `IsRupert (univ.image x)`.
-/

namespace Minimality.MidQuad

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt

/-- Quad rim at view `23` (`u₀ = x 3 - x 2`): `0, 5, 3, 6`. -/
def cQuad23 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

/-- Quad rim at view `32` (`u₀ = x 2 - x 3`): `0, 5, 2, 6`. -/
def cQuad32 : ZMod 4 → Fin 7 := ![0, 5, 2, 6]

/-- Up facets at view `23`: `{D, E, I} = {3, 4, 8}`. -/
def U23 : Finset (Fin 9) := {3, 4, 8}

/-- Down facets at view `23`: `{A, B, C, F, G, H} = {0, 1, 2, 5, 6, 7}`. -/
def Dn23 : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}

/-- Up facets at view `32`: `{A, B, C, F} = {0, 1, 2, 5}`. -/
def U32 : Finset (Fin 9) := {0, 1, 2, 5}

/-- Down facets at view `32`: `{D, E, G, H, I} = {3, 4, 6, 7, 8}`. -/
def Dn32 : Finset (Fin 9) := {3, 4, 6, 7, 8}

theorem inj_cQuad23 : Function.Injective cQuad23 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem inj_cQuad32 : Function.Injective cQuad32 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem cyc_cQuad23 : S0xCycUD T24.SAT.s0x_S24 cQuad23 U23 Dn23 := by decide

theorem cyc_cQuad32 : S0xCycUD T24.SAT.s0x_S24 cQuad32 U32 Dn32 := by decide

/-! ### Part A: Plain EV-Tilt instances for `cQuad23` and `cQuad32` -/

private lemma up_of_mem_not_mem {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {p J : Fin 7} (t : Fin 9) (hJ : J ∈ T24.SAT.s0x_S24 t) (hp : p ∉ T24.SAT.s0x_S24 t) :
    0 < ⟪F.N t, x J - x p⟫ := by
  rw [F.inner_sub, F.zero t J hJ, zero_sub]
  exact neg_pos.mpr (F.neg t p hp)

private lemma dn_of_mem_not_mem {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {p J : Fin 7} (t : Fin 9) (hp : p ∈ T24.SAT.s0x_S24 t) (hJ : J ∉ T24.SAT.s0x_S24 t) :
    ⟪F.N t, x J - x p⟫ < 0 := by
  rw [F.inner_sub, F.zero t p hp, sub_zero]
  exact F.neg t J hJ

/-- **Part A (view `23`)**: plain `isRupert_edgeView_link_torque` on `cQuad23 = ![0, 5, 3, 6]`
at `u₀ = x 3 - x 2` for any depth-separated parallel pair `(a, b)`. -/
theorem isRupert_mid_23 {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE' : 0 < ⟪F.N 4, x 3 - x 2⟫)
    {a b : ZMod 4}
    (hpp : ParPairAt (fun i => x (cQuad23 i)) (x 3 - x 2) a b)
    (hz : DepthSepZ (fun i => ⟪x (cQuad23 i), x 3 - x 2⟫) a b) :
    IsRupert (univ.image x) := by
  refine isRupert_edgeView_link_torque F (EdgeViewLink.inj_of_fac24 F) (by norm_num)
    inj_cQuad23 cyc_cQuad23 (F₁ := 6) (F₂ := 7) (p := 2) (J := 3) (v₁ := 6) (v₂ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun t ht => ?_) (fun t ht h6 h7 => ?_) hpp hz
  · simp only [U23, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact up_of_mem_not_mem F 3 (by decide) (by decide)
    · exact hE'
    · exact up_of_mem_not_mem F 8 (by decide) (by decide)
  · simp only [Dn23, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dn_of_mem_not_mem F 0 (by decide) (by decide)
    · exact hB'
    · exact dn_of_mem_not_mem F 2 (by decide) (by decide)
    · exact dn_of_mem_not_mem F 5 (by decide) (by decide)
    · exact absurd rfl h6
    · exact absurd rfl h7

/-- **Part A (view `32`)**: plain `isRupert_edgeView_link_torque` on `cQuad32 = ![0, 5, 2, 6]`
at `u₀ = x 2 - x 3` for any depth-separated parallel pair `(a, b)`. -/
theorem isRupert_mid_32 {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE' : 0 < ⟪F.N 4, x 3 - x 2⟫)
    {a b : ZMod 4}
    (hpp : ParPairAt (fun i => x (cQuad32 i)) (x 2 - x 3) a b)
    (hz : DepthSepZ (fun i => ⟪x (cQuad32 i), x 2 - x 3⟫) a b) :
    IsRupert (univ.image x) := by
  have hB32 : 0 < ⟪F.N 1, x 2 - x 3⟫ := by
    have : x 2 - x 3 = -(x 3 - x 2) := by abel
    rw [this, inner_neg_right]; exact neg_pos.mpr hB'
  have hE32 : ⟪F.N 4, x 2 - x 3⟫ < 0 := by
    have : x 2 - x 3 = -(x 3 - x 2) := by abel
    rw [this, inner_neg_right]; exact neg_lt_zero.mpr hE'
  refine isRupert_edgeView_link_torque F (EdgeViewLink.inj_of_fac24 F) (by norm_num)
    inj_cQuad32 cyc_cQuad32 (F₁ := 6) (F₂ := 7) (p := 3) (J := 2) (v₁ := 6) (v₂ := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun t ht => ?_) (fun t ht h6 h7 => ?_) hpp hz
  · simp only [U32, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact up_of_mem_not_mem F 0 (by decide) (by decide)
    · exact hB32
    · exact up_of_mem_not_mem F 2 (by decide) (by decide)
    · exact up_of_mem_not_mem F 5 (by decide) (by decide)
  · simp only [Dn32, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact dn_of_mem_not_mem F 3 (by decide) (by decide)
    · exact hE32
    · exact absurd rfl h6
    · exact absurd rfl h7
    · exact dn_of_mem_not_mem F 8 (by decide) (by decide)

/-! ### Part B: Tilt-based `CellAt` wrapper, piercing contradiction, and quad rule -/

private lemma ev_det3_sign_of_pos {a b u d : ℝ³} (h : 0 < det3 a b u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 a b (u + ε • d) := by
  have hcont : Continuous (fun ε : ℝ => det3 a b (u + ε • d)) := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b u)) := by
    have h1 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa using h1
  exact hlim.eventually (Ioi_mem_nhds h)

private lemma ev_det3_sign_of_neg {a b u d : ℝ³} (h : det3 a b u < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), det3 a b (u + ε • d) < 0 := by
  have hcont : Continuous (fun ε : ℝ => det3 a b (u + ε • d)) := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b u)) := by
    have h1 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa using h1
  exact hlim.eventually (Iio_mem_nhds h)

private lemma ev_inner_ne_zero {W u d : ℝ³} (h : ⟪W, u⟫ ≠ 0 ∨ ⟪W, d⟫ ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪W, u + ε • d⟫ ≠ 0 := by
  rcases h with hu | hd
  · have hcont : Continuous (fun ε : ℝ => ⟪W, u + ε • d⟫) := by fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => ⟪W, u + ε • d⟫) (𝓝[>] (0 : ℝ)) (𝓝 ⟪W, u⟫) := by
      have h1 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa using h1
    exact hlim.eventually (isOpen_ne.mem_nhds hu)
  · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ)
        (if ⟪W, u⟫ / ⟪W, d⟫ < 0 then -⟪W, u⟫ / ⟪W, d⟫ else 1) := by
      have hpos : 0 < if ⟪W, u⟫ / ⟪W, d⟫ < 0 then -⟪W, u⟫ / ⟪W, d⟫ else 1 := by
        split_ifs with hlt
        · rw [neg_div]; linarith
        · norm_num
      exact Ioo_mem_nhdsGT hpos
    refine hev.mono fun ε hε h0 => ?_
    rw [inner_add_right, real_inner_smul_right] at h0
    have hε0 : 0 < ε := hε.1
    have hε_eq : ε = -⟪W, u⟫ / ⟪W, d⟫ := by
      field_simp [hd]
      linarith
    split_ifs at hε with hlt
    · linarith [hε.2]
    · have : ⟪W, u⟫ / ⟪W, d⟫ = -ε := by rw [hε_eq]; ring
      linarith

private lemma zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma cellAt_seg {x : Fin 7 → ℝ³} {F : S0xFac 9 T24.SAT.s0x_S24 x}
    {U Dn : Finset (Fin 9)} {v₁ v₂ : ℝ³}
    (h1 : CellAt F U Dn v₁) (h2 : CellAt F U Dn v₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    CellAt F U Dn ((1 - t) • v₁ + t • v₂) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [h1.1 k hk]
    · rcases eq_or_lt_of_le h1t with h0 | h1t_pos
      · have : t = 1 := by linarith
        subst this; simp [h2.1 k hk]
      · exact add_pos (mul_pos h1t_pos (h1.1 k hk)) (mul_pos ht_pos (h2.1 k hk))
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [h1.2 k hk]
    · rcases eq_or_lt_of_le h1t with h0 | h1t_pos
      · have : t = 1 := by linarith
        subst this; simp [h2.2 k hk]
      · exact add_neg (mul_neg_of_pos_of_neg h1t_pos (h1.2 k hk))
          (mul_neg_of_pos_of_neg ht_pos (h2.2 k hk))

private lemma cell_rim_dets_const_ray {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD T24.SAT.s0x_S24 c U Dn) {u d : ℝ³}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn (u + ε • d)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d)) ∨
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d) < 0) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  obtain ⟨ε₀, hC₀, _⟩ := (h.and self_mem_nhdsWithin).exists
  have hc20 : c 2 ≠ c 0 := fun h => absurd (hc h) (by decide)
  have hc21 : c 2 ≠ c 1 := fun h => absurd (hc h) (by decide)
  rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hC₀ with hp₀ | hn₀
  · left
    refine h.mono fun ε hC => ?_
    rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hC with hp | hn
    · exact hp
    · exfalso
      let ψ : ℝ → ℝ := fun t =>
        det3 (x (c 1) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d) + t • (u + ε • d))
      have hψ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≠ 0 := fun t ht => by
        rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc (cellAt_seg hC₀ hC ht) with hp' | hn'
        · exact (hp' 0 (c 2) hc20 hc21).ne'
        · exact (hn' 0 (c 2) hc20 hc21).ne
      have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
        dsimp [ψ]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      have hψ0 : 0 < ψ 0 := by simpa [ψ] using hp₀ 0 (c 2) hc20 hc21
      have hψ1 : ψ 1 < 0 := by simpa [ψ] using hn 0 (c 2) hc20 hc21
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont ⟨hψ1.le, hψ0.le⟩
      exact hψ_ne t ht hft
  · right
    refine h.mono fun ε hC => ?_
    rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hC with hp | hn
    · exfalso
      let ψ : ℝ → ℝ := fun t =>
        det3 (x (c 1) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d) + t • (u + ε • d))
      have hψ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≠ 0 := fun t ht => by
        rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc (cellAt_seg hC₀ hC ht) with hp' | hn'
        · exact (hp' 0 (c 2) hc20 hc21).ne'
        · exact (hn' 0 (c 2) hc20 hc21).ne
      have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
        dsimp [ψ]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      have hψ0 : ψ 0 < 0 := by simpa [ψ] using hn₀ 0 (c 2) hc20 hc21
      have hψ1 : 0 < ψ 1 := by simpa [ψ] using hp 0 (c 2) hc20 hc21
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont ⟨hψ0.le, hψ1.le⟩
      exact hψ_ne t ht hft
    · exact hn

private lemma cell_rim_dets_same_two {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD T24.SAT.s0x_S24 c U Dn) {u d₁ d₂ : ℝ³}
    (h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn (u + ε • d₁))
    (h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn (u + ε • d₂)) :
    ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d₁)) ∧
     (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d₂))) ∨
    ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d₁) < 0) ∧
     (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d₂) < 0)) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hc20 : c 2 ≠ c 0 := fun h => absurd (hc h) (by decide)
  have hc21 : c 2 ≠ c 1 := fun h => absurd (hc h) (by decide)
  rcases cell_rim_dets_const_ray F hc hcyc h1 with hr1 | hr1 <;>
    rcases cell_rim_dets_const_ray F hc hcyc h2 with hr2 | hr2
  · exact Or.inl ⟨hr1, hr2⟩
  · exfalso
    obtain ⟨ε₀, ⟨⟨hC1, hC2⟩, ⟨hp1, hn2⟩⟩, _⟩ :=
      ((h1.and h2).and (hr1.and hr2) |>.and self_mem_nhdsWithin).exists
    let φ : ℝ → ℝ := fun t =>
      det3 (x (c 1) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d₁) + t • (u + ε₀ • d₂))
    have hφ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := fun t ht => by
      rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc (cellAt_seg hC1 hC2 ht) with hp' | hn'
      · exact (hp' 0 (c 2) hc20 hc21).ne'
      · exact (hn' 0 (c 2) hc20 hc21).ne
    have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
      dsimp [φ]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hφ0 : 0 < φ 0 := by simpa [φ] using hp1 0 (c 2) hc20 hc21
    have hφ1 : φ 1 < 0 := by simpa [φ] using hn2 0 (c 2) hc20 hc21
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont ⟨hφ1.le, hφ0.le⟩
    exact hφ_ne t ht hft
  · exfalso
    obtain ⟨ε₀, ⟨⟨hC1, hC2⟩, ⟨hn1, hp2⟩⟩, _⟩ :=
      ((h1.and h2).and (hr1.and hr2) |>.and self_mem_nhdsWithin).exists
    let φ : ℝ → ℝ := fun t =>
      det3 (x (c 1) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d₁) + t • (u + ε₀ • d₂))
    have hφ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := fun t ht => by
      rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc (cellAt_seg hC1 hC2 ht) with hp' | hn'
      · exact (hp' 0 (c 2) hc20 hc21).ne'
      · exact (hn' 0 (c 2) hc20 hc21).ne
    have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
      dsimp [φ]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hφ0 : φ 0 < 0 := by simpa [φ] using hn1 0 (c 2) hc20 hc21
    have hφ1 : 0 < φ 1 := by simpa [φ] using hp2 0 (c 2) hc20 hc21
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont ⟨hφ0.le, hφ1.le⟩
    exact hφ_ne t ht hft
  · exact Or.inr ⟨hr1, hr2⟩

private lemma parPairAt_of_det_sign {p : ZMod 4 → ℝ³} {u : ℝ³} {a b d : ZMod 4}
    (hba : b ≠ a) (hba1 : b ≠ a + 1) (hda : d ≠ a) (hda1 : d ≠ a + 1) (hdb : d ≠ b)
    (h : (0 < det3 (p (a + 1) - p a) (p b - p a) u ∧
          det3 (p (a + 1) - p a) (p d - p b) u < 0) ∨
         (det3 (p (a + 1) - p a) (p b - p a) u < 0 ∧
          0 < det3 (p (a + 1) - p a) (p d - p b) u)) :
    ParPairAt p u a b := by
  intro j hjb
  have hja_eq : det3 (p (a + 1) - p a) (p a - p b) u = -det3 (p (a + 1) - p a) (p b - p a) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hja1_eq : det3 (p (a + 1) - p a) (p (a + 1) - p b) u =
      -det3 (p (a + 1) - p a) (p b - p a) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hj_cases : j = a ∨ j = a + 1 ∨ j = d := by
    by_cases hja : j = a
    · exact Or.inl hja
    · by_cases hja1 : j = a + 1
      · exact Or.inr (Or.inl hja1)
      · refine Or.inr (Or.inr ?_)
        have ha1 : a + 1 ≠ a := by
          intro h; have : (1 : ZMod 4) = 0 := by linear_combination h
          exact absurd this (by decide)
        have hS : ({a, a + 1, b, d} : Finset (ZMod 4)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ZMod.card]
          · simpa [Finset.mem_singleton] using hdb.symm
          · simp [hba1.symm, hda1.symm]
          · simp [ha1.symm, hba.symm, hda.symm]
        have hj_mem : j ∈ ({a, a + 1, b, d} : Finset (ZMod 4)) := by rw [hS]; exact Finset.mem_univ j
        simpa [hja, hja1, hjb] using hj_mem
  rcases hj_cases with rfl | rfl | rfl
  · rw [hja_eq]
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact mul_neg_of_neg_of_pos (neg_neg_of_pos h1) h1
    · exact mul_neg_of_pos_of_neg (neg_pos_of_neg h1) h1
  · rw [hja1_eq]
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact mul_neg_of_neg_of_pos (neg_neg_of_pos h1) h1
    · exact mul_neg_of_pos_of_neg (neg_pos_of_neg h1) h1
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_neg_of_neg_of_pos h2 h1
    · exact mul_neg_of_pos_of_neg h2 h1

private lemma mid_tilt_Rupert_aux {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD T24.SAT.s0x_S24 c U Dn) {u d : ℝ³}
    (hcell : ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn (u + ε • d))
    {a b : ZMod 4}
    (hpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt (fun i => x (c i)) (u + ε • d) a b)
    (hz : DepthSepZ (fun i => ⟪x (c i), u⟫) a b)
    (hW : ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), u⟫ ≠ 0 ∨
      ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), d⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hz_ev := FaceCircle.ev_depthSepZ d hz
  have hW_ev := ev_inner_ne_zero hW
  have hall := hcell.and (hpp.and (hz_ev.and hW_ev))
  obtain ⟨ε, hC, hppε, hzε, hWε⟩ := hall.exists
  exact isRupert_of_cellAt_depthSep_torque F hx (by norm_num) hc hcyc hC (depthSepAt_of hppε hzε) hWε

private lemma mid_tilt_Rupert {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD T24.SAT.s0x_S24 c U Dn) {p J v₁ v₂ : Fin 7} (hpJ : p ≠ J)
    (hp₁ : p ∈ T24.SAT.s0x_S24 6) (hp₂ : p ∈ T24.SAT.s0x_S24 7)
    (hJ₁ : J ∈ T24.SAT.s0x_S24 6) (hJ₂ : J ∈ T24.SAT.s0x_S24 7)
    (hv₁ : v₁ ∈ T24.SAT.s0x_S24 7) (hv₁' : v₁ ∉ T24.SAT.s0x_S24 6) (hv₂' : v₂ ∉ T24.SAT.s0x_S24 7)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, x J - x p⟫)
    (hD : ∀ t ∈ Dn, t ≠ 6 → t ≠ 7 → ⟪F.N t, x J - x p⟫ < 0)
    {a b d : ZMod 4} (hba : b ≠ a) (hba1 : b ≠ a + 1)
    (hda : d ≠ a) (hda1 : d ≠ a + 1) (hdb : d ≠ b)
    (hmatch1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (0 < det3 (x (c (a + 1)) - x (c a)) (x (c b) - x (c a))
          (x J - x p + ε • ((1 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) ∧
       det3 (x (c (a + 1)) - x (c a)) (x (c d) - x (c b))
          (x J - x p + ε • ((1 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) < 0) ∨
      (det3 (x (c (a + 1)) - x (c a)) (x (c b) - x (c a))
          (x J - x p + ε • ((1 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) < 0 ∧
       0 < det3 (x (c (a + 1)) - x (c a)) (x (c d) - x (c b))
          (x J - x p + ε • ((1 : ℝ) • (x v₁ - x p) + (x v₂ - x p)))))
    (hmatch2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (0 < det3 (x (c (a + 1)) - x (c a)) (x (c b) - x (c a))
          (x J - x p + ε • ((2 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) ∧
       det3 (x (c (a + 1)) - x (c a)) (x (c d) - x (c b))
          (x J - x p + ε • ((2 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) < 0) ∨
      (det3 (x (c (a + 1)) - x (c a)) (x (c b) - x (c a))
          (x J - x p + ε • ((2 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) < 0 ∧
       0 < det3 (x (c (a + 1)) - x (c a)) (x (c d) - x (c b))
          (x J - x p + ε • ((2 : ℝ) • (x v₁ - x p) + (x v₂ - x p)))))
    (hz : DepthSepZ (fun i => ⟪x (c i), x J - x p⟫) a b) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hJp : x J ≠ x p := fun h => hpJ (hx h).symm
  have hcell : ∀ l : ℝ, 0 < l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn ((x J - x p) + ε • (l • (x v₁ - x p) + (x v₂ - x p))) := by
    intro l hl
    refine ev_cellAt_tilt F (fun t ht => Or.inl (hU t ht)) (fun t ht => ?_)
    by_cases h6 : t = 6
    · subst h6
      refine Or.inr ⟨?_, evTilt_back₁ F hp₁ hv₁' v₂ hl⟩
      rw [F.inner_sub, F.zero _ _ hJ₁, F.zero _ _ hp₁, sub_zero]
    · by_cases h7 : t = 7
      · subst h7
        refine Or.inr ⟨?_, evTilt_back₂ F hp₂ v₁ hv₂' hl.le⟩
        rw [F.inner_sub, F.zero _ _ hJ₂, F.zero _ _ hp₂, sub_zero]
      · exact Or.inl (hD t ht h6 h7)
  have hpp1_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt (fun i => x (c i))
      ((x J - x p) + ε • ((1 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) a b :=
    hmatch1.mono fun _ h => parPairAt_of_det_sign hba hba1 hda hda1 hdb h
  have hpp2_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt (fun i => x (c i))
      ((x J - x p) + ε • ((2 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) a b :=
    hmatch2.mono fun _ h => parPairAt_of_det_sign hba hba1 hda hda1 hdb h
  obtain ⟨ε₁, hpp₁, _⟩ := (hpp1_ev.and self_mem_nhdsWithin).exists
  have hW0 : Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)) ≠ 0 :=
    @Wv_ne_zero_of_parPairAt 4 _ (by omega) (fun i => x (c i)) _ a b hpp₁
  obtain ⟨l, hl12, hW⟩ := exists_tilt_Wv_ne hW0 (fun hu h1 h2 =>
    eq_zero_of_perp_edgeFrame F hJp hp₁ hp₂ hJ₁ hJ₂ hv₁ hv₁' hv₂' hu h1 h2)
  rcases hl12 with hl1 | hl2
  · rw [hl1] at hW
    have hW1 : ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), x J - x p⟫ ≠ 0 ∨
        ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), (1 : ℝ) • (x v₁ - x p) + (x v₂ - x p)⟫ ≠ 0 := by
      simpa using hW
    exact mid_tilt_Rupert_aux F hc hcyc (hcell 1 zero_lt_one) hpp1_ev hz hW1
  · rw [hl2] at hW
    have hW2 : ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), x J - x p⟫ ≠ 0 ∨
        ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), (2 : ℝ) • (x v₁ - x p) + (x v₂ - x p)⟫ ≠ 0 := by
      simpa using hW
    exact mid_tilt_Rupert_aux F hc hcyc (hcell 2 (by norm_num)) hpp2_ev hz hW2

/-! ### Piercing contradiction & quad-rule case split -/

private lemma not_pierce_sep {x : Fin 7 → ℝ³} {u : ℝ³}
    (hpierce : ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • x 0 + a2 • x 2 + a3 • x 3 = m5 • x 5 + m6 • x 6) :
    ¬ ((⟪x 0, u⟫ < ⟪x 5, u⟫ ∧ ⟪x 2, u⟫ < ⟪x 5, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 5, u⟫ ∧
        ⟪x 0, u⟫ < ⟪x 6, u⟫ ∧ ⟪x 2, u⟫ < ⟪x 6, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 6, u⟫) ∨
       (⟪x 5, u⟫ < ⟪x 0, u⟫ ∧ ⟪x 5, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 5, u⟫ < ⟪x 3, u⟫ ∧
        ⟪x 6, u⟫ < ⟪x 0, u⟫ ∧ ⟪x 6, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 6, u⟫ < ⟪x 3, u⟫)) := by
  rcases hpierce with ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, heq⟩
  have hdot : a0 * ⟪x 0, u⟫ + a2 * ⟪x 2, u⟫ + a3 * ⟪x 3, u⟫ =
      m5 * ⟪x 5, u⟫ + m6 * ⟪x 6, u⟫ := by
    have h := congrArg (fun v => ⟪v, u⟫) heq
    simpa [inner_add_left, real_inner_smul_left] using h
  rintro (⟨h05, h25, h35, h06, h26, h36⟩ | ⟨h50, h52, h53, h60, h62, h63⟩)
  · have hL5 : a0 * ⟪x 0, u⟫ + a2 * ⟪x 2, u⟫ + a3 * ⟪x 3, u⟫ < ⟪x 5, u⟫ := by
      have : (a0 + a2 + a3) * ⟪x 5, u⟫ = ⟪x 5, u⟫ := by rw [hasum, one_mul]
      nlinarith
    have hL6 : a0 * ⟪x 0, u⟫ + a2 * ⟪x 2, u⟫ + a3 * ⟪x 3, u⟫ < ⟪x 6, u⟫ := by
      have : (a0 + a2 + a3) * ⟪x 6, u⟫ = ⟪x 6, u⟫ := by rw [hasum, one_mul]
      nlinarith
    have hR : a0 * ⟪x 0, u⟫ + a2 * ⟪x 2, u⟫ + a3 * ⟪x 3, u⟫ <
        m5 * ⟪x 5, u⟫ + m6 * ⟪x 6, u⟫ := by
      have : (m5 + m6) * (a0 * ⟪x 0, u⟫ + a2 * ⟪x 2, u⟫ + a3 * ⟪x 3, u⟫) =
          a0 * ⟪x 0, u⟫ + a2 * ⟪x 2, u⟫ + a3 * ⟪x 3, u⟫ := by rw [hmsum, one_mul]
      nlinarith
    linarith
  · have h5L : ⟪x 5, u⟫ < a0 * ⟪x 0, u⟫ + a2 * ⟪x 2, u⟫ + a3 * ⟪x 3, u⟫ := by
      have : (a0 + a2 + a3) * ⟪x 5, u⟫ = ⟪x 5, u⟫ := by rw [hasum, one_mul]
      nlinarith
    have h6L : ⟪x 6, u⟫ < a0 * ⟪x 0, u⟫ + a2 * ⟪x 2, u⟫ + a3 * ⟪x 3, u⟫ := by
      have : (a0 + a2 + a3) * ⟪x 6, u⟫ = ⟪x 6, u⟫ := by rw [hasum, one_mul]
      nlinarith
    have hR : m5 * ⟪x 5, u⟫ + m6 * ⟪x 6, u⟫ <
        a0 * ⟪x 0, u⟫ + a2 * ⟪x 2, u⟫ + a3 * ⟪x 3, u⟫ := by
      have : (m5 + m6) * (a0 * ⟪x 0, u⟫ + a2 * ⟪x 2, u⟫ + a3 * ⟪x 3, u⟫) =
          a0 * ⟪x 0, u⟫ + a2 * ⟪x 2, u⟫ + a3 * ⟪x 3, u⟫ := by rw [hmsum, one_mul]
      nlinarith
    linarith

private lemma ds_neg_of {p : ZMod 4 → ℝ³} {u : ℝ³} {a b : ZMod 4}
    (h : DepthSepZ (fun i => ⟪p i, u⟫) a b) : DepthSepZ (fun i => ⟪p i, -u⟫) a b := by
  have heq : (fun i => ⟪p i, -u⟫) = (fun i => -⟪p i, u⟫) := by ext i; simp [inner_neg_right]
  rw [heq]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; exact ⟨fun s hs1 hs2 => neg_lt_neg (h1 s hs1 hs2), fun s hs1 hs2 => neg_lt_neg (h2 s hs1 hs2)⟩
  · left; exact ⟨fun s hs1 hs2 => neg_lt_neg (h1 s hs1 hs2), fun s hs1 hs2 => neg_lt_neg (h2 s hs1 hs2)⟩

private def z4 (a b c d : ℝ) : ZMod 4 → ℝ := ![a, b, c, d]

private lemma ds03 {z0 z1 z2 z3 : ℝ}
    (h : (z3 < z0 ∧ z1 < z3 ∧ z2 < z3) ∨ (z0 < z3 ∧ z3 < z1 ∧ z3 < z2)) :
    DepthSepZ (z4 z0 z1 z2 z3) 0 3 := by
  have hv : ((0 - 3 : ZMod 4).val) = 1 := by decide
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s; simpa [z4, show (3 + 1 : ZMod 4) = 0 by decide] using h0
    · interval_cases s
      · simpa [z4, show (3 + 2 : ZMod 4) = 1 by decide] using h1
      · simpa [z4, show (3 + 3 : ZMod 4) = 2 by decide] using h2
  · right; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s; simpa [z4, show (3 + 1 : ZMod 4) = 0 by decide] using h0
    · interval_cases s
      · simpa [z4, show (3 + 2 : ZMod 4) = 1 by decide] using h1
      · simpa [z4, show (3 + 3 : ZMod 4) = 2 by decide] using h2

private lemma ds13 {z0 z1 z2 z3 : ℝ}
    (h : (z3 < z0 ∧ z3 < z1 ∧ z2 < z3) ∨ (z0 < z3 ∧ z1 < z3 ∧ z3 < z2)) :
    DepthSepZ (z4 z0 z1 z2 z3) 1 3 := by
  have hv : ((1 - 3 : ZMod 4).val) = 2 := by decide
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s
      · simpa [z4, show (3 + 1 : ZMod 4) = 0 by decide] using h0
      · simpa [z4, show (3 + 2 : ZMod 4) = 1 by decide] using h1
    · interval_cases s; simpa [z4, show (3 + 3 : ZMod 4) = 2 by decide] using h2
  · right; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s
      · simpa [z4, show (3 + 1 : ZMod 4) = 0 by decide] using h0
      · simpa [z4, show (3 + 2 : ZMod 4) = 1 by decide] using h1
    · interval_cases s; simpa [z4, show (3 + 3 : ZMod 4) = 2 by decide] using h2

private lemma ds20 {z0 z1 z2 z3 : ℝ}
    (h : (z0 < z1 ∧ z0 < z2 ∧ z3 < z0) ∨ (z1 < z0 ∧ z2 < z0 ∧ z0 < z3)) :
    DepthSepZ (z4 z0 z1 z2 z3) 2 0 := by
  have hv : ((2 - 0 : ZMod 4).val) = 2 := by decide
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s
      · simpa [z4, show (0 + 1 : ZMod 4) = 1 by decide] using h1
      · simpa [z4, show (0 + 2 : ZMod 4) = 2 by decide] using h2
    · interval_cases s; simpa [z4, show (0 + 3 : ZMod 4) = 3 by decide] using h3
  · right; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s
      · simpa [z4, show (0 + 1 : ZMod 4) = 1 by decide] using h1
      · simpa [z4, show (0 + 2 : ZMod 4) = 2 by decide] using h2
    · interval_cases s; simpa [z4, show (0 + 3 : ZMod 4) = 3 by decide] using h3

private lemma ds32 {z0 z1 z2 z3 : ℝ}
    (h : (z2 < z3 ∧ z0 < z2 ∧ z1 < z2) ∨ (z3 < z2 ∧ z2 < z0 ∧ z2 < z1)) :
    DepthSepZ (z4 z0 z1 z2 z3) 3 2 := by
  have hv : ((3 - 2 : ZMod 4).val) = 1 := by decide
  rcases h with ⟨h3, h0, h1⟩ | ⟨h3, h0, h1⟩
  · left; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s; simpa [z4, show (2 + 1 : ZMod 4) = 3 by decide] using h3
    · interval_cases s
      · simpa [z4, show (2 + 2 : ZMod 4) = 0 by decide] using h0
      · simpa [z4, show (2 + 3 : ZMod 4) = 1 by decide] using h1
  · right; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s; simpa [z4, show (2 + 1 : ZMod 4) = 3 by decide] using h3
    · interval_cases s
      · simpa [z4, show (2 + 2 : ZMod 4) = 0 by decide] using h0
      · simpa [z4, show (2 + 3 : ZMod 4) = 1 by decide] using h1

private lemma ds02 {z0 z1 z2 z3 : ℝ}
    (h : (z2 < z3 ∧ z2 < z0 ∧ z1 < z2) ∨ (z3 < z2 ∧ z0 < z2 ∧ z2 < z1)) :
    DepthSepZ (z4 z0 z1 z2 z3) 0 2 := by
  have hv : ((0 - 2 : ZMod 4).val) = 2 := by decide
  rcases h with ⟨h3, h0, h1⟩ | ⟨h3, h0, h1⟩
  · left; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s
      · simpa [z4, show (2 + 1 : ZMod 4) = 3 by decide] using h3
      · simpa [z4, show (2 + 2 : ZMod 4) = 0 by decide] using h0
    · interval_cases s; simpa [z4, show (2 + 3 : ZMod 4) = 1 by decide] using h1
  · right; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s
      · simpa [z4, show (2 + 1 : ZMod 4) = 3 by decide] using h3
      · simpa [z4, show (2 + 2 : ZMod 4) = 0 by decide] using h0
    · interval_cases s; simpa [z4, show (2 + 3 : ZMod 4) = 1 by decide] using h1

private lemma ds10 {z0 z1 z2 z3 : ℝ}
    (h : (z0 < z1 ∧ z2 < z0 ∧ z3 < z0) ∨ (z1 < z0 ∧ z0 < z2 ∧ z0 < z3)) :
    DepthSepZ (z4 z0 z1 z2 z3) 1 0 := by
  have hv : ((1 - 0 : ZMod 4).val) = 1 := by decide
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s; simpa [z4, show (0 + 1 : ZMod 4) = 1 by decide] using h1
    · interval_cases s
      · simpa [z4, show (0 + 2 : ZMod 4) = 2 by decide] using h2
      · simpa [z4, show (0 + 3 : ZMod 4) = 3 by decide] using h3
  · right; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s; simpa [z4, show (0 + 1 : ZMod 4) = 1 by decide] using h1
    · interval_cases s
      · simpa [z4, show (0 + 2 : ZMod 4) = 2 by decide] using h2
      · simpa [z4, show (0 + 3 : ZMod 4) = 3 by decide] using h3

private lemma ds21 {z0 z1 z2 z3 : ℝ}
    (h : (z1 < z2 ∧ z3 < z1 ∧ z0 < z1) ∨ (z2 < z1 ∧ z1 < z3 ∧ z1 < z0)) :
    DepthSepZ (z4 z0 z1 z2 z3) 2 1 := by
  have hv : ((2 - 1 : ZMod 4).val) = 1 := by decide
  rcases h with ⟨h2, h3, h0⟩ | ⟨h2, h3, h0⟩
  · left; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s; simpa [z4, show (1 + 1 : ZMod 4) = 2 by decide] using h2
    · interval_cases s
      · simpa [z4, show (1 + 2 : ZMod 4) = 3 by decide] using h3
      · simpa [z4, show (1 + 3 : ZMod 4) = 0 by decide] using h0
  · right; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s; simpa [z4, show (1 + 1 : ZMod 4) = 2 by decide] using h2
    · interval_cases s
      · simpa [z4, show (1 + 2 : ZMod 4) = 3 by decide] using h3
      · simpa [z4, show (1 + 3 : ZMod 4) = 0 by decide] using h0

private lemma ds31 {z0 z1 z2 z3 : ℝ}
    (h : (z1 < z2 ∧ z1 < z3 ∧ z0 < z1) ∨ (z2 < z1 ∧ z3 < z1 ∧ z1 < z0)) :
    DepthSepZ (z4 z0 z1 z2 z3) 3 1 := by
  have hv : ((3 - 1 : ZMod 4).val) = 2 := by decide
  rcases h with ⟨h2, h3, h0⟩ | ⟨h2, h3, h0⟩
  · left; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s
      · simpa [z4, show (1 + 1 : ZMod 4) = 2 by decide] using h2
      · simpa [z4, show (1 + 2 : ZMod 4) = 3 by decide] using h3
    · interval_cases s; simpa [z4, show (1 + 3 : ZMod 4) = 0 by decide] using h0
  · right; rw [hv]; refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs4 => ?_⟩
    · interval_cases s
      · simpa [z4, show (1 + 1 : ZMod 4) = 2 by decide] using h2
      · simpa [z4, show (1 + 2 : ZMod 4) = 3 by decide] using h3
    · interval_cases s; simpa [z4, show (1 + 3 : ZMod 4) = 0 by decide] using h0

private lemma quad_cover_P1 {z0 z5 z6 z2 z3 : ℝ}
    (hz23 : z2 < z3)
    (h05 : z0 ≠ z5) (h06 : z0 ≠ z6) (h02 : z0 ≠ z2) (h03 : z0 ≠ z3)
    (h56 : z5 ≠ z6) (h52 : z5 ≠ z2) (h53 : z5 ≠ z3) (h62 : z6 ≠ z2) (h63 : z6 ≠ z3)
    (hnp : ¬ ((z0 < z5 ∧ z2 < z5 ∧ z3 < z5 ∧ z0 < z6 ∧ z2 < z6 ∧ z3 < z6) ∨
              (z5 < z0 ∧ z5 < z2 ∧ z5 < z3 ∧ z6 < z0 ∧ z6 < z2 ∧ z6 < z3))) :
    DepthSepZ (z4 z0 z5 z3 z6) 0 3 ∨ DepthSepZ (z4 z0 z5 z3 z6) 1 3 ∨
    DepthSepZ (z4 z0 z5 z3 z6) 2 0 ∨ DepthSepZ (z4 z0 z5 z3 z6) 3 2 ∨
    DepthSepZ (z4 z0 z5 z2 z6) 0 3 ∨ DepthSepZ (z4 z0 z5 z2 z6) 1 3 ∨
    DepthSepZ (z4 z0 z5 z2 z6) 2 0 ∨ DepthSepZ (z4 z0 z5 z2 z6) 3 2 := by
  rcases lt_or_gt_of_ne h06 with h06' | h60' <;>
    rcases lt_or_gt_of_ne h56 with h56' | h65'
  · rcases lt_or_gt_of_ne h63 with h63' | h36'
    · exact Or.inr (Or.inl (ds13 (Or.inr ⟨h06', h56', h63'⟩)))
    · rcases lt_or_gt_of_ne h03 with h03' | h30' <;>
        rcases lt_or_gt_of_ne h53 with h53' | h35'
      · exact Or.inr (Or.inr (Or.inr (Or.inl (ds32 (Or.inl ⟨h36', h03', h53'⟩)))))
      · rcases lt_or_gt_of_ne h05 with h05' | h50'
        · exfalso; exact hnp (Or.inl ⟨h05', by linarith, h35', h06', by linarith, h36'⟩)
        · exfalso; linarith
      · rcases lt_or_gt_of_ne h05 with h05' | h50'
        · exfalso; linarith
        · exact Or.inr (Or.inr (Or.inl (ds20 (Or.inr ⟨h50', h30', h06'⟩))))
      · rcases lt_or_gt_of_ne h05 with h05' | h50'
        · exfalso; exact hnp (Or.inl ⟨h05', by linarith, h35', h06', by linarith, h36'⟩)
        · exact Or.inr (Or.inr (Or.inl (ds20 (Or.inr ⟨h50', h30', h06'⟩))))
  · rcases lt_or_gt_of_ne h63 with h63' | h36'
    · exact Or.inl (ds03 (Or.inr ⟨h06', h65', h63'⟩))
    · rcases lt_or_gt_of_ne h62 with h62' | h26'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds03 (Or.inr ⟨h06', h65', h62'⟩))))))
      · exfalso; exact hnp (Or.inl ⟨by linarith, by linarith, by linarith, h06', h26', h36'⟩)
  · rcases lt_or_gt_of_ne h62 with h62' | h26'
    · exfalso; exact hnp (Or.inr ⟨by linarith, by linarith, by linarith, h60', h62', by linarith⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds03 (Or.inl ⟨h60', h56', h26'⟩))))))
  · rcases lt_or_gt_of_ne h62 with h62' | h26'
    · rcases lt_or_gt_of_ne h05 with h05' | h50'
      · rcases lt_or_gt_of_ne h02 with h02' | h20'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds20 (Or.inl ⟨h05', h02', h60'⟩))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ds32 (Or.inr ⟨h62', h20', by linarith⟩))))))))
      · rcases lt_or_gt_of_ne h52 with h52' | h25'
        · rcases lt_or_gt_of_ne h53 with h53' | h35'
          · exfalso; exact hnp (Or.inr ⟨h50', h52', h53', h60', h62', by linarith⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (ds32 (Or.inr ⟨by linarith, by linarith, h35'⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ds32 (Or.inr ⟨h62', by linarith, h25'⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds13 (Or.inl ⟨h60', h65', h26'⟩)))))))

private lemma quad_cover_P2 {z0 z5 z6 z2 z3 : ℝ}
    (hz23 : z2 < z3)
    (h05 : z0 ≠ z5) (h06 : z0 ≠ z6) (h02 : z0 ≠ z2) (h03 : z0 ≠ z3)
    (h56 : z5 ≠ z6) (h52 : z5 ≠ z2) (h53 : z5 ≠ z3) (h62 : z6 ≠ z2) (h63 : z6 ≠ z3)
    (hnp : ¬ ((z0 < z5 ∧ z2 < z5 ∧ z3 < z5 ∧ z0 < z6 ∧ z2 < z6 ∧ z3 < z6) ∨
              (z5 < z0 ∧ z5 < z2 ∧ z5 < z3 ∧ z6 < z0 ∧ z6 < z2 ∧ z6 < z3))) :
    DepthSepZ (z4 z0 z5 z3 z6) 0 3 ∨ DepthSepZ (z4 z0 z5 z3 z6) 1 0 ∨
    DepthSepZ (z4 z0 z5 z3 z6) 2 0 ∨ DepthSepZ (z4 z0 z5 z3 z6) 3 1 ∨
    DepthSepZ (z4 z0 z5 z2 z6) 0 3 ∨ DepthSepZ (z4 z0 z5 z2 z6) 1 0 ∨
    DepthSepZ (z4 z0 z5 z2 z6) 2 0 ∨ DepthSepZ (z4 z0 z5 z2 z6) 3 1 := by
  rcases lt_or_gt_of_ne h05 with h05_lt | h05_gt
  · rcases lt_or_gt_of_ne h02 with h02_lt | h02_gt
    · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
      · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
            · exact Or.inr (Or.inr (Or.inr (Or.inl (ds31 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
            · exact Or.inl (ds03 (Or.inr ⟨by linarith, by linarith, by linarith⟩))
          · exact Or.inl (ds03 (Or.inr ⟨by linarith, by linarith, by linarith⟩))
        · exact Or.inr (Or.inr (Or.inl (ds20 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
      · rcases lt_or_gt_of_ne h63 with h63_lt | h63_gt
        · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
          · exact Or.inr (Or.inr (Or.inr (Or.inl (ds31 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
          · exact Or.inl (ds03 (Or.inr ⟨by linarith, by linarith, by linarith⟩))
        · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
          · exact Or.inr (Or.inr (Or.inr (Or.inl (ds31 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
          · exfalso; exact hnp (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
      · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
        · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
          · exact Or.inr (Or.inr (Or.inr (Or.inl (ds31 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
          · exfalso; exact hnp (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
        · rcases lt_or_gt_of_ne h63 with h63_lt | h63_gt
          · exact Or.inl (ds03 (Or.inr ⟨by linarith, by linarith, by linarith⟩))
          · exfalso; exact hnp (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds10 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))))
  · rcases lt_or_gt_of_ne h03 with h03_lt | h03_gt
    · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
      · exact Or.inr (Or.inl (ds10 (Or.inr ⟨by linarith, by linarith, by linarith⟩)))
      · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
        · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
          · exfalso; exact hnp (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds03 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))))
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · exfalso; exact hnp (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ds31 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
    · rcases lt_or_gt_of_ne h63 with h63_lt | h63_gt
      · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · exfalso; exact hnp (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ds31 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
        · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds03 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ds31 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
      · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
        · exact Or.inr (Or.inr (Or.inl (ds20 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))
        · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
          · exact Or.inl (ds03 (Or.inl ⟨by linarith, by linarith, by linarith⟩))
          · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
            · exact Or.inl (ds03 (Or.inl ⟨by linarith, by linarith, by linarith⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (ds31 (Or.inr ⟨by linarith, by linarith, by linarith⟩)))))

private lemma quad_cover_P3 {z0 z5 z6 z2 z3 : ℝ}
    (hz23 : z2 < z3)
    (h05 : z0 ≠ z5) (h06 : z0 ≠ z6) (h02 : z0 ≠ z2) (h03 : z0 ≠ z3)
    (h56 : z5 ≠ z6) (h52 : z5 ≠ z2) (h53 : z5 ≠ z3) (h62 : z6 ≠ z2) (h63 : z6 ≠ z3)
    (hnp : ¬ ((z0 < z5 ∧ z2 < z5 ∧ z3 < z5 ∧ z0 < z6 ∧ z2 < z6 ∧ z3 < z6) ∨
              (z5 < z0 ∧ z5 < z2 ∧ z5 < z3 ∧ z6 < z0 ∧ z6 < z2 ∧ z6 < z3))) :
    DepthSepZ (z4 z0 z5 z3 z6) 0 2 ∨ DepthSepZ (z4 z0 z5 z3 z6) 1 0 ∨
    DepthSepZ (z4 z0 z5 z3 z6) 2 1 ∨ DepthSepZ (z4 z0 z5 z3 z6) 3 1 ∨
    DepthSepZ (z4 z0 z5 z2 z6) 0 2 ∨ DepthSepZ (z4 z0 z5 z2 z6) 1 0 ∨
    DepthSepZ (z4 z0 z5 z2 z6) 2 1 ∨ DepthSepZ (z4 z0 z5 z2 z6) 3 1 := by
  rcases lt_or_gt_of_ne h05 with h05_lt | h05_gt
  · rcases lt_or_gt_of_ne h02 with h02_lt | h02_gt
    · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
      · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
            · exact Or.inr (Or.inr (Or.inr (Or.inl (ds31 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
            · exact Or.inr (Or.inr (Or.inl (ds21 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds02 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · exact Or.inr (Or.inr (Or.inl (ds21 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds02 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))
      · rcases lt_or_gt_of_ne h63 with h63_lt | h63_gt
        · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
          · exact Or.inr (Or.inr (Or.inr (Or.inl (ds31 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
          · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
            · exact Or.inr (Or.inr (Or.inl (ds21 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
            · exact Or.inl (ds02 (Or.inr ⟨by linarith, by linarith, by linarith⟩))
        · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
          · exact Or.inr (Or.inr (Or.inr (Or.inl (ds31 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
          · exfalso; exact hnp (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
      · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
        · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
          · exact Or.inr (Or.inr (Or.inr (Or.inl (ds31 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
          · exfalso; exact hnp (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
        · rcases lt_or_gt_of_ne h63 with h63_lt | h63_gt
          · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
            · exact Or.inr (Or.inr (Or.inl (ds21 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
            · exact Or.inl (ds02 (Or.inr ⟨by linarith, by linarith, by linarith⟩))
          · exfalso; exact hnp (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds10 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))))
  · rcases lt_or_gt_of_ne h03 with h03_lt | h03_gt
    · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
      · exact Or.inr (Or.inl (ds10 (Or.inr ⟨by linarith, by linarith, by linarith⟩)))
      · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
        · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
          · exfalso; exact hnp (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds02 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds21 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · exfalso; exact hnp (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ds31 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
    · rcases lt_or_gt_of_ne h63 with h63_lt | h63_gt
      · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · exfalso; exact hnp (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ds31 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
        · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
          · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds02 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds21 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ds31 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
      · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · exact Or.inl (ds02 (Or.inl ⟨by linarith, by linarith, by linarith⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds21 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
        · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
          · exact Or.inl (ds02 (Or.inl ⟨by linarith, by linarith, by linarith⟩))
          · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
            · exact Or.inr (Or.inr (Or.inl (ds21 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (ds31 (Or.inr ⟨by linarith, by linarith, by linarith⟩)))))

private lemma quad_cover_P4 {z0 z5 z6 z2 z3 : ℝ}
    (hz23 : z2 < z3)
    (h05 : z0 ≠ z5) (h06 : z0 ≠ z6) (h02 : z0 ≠ z2) (h03 : z0 ≠ z3)
    (h56 : z5 ≠ z6) (h52 : z5 ≠ z2) (h53 : z5 ≠ z3) (h62 : z6 ≠ z2) (h63 : z6 ≠ z3)
    (hnp : ¬ ((z0 < z5 ∧ z2 < z5 ∧ z3 < z5 ∧ z0 < z6 ∧ z2 < z6 ∧ z3 < z6) ∨
              (z5 < z0 ∧ z5 < z2 ∧ z5 < z3 ∧ z6 < z0 ∧ z6 < z2 ∧ z6 < z3))) :
    DepthSepZ (z4 z0 z5 z3 z6) 0 2 ∨ DepthSepZ (z4 z0 z5 z3 z6) 1 3 ∨
    DepthSepZ (z4 z0 z5 z3 z6) 2 1 ∨ DepthSepZ (z4 z0 z5 z3 z6) 3 2 ∨
    DepthSepZ (z4 z0 z5 z2 z6) 0 2 ∨ DepthSepZ (z4 z0 z5 z2 z6) 1 3 ∨
    DepthSepZ (z4 z0 z5 z2 z6) 2 1 ∨ DepthSepZ (z4 z0 z5 z2 z6) 3 2 := by
  rcases lt_or_gt_of_ne h05 with h05_lt | h05_gt
  · rcases lt_or_gt_of_ne h02 with h02_lt | h02_gt
    · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
      · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
            · exact Or.inr (Or.inl (ds13 (Or.inr ⟨by linarith, by linarith, by linarith⟩)))
            · exact Or.inr (Or.inr (Or.inl (ds21 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds02 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · exact Or.inr (Or.inr (Or.inl (ds21 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds02 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))
      · rcases lt_or_gt_of_ne h63 with h63_lt | h63_gt
        · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
          · exact Or.inr (Or.inl (ds13 (Or.inr ⟨by linarith, by linarith, by linarith⟩)))
          · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
            · exact Or.inr (Or.inr (Or.inl (ds21 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
            · exact Or.inl (ds02 (Or.inr ⟨by linarith, by linarith, by linarith⟩))
        · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
          · exact Or.inr (Or.inr (Or.inr (Or.inl (ds32 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
          · exfalso; exact hnp (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
      · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
        · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
          · rcases lt_or_gt_of_ne h63 with h63_lt | h63_gt
            · exact Or.inr (Or.inl (ds13 (Or.inr ⟨by linarith, by linarith, by linarith⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (ds32 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
          · exfalso; exact hnp (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
        · rcases lt_or_gt_of_ne h63 with h63_lt | h63_gt
          · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
            · exact Or.inr (Or.inr (Or.inl (ds21 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
            · exact Or.inl (ds02 (Or.inr ⟨by linarith, by linarith, by linarith⟩))
          · exfalso; exact hnp (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
      · rcases lt_or_gt_of_ne h03 with h03_lt | h03_gt
        · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
          · exact Or.inr (Or.inr (Or.inl (ds21 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
          · exact Or.inl (ds02 (Or.inr ⟨by linarith, by linarith, by linarith⟩))
        · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
          · exact Or.inr (Or.inr (Or.inr (Or.inl (ds32 (Or.inr ⟨by linarith, by linarith, by linarith⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds13 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))))
  · rcases lt_or_gt_of_ne h03 with h03_lt | h03_gt
    · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
      · rcases lt_or_gt_of_ne h02 with h02_lt | h02_gt
        · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
          · exact Or.inr (Or.inl (ds13 (Or.inr ⟨by linarith, by linarith, by linarith⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ds32 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))))))
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds02 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds21 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
      · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
        · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
          · exfalso; exact hnp (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds02 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds21 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · exfalso; exact hnp (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ds32 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds13 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))))
    · rcases lt_or_gt_of_ne h63 with h63_lt | h63_gt
      · rcases lt_or_gt_of_ne h62 with h62_lt | h62_gt
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · exfalso; exact hnp (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ds32 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
        · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
          · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds02 (Or.inl ⟨by linarith, by linarith, by linarith⟩))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds21 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds13 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))))
      · rcases lt_or_gt_of_ne h06 with h06_lt | h06_gt
        · rcases lt_or_gt_of_ne h52 with h52_lt | h52_gt
          · exact Or.inl (ds02 (Or.inl ⟨by linarith, by linarith, by linarith⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ds21 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))))
        · rcases lt_or_gt_of_ne h53 with h53_lt | h53_gt
          · exact Or.inl (ds02 (Or.inl ⟨by linarith, by linarith, by linarith⟩))
          · rcases lt_or_gt_of_ne h56 with h56_lt | h56_gt
            · exact Or.inr (Or.inr (Or.inl (ds21 (Or.inr ⟨by linarith, by linarith, by linarith⟩))))
            · exact Or.inr (Or.inl (ds13 (Or.inl ⟨by linarith, by linarith, by linarith⟩)))

set_option maxHeartbeats 800000 in
/-- **Part B (`isRupert_mid_quad`)**: in the middle piece (`b₃ > 1`, `g > 0`), `hs1 ≠ 0`,
`hs2 ≠ 0`, segment `[x 5, x 6]` piercing triangle `[x 0, x 2, x 3]`, and pairwise distinct
depths at `u = x 3 - x 2` (for the 9 pairs other than `{2, 3}`) imply `IsRupert (univ.image x)`. -/
theorem isRupert_mid_quad {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE' : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hs1 : det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) ≠ 0)
    (hs2 : det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) ≠ 0)
    (hpierce : ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • x 0 + a2 • x 2 + a3 • x 3 = m5 • x 5 + m6 • x 6)
    (hdist : ∀ i ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) →
      ⟪x i - x j, x 3 - x 2⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  let u : ℝ³ := x 3 - x 2
  let z : Fin 7 → ℝ := fun i => ⟪x i, u⟫
  have hne : ∀ i ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) → z i ≠ z j := by
    intro i hi j hj hij h23 h32 heq
    apply hdist i hi j hj hij h23 h32
    rw [inner_sub_left]; exact sub_eq_zero.mpr heq
  have hz23 : z 2 < z 3 := by
    have hx32 : x 3 ≠ x 2 := fun h => absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)
    have hpos : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hx32)
    dsimp [z, u]; rw [inner_sub_left] at hpos; linarith
  have hnp := not_pierce_sep (u := u) hpierce
  have hB32 : 0 < ⟪F.N 1, x 2 - x 3⟫ := by
    have : x 2 - x 3 = -u := by dsimp [u]; abel
    rw [this, inner_neg_right]; exact neg_pos.mpr hB'
  have hE32 : ⟪F.N 4, x 2 - x 3⟫ < 0 := by
    have : x 2 - x 3 = -u := by dsimp [u]; abel
    rw [this, inner_neg_right]; exact neg_lt_zero.mpr hE'
  have hU23 : ∀ t ∈ U23, 0 < ⟪F.N t, x 3 - x 2⟫ := fun t ht => by
    simp only [U23, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact up_of_mem_not_mem F 3 (by decide) (by decide)
    · exact hE'
    · exact up_of_mem_not_mem F 8 (by decide) (by decide)
  have hD23 : ∀ t ∈ Dn23, t ≠ 6 → t ≠ 7 → ⟪F.N t, x 3 - x 2⟫ < 0 := fun t ht h6 h7 => by
    simp only [Dn23, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dn_of_mem_not_mem F 0 (by decide) (by decide)
    · exact hB'
    · exact dn_of_mem_not_mem F 2 (by decide) (by decide)
    · exact dn_of_mem_not_mem F 5 (by decide) (by decide)
    · exact absurd rfl h6
    · exact absurd rfl h7
  have hU32 : ∀ t ∈ U32, 0 < ⟪F.N t, x 2 - x 3⟫ := fun t ht => by
    simp only [U32, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact up_of_mem_not_mem F 0 (by decide) (by decide)
    · exact hB32
    · exact up_of_mem_not_mem F 2 (by decide) (by decide)
    · exact up_of_mem_not_mem F 5 (by decide) (by decide)
  have hD32 : ∀ t ∈ Dn32, t ≠ 6 → t ≠ 7 → ⟪F.N t, x 2 - x 3⟫ < 0 := fun t ht h6 h7 => by
    simp only [Dn32, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact dn_of_mem_not_mem F 3 (by decide) (by decide)
    · exact hE32
    · exact absurd rfl h6
    · exact absurd rfl h7
    · exact dn_of_mem_not_mem F 8 (by decide) (by decide)
  have hcell23 : ∀ l : ℝ, 0 < l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U23 Dn23 ((x 3 - x 2) + ε • (l • (x 6 - x 2) + (x 5 - x 2))) := by
    intro l hl
    refine ev_cellAt_tilt F (fun t ht => Or.inl (hU23 t ht)) (fun t ht => ?_)
    by_cases h6 : t = 6
    · subst h6; refine Or.inr ⟨?_, evTilt_back₁ F (by decide) (by decide) 5 hl⟩
      rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
    · by_cases h7 : t = 7
      · subst h7; refine Or.inr ⟨?_, evTilt_back₂ F (by decide) 6 (by decide) hl.le⟩
        rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
      · exact Or.inl (hD23 t ht h6 h7)
  have hcell32 : ∀ l : ℝ, 0 < l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U32 Dn32 ((x 2 - x 3) + ε • (l • (x 6 - x 3) + (x 0 - x 3))) := by
    intro l hl
    refine ev_cellAt_tilt F (fun t ht => Or.inl (hU32 t ht)) (fun t ht => ?_)
    by_cases h6 : t = 6
    · subst h6; refine Or.inr ⟨?_, evTilt_back₁ F (by decide) (by decide) 0 hl⟩
      rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
    · by_cases h7 : t = 7
      · subst h7; refine Or.inr ⟨?_, evTilt_back₂ F (by decide) 6 (by decide) hl.le⟩
        rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
      · exact Or.inl (hD32 t ht h6 h7)
  have hsign23 := cell_rim_dets_same_two F inj_cQuad23 cyc_cQuad23 (hcell23 1 zero_lt_one) (hcell23 2 (by norm_num))
  have hsign32 := cell_rim_dets_same_two F inj_cQuad32 cyc_cQuad32 (hcell32 1 zero_lt_one) (hcell32 2 (by norm_num))
  -- Distinctness hypotheses
  have h05 := hne 0 (by decide) 5 (by decide) (by decide) (by decide) (by decide)
  have h06 := hne 0 (by decide) 6 (by decide) (by decide) (by decide) (by decide)
  have h02 := hne 0 (by decide) 2 (by decide) (by decide) (by decide) (by decide)
  have h03 := hne 0 (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  have h56 := hne 5 (by decide) 6 (by decide) (by decide) (by decide) (by decide)
  have h52 := hne 5 (by decide) 2 (by decide) (by decide) (by decide) (by decide)
  have h53 := hne 5 (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  have h62 := hne 6 (by decide) 2 (by decide) (by decide) (by decide) (by decide)
  have h63 := hne 6 (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  -- Helper to dispatch a single `(a, b, d)` at view 23 given `det3 E (p d - p b) (x 3 - x 2)` sign
  -- matching `hsign23`
  let go23 : ∀ {a b d : ZMod 4}, b ≠ a → b ≠ a + 1 → d ≠ a → d ≠ a + 1 → d ≠ b →
      DepthSepZ (z4 (z 0) (z 5) (z 3) (z 6)) a b →
      (det3 (x (cQuad23 (a + 1)) - x (cQuad23 a)) (x (cQuad23 d) - x (cQuad23 b)) (x 3 - x 2) < 0 ∧
        ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad23 i → q ≠ cQuad23 (i + 1) →
          0 < det3 (x (cQuad23 (i + 1)) - x (cQuad23 i)) (x q - x (cQuad23 i))
            ((x 3 - x 2) + ε • ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)))) ∧
         (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad23 i → q ≠ cQuad23 (i + 1) →
          0 < det3 (x (cQuad23 (i + 1)) - x (cQuad23 i)) (x q - x (cQuad23 i))
            ((x 3 - x 2) + ε • ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)))))) ∨
      (0 < det3 (x (cQuad23 (a + 1)) - x (cQuad23 a)) (x (cQuad23 d) - x (cQuad23 b)) (x 3 - x 2) ∧
        ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad23 i → q ≠ cQuad23 (i + 1) →
          det3 (x (cQuad23 (i + 1)) - x (cQuad23 i)) (x q - x (cQuad23 i))
            ((x 3 - x 2) + ε • ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) < 0) ∧
         (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad23 i → q ≠ cQuad23 (i + 1) →
          det3 (x (cQuad23 (i + 1)) - x (cQuad23 i)) (x q - x (cQuad23 i))
            ((x 3 - x 2) + ε • ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2))) < 0))) →
      IsRupert (univ.image x) := by
    intro a b d hba hba1 hda hda1 hdb hz23' hok
    have hz' : DepthSepZ (fun i => ⟪x (cQuad23 i), x 3 - x 2⟫) a b := by
      have heq : (fun i => ⟪x (cQuad23 i), x 3 - x 2⟫) = z4 (z 0) (z 5) (z 3) (z 6) := by
        ext i; fin_cases i <;> rfl
      rw [heq]; exact hz23'
    have hcb : cQuad23 b ≠ cQuad23 a := fun h => hba (inj_cQuad23 h)
    have hcb1 : cQuad23 b ≠ cQuad23 (a + 1) := fun h => hba1 (inj_cQuad23 h)
    rcases hok with ⟨hneg, hr1, hr2⟩ | ⟨hpos, hr1, hr2⟩
    · refine mid_tilt_Rupert F inj_cQuad23 cyc_cQuad23 (p := 2) (J := 3) (v₁ := 6) (v₂ := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hU23 hD23 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and (ev_det3_sign_of_neg hneg)).mono fun ε ⟨hp, hn⟩ =>
          Or.inl ⟨hp a (cQuad23 b) hcb hcb1, hn⟩
      · exact (hr2.and (ev_det3_sign_of_neg hneg)).mono fun ε ⟨hp, hn⟩ =>
          Or.inl ⟨hp a (cQuad23 b) hcb hcb1, hn⟩
    · refine mid_tilt_Rupert F inj_cQuad23 cyc_cQuad23 (p := 2) (J := 3) (v₁ := 6) (v₂ := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hU23 hD23 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and (ev_det3_sign_of_pos hpos)).mono fun ε ⟨hn, hp⟩ =>
          Or.inr ⟨hn a (cQuad23 b) hcb hcb1, hp⟩
      · exact (hr2.and (ev_det3_sign_of_pos hpos)).mono fun ε ⟨hn, hp⟩ =>
          Or.inr ⟨hn a (cQuad23 b) hcb hcb1, hp⟩
  let go32 : ∀ {a b d : ZMod 4}, b ≠ a → b ≠ a + 1 → d ≠ a → d ≠ a + 1 → d ≠ b →
      DepthSepZ (z4 (z 0) (z 5) (z 2) (z 6)) a b →
      (det3 (x (cQuad32 (a + 1)) - x (cQuad32 a)) (x (cQuad32 d) - x (cQuad32 b)) (x 2 - x 3) < 0 ∧
        ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad32 i → q ≠ cQuad32 (i + 1) →
          0 < det3 (x (cQuad32 (i + 1)) - x (cQuad32 i)) (x q - x (cQuad32 i))
            ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 0 - x 3)))) ∧
         (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad32 i → q ≠ cQuad32 (i + 1) →
          0 < det3 (x (cQuad32 (i + 1)) - x (cQuad32 i)) (x q - x (cQuad32 i))
            ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 0 - x 3)))))) ∨
      (0 < det3 (x (cQuad32 (a + 1)) - x (cQuad32 a)) (x (cQuad32 d) - x (cQuad32 b)) (x 2 - x 3) ∧
        ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad32 i → q ≠ cQuad32 (i + 1) →
          det3 (x (cQuad32 (i + 1)) - x (cQuad32 i)) (x q - x (cQuad32 i))
            ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 0 - x 3))) < 0) ∧
         (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cQuad32 i → q ≠ cQuad32 (i + 1) →
          det3 (x (cQuad32 (i + 1)) - x (cQuad32 i)) (x q - x (cQuad32 i))
            ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 0 - x 3))) < 0))) →
      IsRupert (univ.image x) := by
    intro a b d hba hba1 hda hda1 hdb hz32' hok
    have hz' : DepthSepZ (fun i => ⟪x (cQuad32 i), x 2 - x 3⟫) a b := by
      have hsub : x 2 - x 3 = -u := by dsimp [u]; abel
      rw [hsub]
      refine ds_neg_of ?_
      have heq : (fun i => ⟪x (cQuad32 i), u⟫) = z4 (z 0) (z 5) (z 2) (z 6) := by
        ext i; fin_cases i <;> rfl
      rw [heq]; exact hz32'
    have hcb : cQuad32 b ≠ cQuad32 a := fun h => hba (inj_cQuad32 h)
    have hcb1 : cQuad32 b ≠ cQuad32 (a + 1) := fun h => hba1 (inj_cQuad32 h)
    rcases hok with ⟨hneg, hr1, hr2⟩ | ⟨hpos, hr1, hr2⟩
    · refine mid_tilt_Rupert F inj_cQuad32 cyc_cQuad32 (p := 3) (J := 2) (v₁ := 6) (v₂ := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hU32 hD32 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and (ev_det3_sign_of_neg hneg)).mono fun ε ⟨hp, hn⟩ =>
          Or.inl ⟨hp a (cQuad32 b) hcb hcb1, hn⟩
      · exact (hr2.and (ev_det3_sign_of_neg hneg)).mono fun ε ⟨hp, hn⟩ =>
          Or.inl ⟨hp a (cQuad32 b) hcb hcb1, hn⟩
    · refine mid_tilt_Rupert F inj_cQuad32 cyc_cQuad32 (p := 3) (J := 2) (v₁ := 6) (v₂ := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hU32 hD32 hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and (ev_det3_sign_of_pos hpos)).mono fun ε ⟨hn, hp⟩ =>
          Or.inr ⟨hn a (cQuad32 b) hcb hcb1, hp⟩
      · exact (hr2.and (ev_det3_sign_of_pos hpos)).mono fun ε ⟨hn, hp⟩ =>
          Or.inr ⟨hn a (cQuad32 b) hcb hcb1, hp⟩
  -- Determinant identities for the 4 edges at 23 and 32
  have hd_s1 : det3 (x 5 - x 0) (x 6 - x 2) (x 2 - x 3) = -det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_s2 : det3 (x 2 - x 5) (x 0 - x 6) (x 2 - x 3) = -det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  -- `hsign23` and `hsign32` MUST have opposite signs (otherwise `hs1 = 0` by taking `ε → 0⁺`)!
  have htend_ge0 : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 a b (u + ε • d)) → 0 ≤ det3 a b u := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b u)) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact ge_of_tendsto hlim (hev.mono fun _ h => h.le)
  have htend_le0 : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), det3 a b (u + ε • d) < 0) → det3 a b u ≤ 0 := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b u)) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact le_of_tendsto hlim (hev.mono fun _ h => h.le)
  have htend_ge0_neg : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 a b (-u + ε • d)) → 0 ≤ det3 a b (-u) := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (-u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (-u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b (-u))) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact ge_of_tendsto hlim (hev.mono fun _ h => h.le)
  have htend_le0_neg : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), det3 a b (-u + ε • d) < 0) → det3 a b (-u) ≤ 0 := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (-u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (-u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b (-u))) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact le_of_tendsto hlim (hev.mono fun _ h => h.le)
  -- Helper lemmas for `hs1, hs2` identities
  have hd_neg_u : x 2 - x 3 = -u := by dsimp [u]; abel
  have hd_23_03 : det3 (x 5 - x 0) (x 6 - x 3) u = det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := rfl
  have hd_23_13 : det3 (x 3 - x 5) (x 0 - x 6) u = det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := rfl
  have hd_23_20 : det3 (x 6 - x 3) (x 5 - x 0) (x 3 - x 2) = -det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_23_32 : det3 (x 0 - x 6) (x 5 - x 3) (x 3 - x 2) = det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_23_02 : det3 (x 5 - x 0) (x 3 - x 6) (x 3 - x 2) = -det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_23_10 : det3 (x 3 - x 5) (x 6 - x 0) (x 3 - x 2) = -det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_23_21 : det3 (x 6 - x 3) (x 0 - x 5) (x 3 - x 2) = det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_23_31 : det3 (x 0 - x 6) (x 3 - x 5) (x 3 - x 2) = -det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_03 : det3 (x 5 - x 0) (x 2 - x 6) (x 2 - x 3) = det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_13 : det3 (x 2 - x 5) (x 0 - x 6) (x 2 - x 3) = -det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_20 : det3 (x 6 - x 2) (x 5 - x 0) (x 2 - x 3) = det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_32 : det3 (x 0 - x 6) (x 5 - x 2) (x 2 - x 3) = -det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_02 : det3 (x 5 - x 0) (x 6 - x 2) (x 2 - x 3) = -det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_10 : det3 (x 2 - x 5) (x 6 - x 0) (x 2 - x 3) = det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_21 : det3 (x 6 - x 2) (x 0 - x 5) (x 2 - x 3) = -det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hd_32_31 : det3 (x 0 - x 6) (x 2 - x 5) (x 2 - x 3) = det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  -- Wait: check `hd_32_13` and `hd_32_32`! `x 2 - x 5` vs `x 3 - x 5`: adding `x 2 - x 3 = -u` to 1st arg!
  -- Because 3rd arg IS `x 2 - x 3`, adding `x 2 - x 3` to 1st arg doesn't change `det3`!
  -- Wait: `det3 (x 2 - x 5) (x 0 - x 6) (x 2 - x 3) = det3 (x 3 - x 5) (x 0 - x 6) (x 2 - x 3) = - det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2)`!
  -- So at 32, `det3 (p(a+1) - p a) (p d - p b) (x 2 - x 3)` has the OPPOSITE sign of 23!
  -- And since `hsign32` has the OPPOSITE sign of `hsign23`, BOTH flip sign, so their product has the SAME sign!
  -- Let's check `hd_32_03`: `p d - p b = x 2 - x 6 = -(x 6 - x 2)`, whereas at 23 `p d - p b = x 3 - x 6 = -(x 6 - x 3)`!
  -- Wait: `det3 (x 5 - x 0) (x 2 - x 6) (x 2 - x 3) = - det3 (x 5 - x 0) (x 6 - x 3) (x 2 - x 3) = + det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2)`!
  -- Wait why did `hd_32_03` have `+` while `hd_23_03` had `+`?!
  -- Because at `23`, `b = 3` (`x 6`), `d = 2` (`x 3`), so `p d - p b = x 3 - x 6` (NOT `x 6 - x 3`!)!
  -- At `23`, `hd_23_03` is `det3 (x 5 - x 0) (x 3 - x 6) u = - hs1`!
  -- At `32`, `hd_32_03` is `det3 (x 5 - x 0) (x 2 - x 6) (-u) = + hs1`!
  -- YES! Both `23` and `32` have OPPOSITE signs, matching `hsign23` and `hsign32` having OPPOSITE signs!
  -- Let's prove `hsign_opp`:
  have z01 : (0 + 1 : ZMod 4) = 1 := by decide
  have z11 : (1 + 1 : ZMod 4) = 2 := by decide
  have z21 : (2 + 1 : ZMod 4) = 3 := by decide
  have z31 : (3 + 1 : ZMod 4) = 0 := by decide
  rcases hsign23 with ⟨hr23_1, hr23_2⟩ | ⟨hr23_1, hr23_2⟩ <;>
    rcases hsign32 with ⟨hr32_1, hr32_2⟩ | ⟨hr32_1, hr32_2⟩
  · exfalso
    have h23_3 := htend_ge0 (hr23_1.mono fun _ h => h 0 3 (by decide) (by decide))
    have h23_6 := htend_ge0 (hr23_1.mono fun _ h => h 0 6 (by decide) (by decide))
    have h32_2 := htend_ge0_neg (by
      rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 0 2 (by decide) (by decide))
    have h32_6 := htend_ge0_neg (by
      rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 0 6 (by decide) (by decide))
    change 0 ≤ det3 (x 5 - x 0) (x 3 - x 0) u at h23_3
    change 0 ≤ det3 (x 5 - x 0) (x 6 - x 0) u at h23_6
    change 0 ≤ det3 (x 5 - x 0) (x 2 - x 0) (-u) at h32_2
    change 0 ≤ det3 (x 5 - x 0) (x 6 - x 0) (-u) at h32_6
    have heq3 : det3 (x 5 - x 0) (x 3 - x 0) u = -det3 (x 5 - x 0) (x 2 - x 0) (-u) := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
    have heq6 : det3 (x 5 - x 0) (x 6 - x 0) u = -det3 (x 5 - x 0) (x 6 - x 0) (-u) := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
    have hdiff : det3 (x 5 - x 0) (x 6 - x 3) u =
        det3 (x 5 - x 0) (x 6 - x 0) u - det3 (x 5 - x 0) (x 3 - x 0) u := by
      simp only [det3_expand, PiLp.sub_apply, u]; ring
    apply hs1; rw [← hd_23_03, hdiff]; linarith
  · -- `hsign23 > 0`, `hsign32 < 0` (standard orientation!)
    rcases lt_or_gt_of_ne hs1 with hs1_neg | hs1_pos <;>
      rcases lt_or_gt_of_ne hs2 with hs2_neg | hs2_pos
    · -- hs1 < 0, hs2 < 0: P4 = (0,2), (1,3), (2,1), (3,2)
      rcases quad_cover_P4 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31] using hs1_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31] using hs2_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_21] using hs1_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_32] using hs2_neg, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_02] using neg_pos.mpr hs1_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_13] using neg_pos.mpr hs2_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_21] using neg_pos.mpr hs1_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_32] using neg_pos.mpr hs2_neg, hr32_1, hr32_2⟩)
    · -- hs1 < 0, hs2 > 0: P3 = (0,2), (1,0), (2,1), (3,1)
      rcases quad_cover_P3 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31] using hs1_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_10] using neg_lt_zero.mpr hs2_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_21] using hs1_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_31] using neg_lt_zero.mpr hs2_pos, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_02] using neg_pos.mpr hs1_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_10] using hs2_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_21] using neg_pos.mpr hs1_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_31] using hs2_pos, hr32_1, hr32_2⟩)
    · -- hs1 > 0, hs2 < 0: P1 = (0,3), (1,3), (2,0), (3,2)
      rcases quad_cover_P1 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_02] using neg_lt_zero.mpr hs1_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31] using hs2_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_20] using neg_lt_zero.mpr hs1_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_32] using hs2_neg, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_03] using hs1_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_13] using neg_pos.mpr hs2_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_20] using hs1_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_32] using neg_pos.mpr hs2_neg, hr32_1, hr32_2⟩)
    · -- hs1 > 0, hs2 > 0: P2 = (0,3), (1,0), (2,0), (3,1)
      rcases quad_cover_P2 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_02] using neg_lt_zero.mpr hs1_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_10] using neg_lt_zero.mpr hs2_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_20] using neg_lt_zero.mpr hs1_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_31] using neg_lt_zero.mpr hs2_pos, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_03] using hs1_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_10] using hs2_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_20] using hs1_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_31] using hs2_pos, hr32_1, hr32_2⟩)
  · -- `hsign23 < 0`, `hsign32 > 0` (reflected orientation!)
    rcases lt_or_gt_of_ne hs1 with hs1_neg | hs1_pos <;>
      rcases lt_or_gt_of_ne hs2 with hs2_neg | hs2_pos
    · -- hs1 < 0, hs2 < 0 -> (-hs1 > 0, -hs2 > 0) = P2 = (0,3), (1,0), (2,0), (3,1)
      rcases quad_cover_P2 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_02] using neg_pos.mpr hs1_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_10] using neg_pos.mpr hs2_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_20] using neg_pos.mpr hs1_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_31] using neg_pos.mpr hs2_neg, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_03] using hs1_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_10] using hs2_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_20] using hs1_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_31] using hs2_neg, hr32_1, hr32_2⟩)
    · -- hs1 < 0, hs2 > 0 -> (-hs1 > 0, -hs2 < 0) = P1 = (0,3), (1,3), (2,0), (3,2)
      rcases quad_cover_P1 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_02] using neg_pos.mpr hs1_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31] using hs2_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_20] using neg_pos.mpr hs1_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_32] using hs2_pos, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_03] using hs1_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_13] using neg_lt_zero.mpr hs2_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_20] using hs1_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_32] using neg_lt_zero.mpr hs2_pos, hr32_1, hr32_2⟩)
    · -- hs1 > 0, hs2 < 0 -> (-hs1 < 0, -hs2 > 0) = P3 = (0,2), (1,0), (2,1), (3,1)
      rcases quad_cover_P3 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31] using hs1_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_10] using neg_pos.mpr hs2_neg, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_21] using hs1_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_31] using neg_pos.mpr hs2_neg, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_02] using neg_lt_zero.mpr hs1_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_10] using hs2_neg, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_21] using neg_lt_zero.mpr hs1_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_31] using hs2_neg, hr32_1, hr32_2⟩)
    · -- hs1 > 0, hs2 > 0 -> (-hs1 < 0, -hs2 < 0) = P4 = (0,2), (1,3), (2,1), (3,2)
      rcases quad_cover_P4 hz23 h05 h06 h02 h03 h56 h52 h53 h62 h63 hnp with
        h | h | h | h | h | h | h | h
      · exact go23 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31] using hs1_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31] using hs2_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_21] using hs1_pos, hr23_1, hr23_2⟩)
      · exact go23 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inr ⟨by simpa [cQuad23, z01, z11, z21, z31, hd_23_32] using hs2_pos, hr23_1, hr23_2⟩)
      · exact go32 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_02] using neg_lt_zero.mpr hs1_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_13] using neg_lt_zero.mpr hs2_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_21] using neg_lt_zero.mpr hs1_pos, hr32_1, hr32_2⟩)
      · exact go32 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h
          (Or.inl ⟨by simpa [cQuad32, z01, z11, z21, z31, hd_32_32] using neg_lt_zero.mpr hs2_pos, hr32_1, hr32_2⟩)
  · exfalso
    have h23_3 := htend_le0 (hr23_1.mono fun _ h => h 0 3 (by decide) (by decide))
    have h23_6 := htend_le0 (hr23_1.mono fun _ h => h 0 6 (by decide) (by decide))
    have h32_2 := htend_le0_neg (by
      rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 0 2 (by decide) (by decide))
    have h32_6 := htend_le0_neg (by
      rw [← hd_neg_u]; exact hr32_1.mono fun _ h => h 0 6 (by decide) (by decide))
    change det3 (x 5 - x 0) (x 3 - x 0) u ≤ 0 at h23_3
    change det3 (x 5 - x 0) (x 6 - x 0) u ≤ 0 at h23_6
    change det3 (x 5 - x 0) (x 2 - x 0) (-u) ≤ 0 at h32_2
    change det3 (x 5 - x 0) (x 6 - x 0) (-u) ≤ 0 at h32_6
    have heq3 : det3 (x 5 - x 0) (x 3 - x 0) u = -det3 (x 5 - x 0) (x 2 - x 0) (-u) := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
    have heq6 : det3 (x 5 - x 0) (x 6 - x 0) u = -det3 (x 5 - x 0) (x 6 - x 0) (-u) := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
    have hdiff : det3 (x 5 - x 0) (x 6 - x 3) u =
        det3 (x 5 - x 0) (x 6 - x 0) u - det3 (x 5 - x 0) (x 3 - x 0) u := by
      simp only [det3_expand, PiLp.sub_apply, u]; ring
    apply hs1; rw [← hd_23_03, hdiff]; linarith

end Minimality.MidQuad

#print axioms Minimality.MidQuad.isRupert_mid_23
#print axioms Minimality.MidQuad.isRupert_mid_32
#print axioms Minimality.MidQuad.isRupert_mid_quad

