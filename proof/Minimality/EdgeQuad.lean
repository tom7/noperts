module

public import Minimality.EdgeTiltBD
public import Minimality.MidQuad

@[expose] public section

/-!
# Type-Free Edge-View Quad Rule (`EdgeQuad.lean`)

Implements the generic, type-free quad rule `isRupert_edgeQuad` from
`gen154_REVIEW.md` §1d and derives the band theorem (`o = 0, n1 = 2, n2 = 4, p = 3, J = 6`)
as a short instance (`isRupert_band_of_edgeQuad`), without refactoring `MidQuad.lean`.
-/

namespace Minimality.EdgeQuad

open scoped InnerProductSpace RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad

/-! ### Generic facet-sign helpers -/

/-- If `x` is a facet realization of `S`, vertex `a ∈ S t`, and `b ∉ S t`, then
`0 < ⟪F.N t, x a - x b⟫` (all facets face outward). -/
lemma up_of_mem_not_mem {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (t : Fin m) {a b : Fin n} (ha : a ∈ S t) (hb : b ∉ S t) :
    0 < ⟪F.N t, x a - x b⟫ := by
  rw [F.inner_sub, F.zero t a ha, zero_sub]
  exact neg_pos.mpr (F.neg t b hb)

/-- Symmetric form: if `a ∈ S t` and `b ∉ S t`, then `⟪F.N t, x b - x a⟫ < 0`. -/
lemma dn_of_mem_not_mem {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (t : Fin m) {a b : Fin n} (ha : a ∈ S t) (hb : b ∉ S t) :
    ⟪F.N t, x b - x a⟫ < 0 := by
  rw [F.inner_sub, F.zero t a ha, sub_zero]
  exact F.neg t b hb

/-! ### Generic ray-det sign and tilt-Rupert dispatch -/

private lemma ev_det3_sign_of_pos {A B u d : ℝ³} (h : 0 < det3 A B u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 A B (u + ε • d) := by
  have hcont : Continuous (fun ε : ℝ => det3 A B (u + ε • d)) := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  have hnhds : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < det3 A B (u + ε • d) :=
    hcont.continuousAt.eventually (lt_mem_nhds (by simpa using h))
  exact hnhds.filter_mono nhdsWithin_le_nhds

private lemma ev_det3_sign_of_neg {A B u d : ℝ³} (h : det3 A B u < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), det3 A B (u + ε • d) < 0 := by
  have hcont : Continuous (fun ε : ℝ => det3 A B (u + ε • d)) := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  have hnhds : ∀ᶠ ε in 𝓝 (0 : ℝ), det3 A B (u + ε • d) < 0 :=
    hcont.continuousAt.eventually (gt_mem_nhds (by simpa using h))
  exact hnhds.filter_mono nhdsWithin_le_nhds

private lemma ev_inner_ne_zero {W u d : ℝ³} (hW : ⟪W, u⟫ ≠ 0 ∨ ⟪W, d⟫ ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪W, u + ε • d⟫ ≠ 0 := by
  rcases hW with hu | hd
  · have hcont : Continuous (fun ε : ℝ => ⟪W, u + ε • d⟫) := by
      simp only [inner_add_right, real_inner_smul_right]; fun_prop
    exact (hcont.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using hu))).filter_mono
      nhdsWithin_le_nhds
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
      field_simp [hd]; linarith
    split_ifs at hε with hlt
    · linarith [hε.2]
    · have : ⟪W, u⟫ / ⟪W, d⟫ = -ε := by rw [hε_eq]; ring
      linarith

private lemma cellAt_seg {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    {F : S0xFac m S x} {U Dn : Finset (Fin m)} {v₁ v₂ : ℝ³}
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

private lemma cell_rim_dets_const_ray {m n k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    (hx : Function.Injective x) {c : ZMod k → Fin n} (hc : Function.Injective c)
    {U Dn : Finset (Fin m)} (hcyc : S0xCycUD S c U Dn) {u d : ℝ³}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn (u + ε • d)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d)) ∨
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d) < 0) := by
  obtain ⟨ε₀, hC₀, _⟩ := (h.and self_mem_nhdsWithin).exists
  have h20 : (2 : ZMod k) ≠ 0 := by
    intro h2
    have h2_eq : (2 : ZMod k) = ((2 : ℕ) : ZMod k) := rfl
    have hval := congrArg ZMod.val h2
    rw [h2_eq, ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have h21 : (2 : ZMod k) ≠ 0 + 1 := by
    intro h2
    have h10 : (1 : ZMod k) = 0 := by linear_combination h2
    have : Fact (1 < k) := ⟨by omega⟩
    have hval := congrArg ZMod.val h10
    rw [ZMod.val_one, ZMod.val_zero] at hval
    omega
  have hc20 : c 2 ≠ c 0 := fun heq => h20 (hc heq)
  have hc21 : c 2 ≠ c (0 + 1) := fun heq => h21 (hc heq)
  rcases cell_rim_dets hk F hx hc hcyc hC₀ with hp₀ | hn₀
  · left
    refine h.mono fun ε hC => ?_
    rcases cell_rim_dets hk F hx hc hcyc hC with hp | hn
    · exact hp
    · exfalso
      let ψ : ℝ → ℝ := fun t =>
        det3 (x (c (0 + 1)) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d) + t • (u + ε • d))
      have hψ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≠ 0 := fun t ht => by
        rcases cell_rim_dets hk F hx hc hcyc (cellAt_seg hC₀ hC ht) with hp' | hn'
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
    rcases cell_rim_dets hk F hx hc hcyc hC with hp | hn
    · exfalso
      let ψ : ℝ → ℝ := fun t =>
        det3 (x (c (0 + 1)) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d) + t • (u + ε • d))
      have hψ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≠ 0 := fun t ht => by
        rcases cell_rim_dets hk F hx hc hcyc (cellAt_seg hC₀ hC ht) with hp' | hn'
        · exact (hp' 0 (c 2) hc20 hc21).ne'
        · exact (hn' 0 (c 2) hc20 hc21).ne
      have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
        dsimp [ψ]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      have hψ0 : ψ 0 < 0 := by simpa [ψ] using hn₀ 0 (c 2) hc20 hc21
      have hψ1 : 0 < ψ 1 := by simpa [ψ] using hp 0 (c 2) hc20 hc21
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont ⟨hψ0.le, hψ1.le⟩
      exact hψ_ne t ht hft
    · exact hn

lemma cell_rim_dets_same_two {m n k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    (hx : Function.Injective x) {c : ZMod k → Fin n} (hc : Function.Injective c)
    {U Dn : Finset (Fin m)} (hcyc : S0xCycUD S c U Dn) {u d₁ d₂ : ℝ³}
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
  have h20 : (2 : ZMod k) ≠ 0 := by
    intro h2
    have h2_eq : (2 : ZMod k) = ((2 : ℕ) : ZMod k) := rfl
    have hval := congrArg ZMod.val h2
    rw [h2_eq, ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have h21 : (2 : ZMod k) ≠ 0 + 1 := by
    intro h2
    have h10 : (1 : ZMod k) = 0 := by linear_combination h2
    have : Fact (1 < k) := ⟨by omega⟩
    have hval := congrArg ZMod.val h10
    rw [ZMod.val_one, ZMod.val_zero] at hval
    omega
  have hc20 : c 2 ≠ c 0 := fun heq => h20 (hc heq)
  have hc21 : c 2 ≠ c (0 + 1) := fun heq => h21 (hc heq)
  rcases cell_rim_dets_const_ray hk F hx hc hcyc h1 with hr1 | hr1 <;>
    rcases cell_rim_dets_const_ray hk F hx hc hcyc h2 with hr2 | hr2
  · exact Or.inl ⟨hr1, hr2⟩
  · exfalso
    obtain ⟨ε₀, ⟨⟨hC1, hC2⟩, ⟨hp1, hn2⟩⟩, _⟩ :=
      ((h1.and h2).and (hr1.and hr2) |>.and self_mem_nhdsWithin).exists
    let φ : ℝ → ℝ := fun t =>
      det3 (x (c (0 + 1)) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d₁) + t • (u + ε₀ • d₂))
    have hφ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := fun t ht => by
      rcases cell_rim_dets hk F hx hc hcyc (cellAt_seg hC1 hC2 ht) with hp' | hn'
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
      det3 (x (c (0 + 1)) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d₁) + t • (u + ε₀ • d₂))
    have hφ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := fun t ht => by
      rcases cell_rim_dets hk F hx hc hcyc (cellAt_seg hC1 hC2 ht) with hp' | hn'
      · exact (hp' 0 (c 2) hc20 hc21).ne'
      · exact (hn' 0 (c 2) hc20 hc21).ne
    have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
      dsimp [φ]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hφ0 : φ 0 < 0 := by simpa [φ] using hn1 0 (c 2) hc20 hc21
    have hφ1 : 0 < φ 1 := by simpa [φ] using hp2 0 (c 2) hc20 hc21
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont ⟨hφ0.le, hφ1.le⟩
    exact hφ_ne t ht hft
  · exact Or.inr ⟨hr1, hr2⟩

private lemma edgeTilt_Rupert_aux {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (hx : Function.Injective x)
    {c : ZMod 4 → Fin n} (hc : Function.Injective c) {U Dn : Finset (Fin m)}
    (hcyc : S0xCycUD S c U Dn) {u d : ℝ³}
    (hcell : ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn (u + ε • d))
    {a b : ZMod 4}
    (hpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt (fun i => x (c i)) (u + ε • d) a b)
    (hz : DepthSepZ (fun i => ⟪x (c i), u⟫) a b)
    (hW : ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), u⟫ ≠ 0 ∨
      ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), d⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  have hz_ev := FaceCircle.ev_depthSepZ d hz
  have hW_ev := ev_inner_ne_zero hW
  have hall := hcell.and (hpp.and (hz_ev.and hW_ev))
  obtain ⟨ε, hC, hppε, hzε, hWε⟩ := hall.exists
  exact isRupert_of_cellAt_depthSep_torque F hx (by norm_num) hc hcyc hC (depthSepAt_of hppε hzε) hWε

private lemma edgeTilt_Rupert {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (hx : Function.Injective x)
    {c : ZMod 4 → Fin n} (hc : Function.Injective c) {U Dn : Finset (Fin m)}
    (hcyc : S0xCycUD S c U Dn) {F₁ F₂ : Fin m} {p J v₁ v₂ : Fin n}
    (hp₁ : p ∈ S F₁) (hp₂ : p ∈ S F₂) (hJ₁ : J ∈ S F₁) (hJ₂ : J ∈ S F₂)
    (hv₁ : v₁ ∈ S F₂) (hv₁' : v₁ ∉ S F₁) (hv₂' : v₂ ∉ S F₂)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, x J - x p⟫)
    (hD : ∀ t ∈ Dn, t ≠ F₁ → t ≠ F₂ → ⟪F.N t, x J - x p⟫ < 0)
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
  have hJp : x J ≠ x p := by
    intro h
    obtain ⟨t, ht, -⟩ := hcyc 0
    have := hU t ht
    rw [h, sub_self, inner_zero_right] at this
    exact lt_irrefl _ this
  have hcell : ∀ l : ℝ, 0 < l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn ((x J - x p) + ε • (l • (x v₁ - x p) + (x v₂ - x p))) := by
    intro l hl
    refine ev_cellAt_tilt F (fun t ht => Or.inl (hU t ht)) (fun t ht => ?_)
    by_cases h1 : t = F₁
    · subst h1
      refine Or.inr ⟨?_, evTilt_back₁ F hp₁ hv₁' v₂ hl⟩
      rw [F.inner_sub, F.zero _ _ hJ₁, F.zero _ _ hp₁, sub_zero]
    · by_cases h2 : t = F₂
      · subst h2
        refine Or.inr ⟨?_, evTilt_back₂ F hp₂ v₁ hv₂' hl.le⟩
        rw [F.inner_sub, F.zero _ _ hJ₂, F.zero _ _ hp₂, sub_zero]
      · exact Or.inl (hD t ht h1 h2)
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
    exact edgeTilt_Rupert_aux F hx hc hcyc (hcell 1 zero_lt_one) hpp1_ev hz hW1
  · rw [hl2] at hW
    have hW2 : ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), x J - x p⟫ ≠ 0 ∨
        ⟪Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)), (2 : ℝ) • (x v₁ - x p) + (x v₂ - x p)⟫ ≠ 0 := by
      simpa using hW
    exact edgeTilt_Rupert_aux F hx hc hcyc (hcell 2 (by norm_num)) hpp2_ev hz hW2

/-! ### Generic Radon piercing exclusion -/

lemma not_pierce_sep_gen {n : ℕ} {x : Fin n → ℝ³} {o n1 n2 p J : Fin n} {u : ℝ³}
    (hpierce : ∃ a b c m1 m2 : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < m1 ∧ 0 < m2 ∧
      a + b + c = 1 ∧ m1 + m2 = 1 ∧
      a • x o + b • x p + c • x J = m1 • x n1 + m2 • x n2) :
    ¬ ((⟪x o, u⟫ < ⟪x n1, u⟫ ∧ ⟪x p, u⟫ < ⟪x n1, u⟫ ∧ ⟪x J, u⟫ < ⟪x n1, u⟫ ∧
        ⟪x o, u⟫ < ⟪x n2, u⟫ ∧ ⟪x p, u⟫ < ⟪x n2, u⟫ ∧ ⟪x J, u⟫ < ⟪x n2, u⟫) ∨
       (⟪x n1, u⟫ < ⟪x o, u⟫ ∧ ⟪x n1, u⟫ < ⟪x p, u⟫ ∧ ⟪x n1, u⟫ < ⟪x J, u⟫ ∧
        ⟪x n2, u⟫ < ⟪x o, u⟫ ∧ ⟪x n2, u⟫ < ⟪x p, u⟫ ∧ ⟪x n2, u⟫ < ⟪x J, u⟫)) := by
  rcases hpierce with ⟨a, b, c, m1, m2, ha, hb, hc, hm1, hm2, hasum, hmsum, heq⟩
  have hdot : a * ⟪x o, u⟫ + b * ⟪x p, u⟫ + c * ⟪x J, u⟫ =
      m1 * ⟪x n1, u⟫ + m2 * ⟪x n2, u⟫ := by
    have h := congrArg (fun v => ⟪v, u⟫) heq
    simpa [inner_add_left, real_inner_smul_left] using h
  rintro (⟨hon1, hpn1, hJn1, hon2, hpn2, hJn2⟩ | ⟨hn1o, hn1p, hn1J, hn2o, hn2p, hn2J⟩)
  · have hL1 : a * ⟪x o, u⟫ + b * ⟪x p, u⟫ + c * ⟪x J, u⟫ < ⟪x n1, u⟫ := by
      have : (a + b + c) * ⟪x n1, u⟫ = ⟪x n1, u⟫ := by rw [hasum, one_mul]
      nlinarith
    have hL2 : a * ⟪x o, u⟫ + b * ⟪x p, u⟫ + c * ⟪x J, u⟫ < ⟪x n2, u⟫ := by
      have : (a + b + c) * ⟪x n2, u⟫ = ⟪x n2, u⟫ := by rw [hasum, one_mul]
      nlinarith
    have hR : a * ⟪x o, u⟫ + b * ⟪x p, u⟫ + c * ⟪x J, u⟫ <
        m1 * ⟪x n1, u⟫ + m2 * ⟪x n2, u⟫ := by
      have : (m1 + m2) * (a * ⟪x o, u⟫ + b * ⟪x p, u⟫ + c * ⟪x J, u⟫) =
          a * ⟪x o, u⟫ + b * ⟪x p, u⟫ + c * ⟪x J, u⟫ := by rw [hmsum, one_mul]
      nlinarith
    linarith
  · have h1L : ⟪x n1, u⟫ < a * ⟪x o, u⟫ + b * ⟪x p, u⟫ + c * ⟪x J, u⟫ := by
      have : (a + b + c) * ⟪x n1, u⟫ = ⟪x n1, u⟫ := by rw [hasum, one_mul]
      nlinarith
    have h2L : ⟪x n2, u⟫ < a * ⟪x o, u⟫ + b * ⟪x p, u⟫ + c * ⟪x J, u⟫ := by
      have : (a + b + c) * ⟪x n2, u⟫ = ⟪x n2, u⟫ := by rw [hasum, one_mul]
      nlinarith
    have hR : m1 * ⟪x n1, u⟫ + m2 * ⟪x n2, u⟫ <
        a * ⟪x o, u⟫ + b * ⟪x p, u⟫ + c * ⟪x J, u⟫ := by
      have : (m1 + m2) * (a * ⟪x o, u⟫ + b * ⟪x p, u⟫ + c * ⟪x J, u⟫) =
          a * ⟪x o, u⟫ + b * ⟪x p, u⟫ + c * ⟪x J, u⟫ := by rw [hmsum, one_mul]
      nlinarith
    linarith

/-! ### Generic type-free quad rule (`isRupert_edgeQuad`) -/

set_option maxHeartbeats 800000 in
/-- **Generic edge-view quad rule (`isRupert_edgeQuad`)**.
Type-free formulation of the quad-rim edge-view argument (`gen154_REVIEW.md` §1d):
at edge `pJ = F1 ∩ F2` with view `u = x J - x p`, quad rims `![o, n1, J, n2]` (at `u`)
and `![o, n1, p, n2]` (at `-u`), opposite-edge `ParPair` determinants `hs1, hs2` nonzero,
piercing `[n1, n2]` meeting `[o, p, J]`, and strict depth distinctness on `{o, n1, n2, p, J}`,
`univ.image x` is Rupert. -/
theorem isRupert_edgeQuad {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (hx : Function.Injective x)
    {o n1 n2 p J : Fin n} {F1 F2 : Fin m} {v1 v2 w1 w2 : Fin n}
    {UJ DJ Up Dp : Finset (Fin m)}
    (hcJ : S0xCycUD (k := 4) S ![o, n1, J, n2] UJ DJ)
    (hcp : S0xCycUD (k := 4) S ![o, n1, p, n2] Up Dp)
    (hiJ : Function.Injective (![o, n1, J, n2] : ZMod 4 → Fin n))
    (hip : Function.Injective (![o, n1, p, n2] : ZMod 4 → Fin n))
    (hp1 : p ∈ S F1) (hp2 : p ∈ S F2) (hJ1 : J ∈ S F1) (hJ2 : J ∈ S F2)
    (hv1 : v1 ∈ S F2) (hv1' : v1 ∉ S F1) (hv2' : v2 ∉ S F2)
    (hw1 : w1 ∈ S F2) (hw1' : w1 ∉ S F1) (hw2' : w2 ∉ S F2)
    (hU : ∀ t ∈ UJ, 0 < ⟪F.N t, x J - x p⟫)
    (hD : ∀ t ∈ DJ, t ≠ F1 → t ≠ F2 → ⟪F.N t, x J - x p⟫ < 0)
    (hU' : ∀ t ∈ Up, 0 < ⟪F.N t, x p - x J⟫)
    (hD' : ∀ t ∈ Dp, t ≠ F1 → t ≠ F2 → ⟪F.N t, x p - x J⟫ < 0)
    (hs1 : det3 (x n1 - x o) (x n2 - x J) (x J - x p) ≠ 0)
    (hs2 : det3 (x J - x n1) (x o - x n2) (x J - x p) ≠ 0)
    (hpierce : ∃ a b c m1 m2 : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < m1 ∧ 0 < m2 ∧
      a + b + c = 1 ∧ m1 + m2 = 1 ∧
      a • x o + b • x p + c • x J = m1 • x n1 + m2 • x n2)
    (hdist : ∀ i ∈ ({o, n1, n2, p, J} : Finset (Fin n)),
      ∀ j ∈ ({o, n1, n2, p, J} : Finset (Fin n)),
      i ≠ j → ({i, j} : Finset (Fin n)) ≠ {p, J} →
      ⟪x i - x j, x J - x p⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  let cJ : ZMod 4 → Fin n := ![o, n1, J, n2]
  let cp : ZMod 4 → Fin n := ![o, n1, p, n2]
  let u : ℝ³ := x J - x p
  let z : Fin n → ℝ := fun i => ⟪x i, u⟫
  have hon1_ne : o ≠ n1 := fun h => absurd (hiJ (show cJ 0 = cJ 1 from h)) (by decide)
  have hon2_ne : o ≠ n2 := fun h => absurd (hiJ (show cJ 0 = cJ 3 from h)) (by decide)
  have hoJ_ne : o ≠ J := fun h => absurd (hiJ (show cJ 0 = cJ 2 from h)) (by decide)
  have hop_ne : o ≠ p := fun h => absurd (hip (show cp 0 = cp 2 from h)) (by decide)
  have hn1n2_ne : n1 ≠ n2 := fun h => absurd (hiJ (show cJ 1 = cJ 3 from h)) (by decide)
  have hn1J_ne : n1 ≠ J := fun h => absurd (hiJ (show cJ 1 = cJ 2 from h)) (by decide)
  have hn1p_ne : n1 ≠ p := fun h => absurd (hip (show cp 1 = cp 2 from h)) (by decide)
  have hn2J_ne : n2 ≠ J := fun h => absurd (hiJ (show cJ 3 = cJ 2 from h)) (by decide)
  have hn2p_ne : n2 ≠ p := fun h => absurd (hip (show cp 3 = cp 2 from h)) (by decide)
  have hne : ∀ i j : Fin n, i ∈ ({o, n1, n2, p, J} : Finset (Fin n)) →
      j ∈ ({o, n1, n2, p, J} : Finset (Fin n)) → i ≠ j →
      ({i, j} : Finset (Fin n)) ≠ {p, J} → z i ≠ z j := by
    intro i j hi hj hij hij_pJ heq
    have h0 := hdist i hi j hj hij hij_pJ
    dsimp [z, u] at heq
    rw [inner_sub_left] at h0
    exact h0 (sub_eq_zero.mpr heq)
  have hz_pJ : z p < z J := by
    have hJp : x J ≠ x p := by
      intro h
      obtain ⟨t, ht, -⟩ := hcJ 0
      have := hU t ht
      rw [h, sub_self, inner_zero_right] at this
      exact lt_irrefl _ this
    have h0 : 0 < ⟪x J - x p, x J - x p⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hJp)
    dsimp [z, u]
    rw [inner_sub_left] at h0
    linarith
  have hne_pair : ∀ {a b : Fin n}, a ∈ ({o, n1, n2, p, J} : Finset (Fin n)) →
      b ∈ ({o, n1, n2, p, J} : Finset (Fin n)) → a ≠ b →
      ¬ (a = p ∧ b = J) → ¬ (a = J ∧ b = p) → z a ≠ z b := by
    intro a b ha hb hab h1 h2
    refine hne a b ha hb hab (fun h => ?_)
    have ha_mem : a ∈ ({p, J} : Finset (Fin n)) := h ▸ Finset.mem_insert_self a {b}
    have hb_mem : b ∈ ({p, J} : Finset (Fin n)) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rcases Finset.mem_insert.mp ha_mem with rfl | haJ <;>
      rcases Finset.mem_insert.mp hb_mem with rfl | hbJ
    · exact hab rfl
    · exact h1 ⟨rfl, by simpa using hbJ⟩
    · exact h2 ⟨by simpa using haJ, rfl⟩
    · exact hab (by rw [Finset.mem_singleton.mp haJ, Finset.mem_singleton.mp hbJ])
  have hon1 : z o ≠ z n1 := hne_pair (by simp) (by simp) hon1_ne
    (fun ⟨h1, _⟩ => hop_ne h1) (fun ⟨h1, _⟩ => hoJ_ne h1)
  have hon2 : z o ≠ z n2 := hne_pair (by simp) (by simp) hon2_ne
    (fun ⟨h1, _⟩ => hop_ne h1) (fun ⟨h1, _⟩ => hoJ_ne h1)
  have hop : z o ≠ z p := hne_pair (by simp) (by simp) hop_ne
    (fun ⟨h1, _⟩ => hop_ne h1) (fun ⟨h1, _⟩ => hoJ_ne h1)
  have hoJ : z o ≠ z J := hne_pair (by simp) (by simp) hoJ_ne
    (fun ⟨h1, _⟩ => hop_ne h1) (fun ⟨h1, _⟩ => hoJ_ne h1)
  have hn1n2 : z n1 ≠ z n2 := hne_pair (by simp) (by simp) hn1n2_ne
    (fun ⟨h1, _⟩ => hn1p_ne h1) (fun ⟨h1, _⟩ => hn1J_ne h1)
  have hn1p : z n1 ≠ z p := hne_pair (by simp) (by simp) hn1p_ne
    (fun ⟨h1, _⟩ => hn1p_ne h1) (fun ⟨h1, _⟩ => hn1J_ne h1)
  have hn1J : z n1 ≠ z J := hne_pair (by simp) (by simp) hn1J_ne
    (fun ⟨h1, _⟩ => hn1p_ne h1) (fun ⟨h1, _⟩ => hn1J_ne h1)
  have hn2p : z n2 ≠ z p := hne_pair (by simp) (by simp) hn2p_ne
    (fun ⟨h1, _⟩ => hn2p_ne h1) (fun ⟨h1, _⟩ => hn2J_ne h1)
  have hn2J : z n2 ≠ z J := hne_pair (by simp) (by simp) hn2J_ne
    (fun ⟨h1, _⟩ => hn2p_ne h1) (fun ⟨h1, _⟩ => hn2J_ne h1)
  have hcellJ : ∀ l : ℝ, 0 < l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F UJ DJ ((x J - x p) + ε • (l • (x v1 - x p) + (x v2 - x p))) := by
    intro l hl
    refine ev_cellAt_tilt F (fun t ht => Or.inl (hU t ht)) (fun t ht => ?_)
    by_cases h1 : t = F1
    · subst h1
      refine Or.inr ⟨?_, evTilt_back₁ F hp1 hv1' v2 hl⟩
      rw [F.inner_sub, F.zero _ _ hJ1, F.zero _ _ hp1, sub_zero]
    · by_cases h2 : t = F2
      · subst h2
        refine Or.inr ⟨?_, evTilt_back₂ F hp2 v1 hv2' hl.le⟩
        rw [F.inner_sub, F.zero _ _ hJ2, F.zero _ _ hp2, sub_zero]
      · exact Or.inl (hD t ht h1 h2)
  have hcellp : ∀ l : ℝ, 0 < l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F Up Dp ((x p - x J) + ε • (l • (x w1 - x J) + (x w2 - x J))) := by
    intro l hl
    refine ev_cellAt_tilt F (fun t ht => Or.inl (hU' t ht)) (fun t ht => ?_)
    by_cases h1 : t = F1
    · subst h1
      refine Or.inr ⟨?_, evTilt_back₁ F hJ1 hw1' w2 hl⟩
      rw [F.inner_sub, F.zero _ _ hp1, F.zero _ _ hJ1, sub_zero]
    · by_cases h2 : t = F2
      · subst h2
        refine Or.inr ⟨?_, evTilt_back₂ F hJ2 w1 hw2' hl.le⟩
        rw [F.inner_sub, F.zero _ _ hp2, F.zero _ _ hJ2, sub_zero]
      · exact Or.inl (hD' t ht h1 h2)
  have hsignJ := cell_rim_dets_same_two (by norm_num : 3 ≤ 4) F hx hiJ hcJ
    (hcellJ 1 zero_lt_one) (hcellJ 2 (by norm_num))
  have hsignp := cell_rim_dets_same_two (by norm_num : 3 ≤ 4) F hx hip hcp
    (hcellp 1 zero_lt_one) (hcellp 2 (by norm_num))
  have hnp : ¬ ((z o < z n1 ∧ z p < z n1 ∧ z J < z n1 ∧ z o < z n2 ∧ z p < z n2 ∧ z J < z n2) ∨
                (z n1 < z o ∧ z n1 < z p ∧ z n1 < z J ∧ z n2 < z o ∧ z n2 < z p ∧ z n2 < z J)) :=
    not_pierce_sep_gen hpierce
  have goJ : ∀ {a b d : ZMod 4}, b ≠ a → b ≠ a + 1 → d ≠ a → d ≠ a + 1 → d ≠ b →
      DepthSepZ (z4 (z o) (z n1) (z J) (z n2)) a b →
      (det3 (x (cJ (a + 1)) - x (cJ a)) (x (cJ d) - x (cJ b)) (x J - x p) < 0 ∧
        ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cJ i → q ≠ cJ (i + 1) →
          0 < det3 (x (cJ (i + 1)) - x (cJ i)) (x q - x (cJ i))
            ((x J - x p) + ε • ((1 : ℝ) • (x v1 - x p) + (x v2 - x p)))) ∧
         (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cJ i → q ≠ cJ (i + 1) →
          0 < det3 (x (cJ (i + 1)) - x (cJ i)) (x q - x (cJ i))
            ((x J - x p) + ε • ((2 : ℝ) • (x v1 - x p) + (x v2 - x p)))))) ∨
      (0 < det3 (x (cJ (a + 1)) - x (cJ a)) (x (cJ d) - x (cJ b)) (x J - x p) ∧
        ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cJ i → q ≠ cJ (i + 1) →
          det3 (x (cJ (i + 1)) - x (cJ i)) (x q - x (cJ i))
            ((x J - x p) + ε • ((1 : ℝ) • (x v1 - x p) + (x v2 - x p))) < 0) ∧
         (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cJ i → q ≠ cJ (i + 1) →
          det3 (x (cJ (i + 1)) - x (cJ i)) (x q - x (cJ i))
            ((x J - x p) + ε • ((2 : ℝ) • (x v1 - x p) + (x v2 - x p))) < 0))) →
      IsRupert (univ.image x) := by
    intro a b d hba hba1 hda hda1 hdb hzJ' hok
    have hz' : DepthSepZ (fun i => ⟪x (cJ i), x J - x p⟫) a b := by
      have heq : (fun i => ⟪x (cJ i), x J - x p⟫) = z4 (z o) (z n1) (z J) (z n2) := by
        ext i; fin_cases i <;> rfl
      rw [heq]; exact hzJ'
    have hcb : cJ b ≠ cJ a := fun h => hba (hiJ h)
    have hcb1 : cJ b ≠ cJ (a + 1) := fun h => hba1 (hiJ h)
    rcases hok with ⟨hneg, hr1, hr2⟩ | ⟨hpos, hr1, hr2⟩
    · refine edgeTilt_Rupert F hx hiJ hcJ hp1 hp2 hJ1 hJ2 hv1 hv1' hv2'
        hU hD hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and (ev_det3_sign_of_neg hneg)).mono fun ε ⟨hp, hn⟩ =>
          Or.inl ⟨hp a (cJ b) hcb hcb1, hn⟩
      · exact (hr2.and (ev_det3_sign_of_neg hneg)).mono fun ε ⟨hp, hn⟩ =>
          Or.inl ⟨hp a (cJ b) hcb hcb1, hn⟩
    · refine edgeTilt_Rupert F hx hiJ hcJ hp1 hp2 hJ1 hJ2 hv1 hv1' hv2'
        hU hD hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and (ev_det3_sign_of_pos hpos)).mono fun ε ⟨hn, hp⟩ =>
          Or.inr ⟨hn a (cJ b) hcb hcb1, hp⟩
      · exact (hr2.and (ev_det3_sign_of_pos hpos)).mono fun ε ⟨hn, hp⟩ =>
          Or.inr ⟨hn a (cJ b) hcb hcb1, hp⟩
  have gop : ∀ {a b d : ZMod 4}, b ≠ a → b ≠ a + 1 → d ≠ a → d ≠ a + 1 → d ≠ b →
      DepthSepZ (z4 (z o) (z n1) (z p) (z n2)) a b →
      (det3 (x (cp (a + 1)) - x (cp a)) (x (cp d) - x (cp b)) (x p - x J) < 0 ∧
        ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cp i → q ≠ cp (i + 1) →
          0 < det3 (x (cp (i + 1)) - x (cp i)) (x q - x (cp i))
            ((x p - x J) + ε • ((1 : ℝ) • (x w1 - x J) + (x w2 - x J)))) ∧
         (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cp i → q ≠ cp (i + 1) →
          0 < det3 (x (cp (i + 1)) - x (cp i)) (x q - x (cp i))
            ((x p - x J) + ε • ((2 : ℝ) • (x w1 - x J) + (x w2 - x J)))))) ∨
      (0 < det3 (x (cp (a + 1)) - x (cp a)) (x (cp d) - x (cp b)) (x p - x J) ∧
        ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cp i → q ≠ cp (i + 1) →
          det3 (x (cp (i + 1)) - x (cp i)) (x q - x (cp i))
            ((x p - x J) + ε • ((1 : ℝ) • (x w1 - x J) + (x w2 - x J))) < 0) ∧
         (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ cp i → q ≠ cp (i + 1) →
          det3 (x (cp (i + 1)) - x (cp i)) (x q - x (cp i))
            ((x p - x J) + ε • ((2 : ℝ) • (x w1 - x J) + (x w2 - x J))) < 0))) →
      IsRupert (univ.image x) := by
    intro a b d hba hba1 hda hda1 hdb hzp' hok
    have hz' : DepthSepZ (fun i => ⟪x (cp i), x p - x J⟫) a b := by
      have hsub : x p - x J = -u := by dsimp [u]; abel
      rw [hsub]
      refine ds_neg_of ?_
      have heq : (fun i => ⟪x (cp i), u⟫) = z4 (z o) (z n1) (z p) (z n2) := by
        ext i; fin_cases i <;> rfl
      rw [heq]; exact hzp'
    have hcb : cp b ≠ cp a := fun h => hba (hip h)
    have hcb1 : cp b ≠ cp (a + 1) := fun h => hba1 (hip h)
    rcases hok with ⟨hneg, hr1, hr2⟩ | ⟨hpos, hr1, hr2⟩
    · refine edgeTilt_Rupert F hx hip hcp hJ1 hJ2 hp1 hp2 hw1 hw1' hw2'
        hU' hD' hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and (ev_det3_sign_of_neg hneg)).mono fun ε ⟨hp, hn⟩ =>
          Or.inl ⟨hp a (cp b) hcb hcb1, hn⟩
      · exact (hr2.and (ev_det3_sign_of_neg hneg)).mono fun ε ⟨hp, hn⟩ =>
          Or.inl ⟨hp a (cp b) hcb hcb1, hn⟩
    · refine edgeTilt_Rupert F hx hip hcp hJ1 hJ2 hp1 hp2 hw1 hw1' hw2'
        hU' hD' hba hba1 hda hda1 hdb ?_ ?_ hz'
      · exact (hr1.and (ev_det3_sign_of_pos hpos)).mono fun ε ⟨hn, hp⟩ =>
          Or.inr ⟨hn a (cp b) hcb hcb1, hp⟩
      · exact (hr2.and (ev_det3_sign_of_pos hpos)).mono fun ε ⟨hn, hp⟩ =>
          Or.inr ⟨hn a (cp b) hcb hcb1, hp⟩
  have z01 : (0 + 1 : ZMod 4) = 1 := rfl
  have z11 : (1 + 1 : ZMod 4) = 2 := rfl
  have z21 : (2 + 1 : ZMod 4) = 3 := rfl
  have z31 : (3 + 1 : ZMod 4) = 0 := rfl
  -- Determinant identities connecting `cJ`/`cp` to `hs1`/`hs2` (written with `a + 1` for syntactic matching)
  have hs1_J03 : det3 (x (cJ (0 + 1)) - x (cJ 0)) (x (cJ 3) - x (cJ 2)) (x J - x p) =
      det3 (x n1 - x o) (x n2 - x J) (x J - x p) := by
    rw [z01]; rfl
  have hs1_J02 : det3 (x (cJ (0 + 1)) - x (cJ 0)) (x (cJ 2) - x (cJ 3)) (x J - x p) =
      -det3 (x n1 - x o) (x n2 - x J) (x J - x p) := by
    rw [z01]; dsimp [cJ]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs1_J21 : det3 (x (cJ (2 + 1)) - x (cJ 2)) (x (cJ 1) - x (cJ 0)) (x J - x p) =
      -det3 (x n1 - x o) (x n2 - x J) (x J - x p) := by
    rw [z21]; dsimp [cJ]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs1_J20 : det3 (x (cJ (2 + 1)) - x (cJ 2)) (x (cJ 0) - x (cJ 1)) (x J - x p) =
      det3 (x n1 - x o) (x n2 - x J) (x J - x p) := by
    rw [z21]; dsimp [cJ]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs2_J10 : det3 (x (cJ (1 + 1)) - x (cJ 1)) (x (cJ 0) - x (cJ 3)) (x J - x p) =
      det3 (x J - x n1) (x o - x n2) (x J - x p) := by
    rw [z11]; rfl
  have hs2_J13 : det3 (x (cJ (1 + 1)) - x (cJ 1)) (x (cJ 3) - x (cJ 0)) (x J - x p) =
      -det3 (x J - x n1) (x o - x n2) (x J - x p) := by
    rw [z11]; dsimp [cJ]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs2_J32 : det3 (x (cJ (3 + 1)) - x (cJ 3)) (x (cJ 2) - x (cJ 1)) (x J - x p) =
      -det3 (x J - x n1) (x o - x n2) (x J - x p) := by
    rw [z31]; dsimp [cJ]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs2_J31 : det3 (x (cJ (3 + 1)) - x (cJ 3)) (x (cJ 1) - x (cJ 2)) (x J - x p) =
      det3 (x J - x n1) (x o - x n2) (x J - x p) := by
    rw [z31]; dsimp [cJ]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs1_p02 : det3 (x (cp (0 + 1)) - x (cp 0)) (x (cp 2) - x (cp 3)) (x p - x J) =
      det3 (x n1 - x o) (x n2 - x J) (x J - x p) := by
    rw [z01]; dsimp [cp]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs1_p03 : det3 (x (cp (0 + 1)) - x (cp 0)) (x (cp 3) - x (cp 2)) (x p - x J) =
      -det3 (x n1 - x o) (x n2 - x J) (x J - x p) := by
    rw [z01]; dsimp [cp]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs1_p20 : det3 (x (cp (2 + 1)) - x (cp 2)) (x (cp 0) - x (cp 1)) (x p - x J) =
      -det3 (x n1 - x o) (x n2 - x J) (x J - x p) := by
    rw [z21]; dsimp [cp]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs1_p21 : det3 (x (cp (2 + 1)) - x (cp 2)) (x (cp 1) - x (cp 0)) (x p - x J) =
      det3 (x n1 - x o) (x n2 - x J) (x J - x p) := by
    rw [z21]; dsimp [cp]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs2_p13 : det3 (x (cp (1 + 1)) - x (cp 1)) (x (cp 3) - x (cp 0)) (x p - x J) =
      det3 (x J - x n1) (x o - x n2) (x J - x p) := by
    rw [z11]; dsimp [cp]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs2_p10 : det3 (x (cp (1 + 1)) - x (cp 1)) (x (cp 0) - x (cp 3)) (x p - x J) =
      -det3 (x J - x n1) (x o - x n2) (x J - x p) := by
    rw [z11]; dsimp [cp]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs2_p31 : det3 (x (cp (3 + 1)) - x (cp 3)) (x (cp 1) - x (cp 2)) (x p - x J) =
      -det3 (x J - x n1) (x o - x n2) (x J - x p) := by
    rw [z31]; dsimp [cp]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hs2_p32 : det3 (x (cp (3 + 1)) - x (cp 3)) (x (cp 2) - x (cp 1)) (x p - x J) =
      det3 (x J - x n1) (x o - x n2) (x J - x p) := by
    rw [z31]; dsimp [cp]; simp only [det3_expand, PiLp.sub_apply]; ring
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
  have hd_neg_u : x p - x J = -u := by dsimp [u]; abel
  rcases hsignJ with ⟨hrJ1, hrJ2⟩ | ⟨hrJ1, hrJ2⟩ <;>
    rcases hsignp with ⟨hrp1, hrp2⟩ | ⟨hrp1, hrp2⟩
  · -- Both `hsignJ > 0` and `hsignp > 0`: impossible (`hs1 = 0`)
    exfalso
    have hJ_J := htend_ge0 (hrJ1.mono fun _ h => h 0 J hoJ_ne.symm hn1J_ne.symm)
    have hJ_n2 := htend_ge0 (hrJ1.mono fun _ h => h 0 n2 hon2_ne.symm hn1n2_ne.symm)
    have hp_p := htend_ge0_neg (by
      rw [← hd_neg_u]; exact hrp1.mono fun _ h => h 0 p hop_ne.symm hn1p_ne.symm)
    have hp_n2 := htend_ge0_neg (by
      rw [← hd_neg_u]; exact hrp1.mono fun _ h => h 0 n2 hon2_ne.symm hn1n2_ne.symm)
    change 0 ≤ det3 (x n1 - x o) (x J - x o) u at hJ_J
    change 0 ≤ det3 (x n1 - x o) (x n2 - x o) u at hJ_n2
    change 0 ≤ det3 (x n1 - x o) (x p - x o) (-u) at hp_p
    change 0 ≤ det3 (x n1 - x o) (x n2 - x o) (-u) at hp_n2
    have heqJ : det3 (x n1 - x o) (x J - x o) u = -det3 (x n1 - x o) (x p - x o) (-u) := by
      dsimp [u]; simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply]; ring
    have heqn2 : det3 (x n1 - x o) (x n2 - x o) u = -det3 (x n1 - x o) (x n2 - x o) (-u) := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply]; ring
    have hdiff : det3 (x n1 - x o) (x n2 - x J) u =
        det3 (x n1 - x o) (x n2 - x o) u - det3 (x n1 - x o) (x J - x o) u := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    apply hs1; rw [hdiff]; linarith
  · -- `hsignJ > 0`, `hsignp < 0`
    rcases lt_or_gt_of_ne hs1 with h1n | h1p <;> rcases lt_or_gt_of_ne hs2 with h2n | h2p
    · -- hs1 < 0, hs2 < 0: P4 = (0,2), (1,3), (2,1), (3,2)
      rcases quad_cover_P4 hz_pJ hon1 hon2 hop hoJ hn1n2 hn1p hn1J hn2p hn2J hnp with
        h | h | h | h | h | h | h | h
      · exact goJ (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_J03 ▸ h1n, hrJ1, hrJ2⟩)
      · exact goJ (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_J10 ▸ h2n, hrJ1, hrJ2⟩)
      · exact goJ (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_J20 ▸ h1n, hrJ1, hrJ2⟩)
      · exact goJ (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_J31 ▸ h2n, hrJ1, hrJ2⟩)
      · exact gop (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_p03 ▸ neg_pos.mpr h1n, hrp1, hrp2⟩)
      · exact gop (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_p10 ▸ neg_pos.mpr h2n, hrp1, hrp2⟩)
      · exact gop (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_p20 ▸ neg_pos.mpr h1n, hrp1, hrp2⟩)
      · exact gop (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_p31 ▸ neg_pos.mpr h2n, hrp1, hrp2⟩)
    · -- hs1 < 0, hs2 > 0: P3 = (0,2), (1,0), (2,1), (3,1)
      rcases quad_cover_P3 hz_pJ hon1 hon2 hop hoJ hn1n2 hn1p hn1J hn2p hn2J hnp with
        h | h | h | h | h | h | h | h
      · exact goJ (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_J03 ▸ h1n, hrJ1, hrJ2⟩)
      · exact goJ (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_J13 ▸ neg_lt_zero.mpr h2p, hrJ1, hrJ2⟩)
      · exact goJ (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_J20 ▸ h1n, hrJ1, hrJ2⟩)
      · exact goJ (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_J32 ▸ neg_lt_zero.mpr h2p, hrJ1, hrJ2⟩)
      · exact gop (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_p03 ▸ neg_pos.mpr h1n, hrp1, hrp2⟩)
      · exact gop (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_p13 ▸ h2p, hrp1, hrp2⟩)
      · exact gop (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_p20 ▸ neg_pos.mpr h1n, hrp1, hrp2⟩)
      · exact gop (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_p32 ▸ h2p, hrp1, hrp2⟩)
    · -- hs1 > 0, hs2 < 0: P1 = (0,3), (1,3), (2,0), (3,2)
      rcases quad_cover_P1 hz_pJ hon1 hon2 hop hoJ hn1n2 hn1p hn1J hn2p hn2J hnp with
        h | h | h | h | h | h | h | h
      · exact goJ (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_J02 ▸ neg_lt_zero.mpr h1p, hrJ1, hrJ2⟩)
      · exact goJ (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_J10 ▸ h2n, hrJ1, hrJ2⟩)
      · exact goJ (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_J21 ▸ neg_lt_zero.mpr h1p, hrJ1, hrJ2⟩)
      · exact goJ (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_J31 ▸ h2n, hrJ1, hrJ2⟩)
      · exact gop (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_p02 ▸ h1p, hrp1, hrp2⟩)
      · exact gop (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_p10 ▸ neg_pos.mpr h2n, hrp1, hrp2⟩)
      · exact gop (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_p21 ▸ h1p, hrp1, hrp2⟩)
      · exact gop (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_p31 ▸ neg_pos.mpr h2n, hrp1, hrp2⟩)
    · -- hs1 > 0, hs2 > 0: P2 = (0,3), (1,0), (2,0), (3,1)
      rcases quad_cover_P2 hz_pJ hon1 hon2 hop hoJ hn1n2 hn1p hn1J hn2p hn2J hnp with
        h | h | h | h | h | h | h | h
      · exact goJ (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_J02 ▸ neg_lt_zero.mpr h1p, hrJ1, hrJ2⟩)
      · exact goJ (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_J13 ▸ neg_lt_zero.mpr h2p, hrJ1, hrJ2⟩)
      · exact goJ (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_J21 ▸ neg_lt_zero.mpr h1p, hrJ1, hrJ2⟩)
      · exact goJ (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_J32 ▸ neg_lt_zero.mpr h2p, hrJ1, hrJ2⟩)
      · exact gop (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_p02 ▸ h1p, hrp1, hrp2⟩)
      · exact gop (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_p13 ▸ h2p, hrp1, hrp2⟩)
      · exact gop (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_p21 ▸ h1p, hrp1, hrp2⟩)
      · exact gop (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_p32 ▸ h2p, hrp1, hrp2⟩)
  · -- `hsignJ < 0`, `hsignp > 0`
    rcases lt_or_gt_of_ne hs1 with h1n | h1p <;> rcases lt_or_gt_of_ne hs2 with h2n | h2p
    · -- hs1 < 0, hs2 < 0: P2 = (0,3), (1,0), (2,0), (3,1)
      rcases quad_cover_P2 hz_pJ hon1 hon2 hop hoJ hn1n2 hn1p hn1J hn2p hn2J hnp with
        h | h | h | h | h | h | h | h
      · exact goJ (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_J02 ▸ neg_pos.mpr h1n, hrJ1, hrJ2⟩)
      · exact goJ (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_J13 ▸ neg_pos.mpr h2n, hrJ1, hrJ2⟩)
      · exact goJ (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_J21 ▸ neg_pos.mpr h1n, hrJ1, hrJ2⟩)
      · exact goJ (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_J32 ▸ neg_pos.mpr h2n, hrJ1, hrJ2⟩)
      · exact gop (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_p02 ▸ h1n, hrp1, hrp2⟩)
      · exact gop (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_p13 ▸ h2n, hrp1, hrp2⟩)
      · exact gop (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_p21 ▸ h1n, hrp1, hrp2⟩)
      · exact gop (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_p32 ▸ h2n, hrp1, hrp2⟩)
    · -- hs1 < 0, hs2 > 0: P1 = (0,3), (1,3), (2,0), (3,2)
      rcases quad_cover_P1 hz_pJ hon1 hon2 hop hoJ hn1n2 hn1p hn1J hn2p hn2J hnp with
        h | h | h | h | h | h | h | h
      · exact goJ (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_J02 ▸ neg_pos.mpr h1n, hrJ1, hrJ2⟩)
      · exact goJ (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_J10 ▸ h2p, hrJ1, hrJ2⟩)
      · exact goJ (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_J21 ▸ neg_pos.mpr h1n, hrJ1, hrJ2⟩)
      · exact goJ (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_J31 ▸ h2p, hrJ1, hrJ2⟩)
      · exact gop (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_p02 ▸ h1n, hrp1, hrp2⟩)
      · exact gop (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_p10 ▸ neg_lt_zero.mpr h2p, hrp1, hrp2⟩)
      · exact gop (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_p21 ▸ h1n, hrp1, hrp2⟩)
      · exact gop (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_p31 ▸ neg_lt_zero.mpr h2p, hrp1, hrp2⟩)
    · -- hs1 > 0, hs2 < 0: P3 = (0,2), (1,0), (2,1), (3,1)
      rcases quad_cover_P3 hz_pJ hon1 hon2 hop hoJ hn1n2 hn1p hn1J hn2p hn2J hnp with
        h | h | h | h | h | h | h | h
      · exact goJ (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_J03 ▸ h1p, hrJ1, hrJ2⟩)
      · exact goJ (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_J13 ▸ neg_pos.mpr h2n, hrJ1, hrJ2⟩)
      · exact goJ (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_J20 ▸ h1p, hrJ1, hrJ2⟩)
      · exact goJ (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_J32 ▸ neg_pos.mpr h2n, hrJ1, hrJ2⟩)
      · exact gop (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_p03 ▸ neg_lt_zero.mpr h1p, hrp1, hrp2⟩)
      · exact gop (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_p13 ▸ h2n, hrp1, hrp2⟩)
      · exact gop (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_p20 ▸ neg_lt_zero.mpr h1p, hrp1, hrp2⟩)
      · exact gop (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_p32 ▸ h2n, hrp1, hrp2⟩)
    · -- hs1 > 0, hs2 > 0: P4 = (0,2), (1,3), (2,1), (3,2)
      rcases quad_cover_P4 hz_pJ hon1 hon2 hop hoJ hn1n2 hn1p hn1J hn2p hn2J hnp with
        h | h | h | h | h | h | h | h
      · exact goJ (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_J03 ▸ h1p, hrJ1, hrJ2⟩)
      · exact goJ (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_J10 ▸ h2p, hrJ1, hrJ2⟩)
      · exact goJ (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs1_J20 ▸ h1p, hrJ1, hrJ2⟩)
      · exact goJ (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inr ⟨hs2_J31 ▸ h2p, hrJ1, hrJ2⟩)
      · exact gop (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_p03 ▸ neg_lt_zero.mpr h1p, hrp1, hrp2⟩)
      · exact gop (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_p10 ▸ neg_lt_zero.mpr h2p, hrp1, hrp2⟩)
      · exact gop (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs1_p20 ▸ neg_lt_zero.mpr h1p, hrp1, hrp2⟩)
      · exact gop (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h (Or.inl ⟨hs2_p31 ▸ neg_lt_zero.mpr h2p, hrp1, hrp2⟩)
  · -- Both `hsignJ < 0` and `hsignp < 0`: impossible (`hs1 = 0`)
    exfalso
    have hJ_J := htend_le0 (hrJ1.mono fun _ h => h 0 J hoJ_ne.symm hn1J_ne.symm)
    have hJ_n2 := htend_le0 (hrJ1.mono fun _ h => h 0 n2 hon2_ne.symm hn1n2_ne.symm)
    have hp_p := htend_le0_neg (by
      rw [← hd_neg_u]; exact hrp1.mono fun _ h => h 0 p hop_ne.symm hn1p_ne.symm)
    have hp_n2 := htend_le0_neg (by
      rw [← hd_neg_u]; exact hrp1.mono fun _ h => h 0 n2 hon2_ne.symm hn1n2_ne.symm)
    change det3 (x n1 - x o) (x J - x o) u ≤ 0 at hJ_J
    change det3 (x n1 - x o) (x n2 - x o) u ≤ 0 at hJ_n2
    change det3 (x n1 - x o) (x p - x o) (-u) ≤ 0 at hp_p
    change det3 (x n1 - x o) (x n2 - x o) (-u) ≤ 0 at hp_n2
    have heqJ : det3 (x n1 - x o) (x J - x o) u = -det3 (x n1 - x o) (x p - x o) (-u) := by
      dsimp [u]; simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply]; ring
    have heqn2 : det3 (x n1 - x o) (x n2 - x o) u = -det3 (x n1 - x o) (x n2 - x o) (-u) := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply]; ring
    have hdiff : det3 (x n1 - x o) (x n2 - x J) u =
        det3 (x n1 - x o) (x n2 - x o) u - det3 (x n1 - x o) (x J - x o) u := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    apply hs1; rw [hdiff]; linarith

/-! ### Band (`o = 0, n1 = 2, n2 = 4, p = 3, J = 6`) as an instance of `isRupert_edgeQuad` -/

private def cBand36' : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
private def cBand63' : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
private def UBand36' : Finset (Fin 9) := {0, 1, 4, 5}
private def DnBand36' : Finset (Fin 9) := {2, 3, 6, 7, 8}
private def UBand63' : Finset (Fin 9) := {2, 3, 6}
private def DnBand63' : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}

/-- **Band (`36 / 63`) via `isRupert_edgeQuad`**: `o = 0, n1 = 2, n2 = 4, p = 3, J = 6`,
`F1 = 7 (236)`, `F2 = 8 (346)`, `v1 = w1 = 4`, `v2 = w2 = 2`. -/
theorem isRupert_band_of_edgeQuad {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hA : 0 < ⟪F.N 0, x 6 - x 3⟫) (hC : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (hs1 : det3 (x 2 - x 0) (x 4 - x 6) (x 6 - x 3) ≠ 0)
    (hs2 : det3 (x 6 - x 2) (x 0 - x 4) (x 6 - x 3) ≠ 0)
    (hpierce : ∃ a b c m1 m2 : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < m1 ∧ 0 < m2 ∧
      a + b + c = 1 ∧ m1 + m2 = 1 ∧
      a • x 0 + b • x 3 + c • x 6 = m1 • x 2 + m2 • x 4)
    (hdist : ∀ i ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)),
      ∀ j ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)),
      i ≠ j → ({i, j} : Finset (Fin 7)) ≠ {3, 6} →
      ⟪x i - x j, x 6 - x 3⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  refine isRupert_edgeQuad F (EdgeViewLink.inj_of_fac24 F)
    (o := 0) (n1 := 2) (n2 := 4) (p := 3) (J := 6) (F1 := 7) (F2 := 8)
    (v1 := 4) (v2 := 2) (w1 := 4) (w2 := 2)
    (UJ := UBand36') (DJ := DnBand36') (Up := UBand63') (Dp := DnBand63')
    (show S0xCycUD T24.SAT.s0x_S24 cBand36' UBand36' DnBand36' by decide)
    (show S0xCycUD T24.SAT.s0x_S24 cBand63' UBand63' DnBand63' by decide)
    (by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide))
    (by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ?_ hs1 hs2 hpierce hdist
  · intro t ht; fin_cases t <;> simp [UBand36'] at ht <;> dsimp
    · exact hA
    · exact up_of_mem_not_mem F 1 (by decide) (by decide)
    · exact up_of_mem_not_mem F 4 (by decide) (by decide)
    · exact up_of_mem_not_mem F 5 (by decide) (by decide)
  · intro t ht h7 h8; fin_cases t <;> simp [DnBand36'] at ht <;> dsimp
    · exact hC
    · exact dn_of_mem_not_mem F 3 (by decide) (by decide)
    · exact dn_of_mem_not_mem F 6 (by decide) (by decide)
    · exact absurd rfl h7
    · exact absurd rfl h8
  · intro t ht; fin_cases t <;> simp [UBand63'] at ht <;> dsimp
    · have heq : ⟪F.N 2, x 3 - x 6⟫ = -⟪F.N 2, x 6 - x 3⟫ := by rw [← inner_neg_right]; simp
      rw [heq]; exact neg_pos.mpr hC
    · exact up_of_mem_not_mem F 3 (by decide) (by decide)
    · exact up_of_mem_not_mem F 6 (by decide) (by decide)
  · intro t ht h7 h8; fin_cases t <;> simp [DnBand63'] at ht <;> dsimp
    · have heq : ⟪F.N 0, x 3 - x 6⟫ = -⟪F.N 0, x 6 - x 3⟫ := by rw [← inner_neg_right]; simp
      rw [heq]; exact neg_lt_zero.mpr hA
    · exact dn_of_mem_not_mem F 1 (by decide) (by decide)
    · exact dn_of_mem_not_mem F 4 (by decide) (by decide)
    · exact dn_of_mem_not_mem F 5 (by decide) (by decide)
    · exact absurd rfl h7
    · exact absurd rfl h8

#print axioms isRupert_edgeQuad
#print axioms isRupert_band_of_edgeQuad

end Minimality.EdgeQuad
