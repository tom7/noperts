module
public import MathlibSubset
public import Minimality.Type24MerC6C10
public import Minimality.Type24OffOB1DW9

/-!
# Type 24 off-`OB1`: tie-breaking the `R25z` equation strata (job TIEBRK)

nopert229 notes/TIEBRK-SPEC.md.  A tie at the base view `u0` of a chord slide `u0 + t σ e` is broken at first order:
every base letter `L(u0) > 0` is replaced by its germ `L(u0) > 0 ∨ (L(u0) = 0 ∧ σ L(e) > 0)`.  This file has the germ
lemmas, the two tie-breaking slide engines (diagonal chord and edge chord; the old engines
`r25z_faceChordView_slide_cr`, `faceChordView_of_rimCert_slide` are untouched) and the stratum lemmas.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.Mer

/-- germ sign of `t ↦ ⟪v, u0 + t • (σ • e)⟫` at `0+`: negative -/
def GermNeg (v u0 e : ℝ³) (σ : ℝ) : Prop := ⟪v, u0⟫ < 0 ∨ (⟪v, u0⟫ = 0 ∧ σ * ⟪v, e⟫ < 0)

/-- germ sign: positive -/
def GermPos (v u0 e : ℝ³) (σ : ℝ) : Prop := 0 < ⟪v, u0⟫ ∨ (⟪v, u0⟫ = 0 ∧ 0 < σ * ⟪v, e⟫)

private theorem tieb_inner_slide (v u0 e : ℝ³) (σ t : ℝ) :
    ⟪v, u0 + t • (σ • e)⟫ = ⟪v, u0⟫ + t * (σ * ⟪v, e⟫) := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

private theorem tieb_germNeg {v u0 e : ℝ³} {σ : ℝ} (h : GermNeg v u0 e σ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪v, u0 + t • (σ • e)⟫ < 0 := by
  rcases h with h | ⟨h0, h1⟩
  · have hcont : ContinuousAt (fun t : ℝ => ⟪v, u0⟫ + t * (σ * ⟪v, e⟫)) 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪v, u0⟫ + t * (σ * ⟪v, e⟫) < 0 :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using h))
    exact this.mono fun t ht => by rw [tieb_inner_slide]; exact ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [tieb_inner_slide, h0, zero_add]
    exact mul_neg_of_pos_of_neg ht h1

private theorem tieb_germPos {v u0 e : ℝ³} {σ : ℝ} (h : GermPos v u0 e σ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪v, u0 + t • (σ • e)⟫ := by
  rcases h with h | ⟨h0, h1⟩
  · have hcont : ContinuousAt (fun t : ℝ => ⟪v, u0⟫ + t * (σ * ⟪v, e⟫)) 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪v, u0⟫ + t * (σ * ⟪v, e⟫) :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by simpa using h))
    exact this.mono fun t ht => by rw [tieb_inner_slide]; exact ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [tieb_inner_slide, h0, zero_add]
    exact mul_pos ht h1

theorem tieb_germNe {v u0 e : ℝ³} {σ : ℝ} (hσ : σ ≠ 0) (h : ⟪v, u0⟫ ≠ 0 ∨ ⟪v, e⟫ ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪v, u0 + t • (σ • e)⟫ ≠ 0 := by
  by_cases h0 : ⟪v, u0⟫ = 0
  · have h1 : ⟪v, e⟫ ≠ 0 := h.resolve_left (not_not.mpr h0)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [tieb_inner_slide, h0, zero_add]
    exact mul_ne_zero (ne_of_gt ht) (mul_ne_zero hσ h1)
  · rcases lt_or_gt_of_ne h0 with hl | hg
    · exact (tieb_germNeg (v := v) (u0 := u0) (e := e) (σ := σ) (Or.inl hl)).mono fun _ h => h.ne
    · exact (tieb_germPos (v := v) (u0 := u0) (e := e) (σ := σ) (Or.inl hg)).mono fun _ h => h.ne'

/-- the midpoint parameter stays in `(0,1)` along the slide (`s' = s - t δ σ`), also at the ends. -/
private theorem tieb_mid_ev {s δ σ : ℝ}
    (h : (0 < s ∧ s < 1) ∨ (s = 1 ∧ 0 < σ * δ) ∨ (s = 0 ∧ σ * δ < 0)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < s - t * δ * σ ∧ s - t * δ * σ < 1 := by
  rcases h with ⟨hs, hs1⟩ | ⟨rfl, hp⟩ | ⟨rfl, hn⟩
  · have hcont : ContinuousAt (fun t : ℝ => s - t * δ * σ) 0 := by
      have : (fun t : ℝ => s - t * δ * σ) = fun t : ℝ => s - t * (δ * σ) := by ext t; ring
      rw [this]; exact (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioo_mem_nhds (a := (0 : ℝ)) (b := 1) (by simpa using hs) (by simpa using hs1))
  · have hpos : 0 < 1 / (σ * δ) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with t ⟨ht, htl⟩
    have h1 : t * (σ * δ) < 1 := by rwa [lt_div_iff₀ hp] at htl
    have h2 : 0 < t * (σ * δ) := mul_pos ht hp
    constructor <;> nlinarith
  · have hn' : 0 < -(σ * δ) := by linarith
    have hpos : 0 < 1 / (-(σ * δ)) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with t ⟨ht, htl⟩
    have h1 : t * (-(σ * δ)) < 1 := by rwa [lt_div_iff₀ hn'] at htl
    have h2 : 0 < t * (-(σ * δ)) := mul_pos ht hn'
    constructor <;> nlinarith

private theorem tieb_mid_x (xa e u0 xq : ℝ³) (σ δ s t : ℝ) (hx : xq = xa + s • e + δ • u0) :
    xq = xa + (s - t * δ * σ) • e + δ • (u0 + t • (σ • e)) := by
  rw [hx]; ext j; simp; ring

private theorem tieb_chord_ne {e u0 : ℝ³} {σ : ℝ} (hσ : σ ≠ 0) (he : e ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪e, u0 + t • (σ • e)⟫ ≠ 0 := by
  have hee_pos : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr he
  exact tieb_germNe hσ (Or.inr hee_pos.ne')

/-- distinct depths along the slide, from the germ letters on every non-chord pair -/
private theorem tieb_inj_ev {k : ℕ} [NeZero k] {x : Fin 7 → ℝ³} (r : ZMod k → Fin 7) (a : ZMod k) (u0 : ℝ³)
    (σ : ℝ) (hσ : σ ≠ 0) (he : x (r (a + 1)) - x (r a) ≠ 0)
    (hinj : ∀ i j : ZMod k, i ≠ j → ({i, j} : Finset (ZMod k)) ≠ {a, a + 1} →
      ⟪x (r i) - x (r j), u0⟫ ≠ 0 ∨ ⟪x (r i) - x (r j), x (r (a + 1)) - x (r a)⟫ ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Function.Injective fun i : ZMod k => ⟪x (r i), u0 + t • (σ • (x (r (a + 1)) - x (r a)))⟫ := by
  set e := x (r (a + 1)) - x (r a)
  have h_chord_ne : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪e, u0 + t • (σ • e)⟫ ≠ 0 := tieb_chord_ne hσ he
  have h_pairs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : ZMod k, i ≠ j →
      ⟪x (r i) - x (r j), u0 + t • (σ • e)⟫ ≠ 0 := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · by_cases hpair : ({i, j} : Finset (ZMod k)) = {a, a + 1}
      · refine h_chord_ne.mono fun t ht _ => ?_
        have hmem : i ∈ ({a, a + 1} : Finset (ZMod k)) ∧ j ∈ ({a, a + 1} : Finset (ZMod k)) := by
          rw [← hpair]; exact ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hij
        · rw [show x (r i) - x (r (i + 1)) = -(x (r (i + 1)) - x (r i)) by abel, inner_neg_left]
          exact neg_ne_zero.mpr ht
        · exact ht
        · exact absurd rfl hij
      · exact (tieb_germNe hσ (hinj i j hij hpair)).mono fun _ h _ => h
  refine h_pairs.mono fun t ht i j hij => ?_
  by_contra hne
  apply ht i j hne
  dsimp at hij
  rw [inner_sub_left, hij, sub_self]

private theorem tieb_sg_ev {k : ℕ} [NeZero k] {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (a : ZMod k)
    (tn tp : ZMod k → Fin 9) (u0 e : ℝ³) (σ : ℝ)
    (hsg : ∀ i, i ≠ a → GermNeg (F.N (tn i)) u0 e σ ∧ GermPos (F.N (tp i)) u0 e σ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : ZMod k, i ≠ a →
      ⟪F.N (tn i), u0 + t • (σ • e)⟫ < 0 ∧ 0 < ⟪F.N (tp i), u0 + t • (σ • e)⟫ := by
  rw [eventually_all]
  intro i
  by_cases hia : i = a
  · exact Eventually.of_forall fun _ hi => absurd hia hi
  · exact ((tieb_germNeg (hsg i hia).1).and (tieb_germPos (hsg i hia).2)).mono fun _ h _ => h

private theorem tieb_mid_all {k : ℕ} [NeZero k] {x : Fin 7 → ℝ³} (T : Fin 9) (r : ZMod k → Fin 7) (a : ZMod k)
    (u0 : ℝ³) (σ : ℝ)
    (hmid : ∀ q ∈ s0x_S24 T, (∀ j, q ≠ r j) → ∃ s δ : ℝ, δ ≠ 0 ∧
      ((0 < s ∧ s < 1) ∨ (s = 1 ∧ 0 < σ * δ) ∨ (s = 0 ∧ σ * δ < 0)) ∧
      x q = x (r a) + s • (x (r (a + 1)) - x (r a)) + δ • u0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q ∈ s0x_S24 T, (∀ j, q ≠ r j) →
      ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
        x q = x (r a) + s • (x (r (a + 1)) - x (r a)) +
          δ • (u0 + t • (σ • (x (r (a + 1)) - x (r a)))) := by
  rw [eventually_all]
  intro q
  by_cases hqT : q ∈ s0x_S24 T
  · by_cases hqr : ∀ j, q ≠ r j
    · obtain ⟨s, δ, hδ, hs, hx⟩ := hmid q hqT hqr
      refine (tieb_mid_ev (δ := δ) hs).mono fun t ht _ _ => ?_
      exact ⟨s - t * δ * σ, δ, ht.1, ht.2, hδ, tieb_mid_x _ _ _ _ σ δ s t hx⟩
    · exact Eventually.of_forall fun _ _ h => absurd h hqr
  · exact Eventually.of_forall fun _ h => absurd h hqT

private theorem tieb_he_ne {k : ℕ} [NeZero k] {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (T : Fin 9)
    (r : ZMod k → Fin 7) (a : ZMod k) (tn tp sp : ZMod k → Fin 9) (hcert : RimCert T r a tn tp sp) :
    x (r (a + 1)) - x (r a) ≠ 0 ∧ ⟪F.N T, x (r (a + 1)) - x (r a)⟫ = 0 := by
  constructor
  · intro h0
    have hsp := hcert.2.2.2.1 a
    have h1 := F.zero (sp a) (r a) hsp.1
    have h2 := F.neg (sp a) (r (a + 1)) hsp.2
    have heq : x (r (a + 1)) = x (r a) := sub_eq_zero.mp h0
    rw [heq, h1] at h2
    exact lt_irrefl 0 h2
  · have hc := hcert.2.2.1
    have := (F.hN T (x (r (a + 1))) (x (r a))).symm
    rw [F.zero T (r (a + 1)) hc.2.1, F.zero T (r a) hc.1, sub_self] at this
    exact this

/-- **Tie-breaking chord-slide engine, diagonal chord** (`r25z_faceChordView_slide_cr` with germ letters). -/
theorem tieb_faceChordView_slide_cr {k : ℕ} [NeZero k] (hk : 3 ≤ k) {x : Fin 7 → ℝ³}
    (F : S0xFac 9 s0x_S24 x) (T : Fin 9) (u0 : ℝ³) (σ : ℝ) (r : ZMod k → Fin 7) (a : ZMod k)
    (tn tp sp : ZMod k → Fin 9) (hcert : RimCert T r a tn tp sp)
    (hnu : ⟪F.N T, u0⟫ = 0)
    (hsg : ∀ i, i ≠ a → GermNeg (F.N (tn i)) u0 (x (r (a + 1)) - x (r a)) σ ∧
      GermPos (F.N (tp i)) u0 (x (r (a + 1)) - x (r a)) σ)
    (hcr : cross u0 (x (r (a + 1)) - x (r a)) ≠ 0)
    (hmid : ∀ q ∈ s0x_S24 T, (∀ j, q ≠ r j) → ∃ s δ : ℝ, δ ≠ 0 ∧
      ((0 < s ∧ s < 1) ∨ (s = 1 ∧ 0 < σ * δ) ∨ (s = 0 ∧ σ * δ < 0)) ∧
      x q = x (r a) + s • (x (r (a + 1)) - x (r a)) + δ • u0)
    (hinj : ∀ i j : ZMod k, i ≠ j → ({i, j} : Finset (ZMod k)) ≠ {a, a + 1} →
      ⟪x (r i) - x (r j), u0⟫ ≠ 0 ∨ ⟪x (r i) - x (r j), x (r (a + 1)) - x (r a)⟫ ≠ 0)
    (hσ : σ ≠ 0)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (r i)) (u0 + t • (σ • (x (r (a + 1)) - x (r a)))))
    (hfar : ∃ w, r w ∉ s0x_S24 T ∧
      (∀ m, m ≠ w → r m ∉ s0x_S24 T → F.f T (x (r w)) < F.f T (x (r m))) ∧
      (⟪F.N T, cross (x (r (a + 1)) - x (r a)) (x (r w) - x (r a))⟫ ≠ 0 ∨
        ⟪x (r w) - x (r a), x (r (a + 1)) - x (r a)⟫ < 0 ∨
        ⟪x (r w) - x (r (a + 1)), x (r a) - x (r (a + 1))⟫ < 0)) :
    FaceChordView F T := by
  obtain ⟨he_ne, hNT_e⟩ := tieb_he_ne F T r a tn tp sp hcert
  set e := x (r (a + 1)) - x (r a)
  have h_ca : ∀ᶠ t in 𝓝[>] (0 : ℝ), cross (u0 + t • (σ • e)) e ≠ 0 :=
    Eventually.of_forall fun t => by
      rw [show cross (u0 + t • (σ • e)) e = cross u0 e by
        ext j; fin_cases j <;> simp [cross] <;> ring]
      exact hcr
  have h_all := (tieb_sg_ev F a tn tp u0 e σ hsg).and (h_ca.and ((tieb_mid_all (x := x) T r a u0 σ hmid).and
    ((tieb_inj_ev (x := x) r a u0 σ hσ he_ne hinj).and hz)))
  obtain ⟨t, hsg_t, hca_t, hmid_t, hinj_t, hz_t⟩ := h_all.exists
  have hnu_t : ⟪F.N T, u0 + t • (σ • e)⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hnu, hNT_e, mul_zero,
      mul_zero, add_zero]
  exact faceChordView_of_rimCert_cr hk F T (u0 + t • (σ • e)) r a tn tp sp hcert
    hnu_t hsg_t hca_t hmid_t hinj_t hz_t hfar

end Minimality.T24.Mer

namespace Minimality.T24.OSpec

open Minimality.T24.Mer Minimality.T24.Stmt Minimality.T24.Reg Minimality.T24.A19

variable {x : Fin 7 → ℝ³}

/-! ## 3.1 Cross lemmas at `Y = 0` -/

/-! ## 3.2 `N0` and `N1` strata: `K32` / `K36` with weak letters -/

/-! ## 3.3 `z1 = z0` stratum: `X2` / `X6` with germ depth letters -/

/-! ## 3.4 `Y = 0` stratum: facet `7` slides -/

/-! ## 3.5 The reduced final statement -/

end Minimality.T24.OSpec
