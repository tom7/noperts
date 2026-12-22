module
public import Minimality.Type24OffOB1R25z
public import Minimality.Type24OffOB1All12
public import Minimality.Type24OffOB1R25zCx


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

theorem tieb_inner_slide (v u0 e : ℝ³) (σ t : ℝ) :
    ⟪v, u0 + t • (σ • e)⟫ = ⟪v, u0⟫ + t * (σ * ⟪v, e⟫) := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

theorem tieb_germNeg {v u0 e : ℝ³} {σ : ℝ} (h : GermNeg v u0 e σ) :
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

theorem tieb_germPos {v u0 e : ℝ³} {σ : ℝ} (h : GermPos v u0 e σ) :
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
theorem tieb_mid_ev {s δ σ : ℝ}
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

theorem tieb_mid_x (xa e u0 xq : ℝ³) (σ δ s t : ℝ) (hx : xq = xa + s • e + δ • u0) :
    xq = xa + (s - t * δ * σ) • e + δ • (u0 + t • (σ • e)) := by
  rw [hx]; ext j; simp; ring

theorem tieb_chord_ne {e u0 : ℝ³} {σ : ℝ} (hσ : σ ≠ 0) (he : e ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪e, u0 + t • (σ • e)⟫ ≠ 0 := by
  have hee_pos : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr he
  exact tieb_germNe hσ (Or.inr hee_pos.ne')

/-- distinct depths along the slide, from the germ letters on every non-chord pair -/
theorem tieb_inj_ev {k : ℕ} [NeZero k] {x : Fin 7 → ℝ³} (r : ZMod k → Fin 7) (a : ZMod k) (u0 : ℝ³)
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

theorem tieb_sg_ev {k : ℕ} [NeZero k] {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (a : ZMod k)
    (tn tp : ZMod k → Fin 9) (u0 e : ℝ³) (σ : ℝ)
    (hsg : ∀ i, i ≠ a → GermNeg (F.N (tn i)) u0 e σ ∧ GermPos (F.N (tp i)) u0 e σ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : ZMod k, i ≠ a →
      ⟪F.N (tn i), u0 + t • (σ • e)⟫ < 0 ∧ 0 < ⟪F.N (tp i), u0 + t • (σ • e)⟫ := by
  rw [eventually_all]
  intro i
  by_cases hia : i = a
  · exact Eventually.of_forall fun _ hi => absurd hia hi
  · exact ((tieb_germNeg (hsg i hia).1).and (tieb_germPos (hsg i hia).2)).mono fun _ h _ => h

theorem tieb_mid_all {k : ℕ} [NeZero k] {x : Fin 7 → ℝ³} (T : Fin 9) (r : ZMod k → Fin 7) (a : ZMod k)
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

theorem tieb_he_ne {k : ℕ} [NeZero k] {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (T : Fin 9)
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

/-- **Tie-breaking chord-slide engine, edge chord** (`faceChordView_of_rimCert_slide` with germ letters;
`hca` stays strict: the chord lies in the facet `tn a`). -/
theorem tieb_faceChordView_slide {k : ℕ} [NeZero k] (hk : 3 ≤ k) {x : Fin 7 → ℝ³}
    (F : S0xFac 9 s0x_S24 x) (T : Fin 9) (u0 : ℝ³) (σ : ℝ) (r : ZMod k → Fin 7) (a : ZMod k)
    (tn tp sp : ZMod k → Fin 9) (hcert : RimCert T r a tn tp sp)
    (hnu : ⟪F.N T, u0⟫ = 0)
    (hsg : ∀ i, i ≠ a → GermNeg (F.N (tn i)) u0 (x (r (a + 1)) - x (r a)) σ ∧
      GermPos (F.N (tp i)) u0 (x (r (a + 1)) - x (r a)) σ)
    (hca : ⟪F.N (tn a), u0⟫ ≠ 0)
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
  have h_ca : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪F.N (tn a), u0 + t • (σ • e)⟫ ≠ 0 :=
    tieb_germNe hσ (Or.inl hca)
  have h_all := (tieb_sg_ev F a tn tp u0 e σ hsg).and (h_ca.and ((tieb_mid_all (x := x) T r a u0 σ hmid).and
    ((tieb_inj_ev (x := x) r a u0 σ hσ he_ne hinj).and hz)))
  obtain ⟨t, hsg_t, hca_t, hmid_t, hinj_t, hz_t⟩ := h_all.exists
  have hnu_t : ⟪F.N T, u0 + t • (σ • e)⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hnu, hNT_e, mul_zero,
      mul_zero, add_zero]
  exact faceChordView_of_rimCert hk F T (u0 + t • (σ • e)) r a tn tp sp hcert
    hnu_t hsg_t hca_t hmid_t hinj_t hz_t hfar

end Minimality.T24.Mer

namespace Minimality.T24.OSpec

open Minimality.T24.Mer Minimality.T24.Stmt Minimality.T24.Reg Minimality.T24.A19

variable {x : Fin 7 → ℝ³}

/-! ## 3.1 Cross lemmas at `Y = 0` -/

/-- `r25zcx_alg1` at `Y = 0` (then `K2 = 0`). -/
theorem tieb_alg1z {U Q c K2 K4 l p A n2 : ℝ} (hU : 0 < U) (hQ : 0 < Q) (hA : A < 0)
    (a : U * Q * 0 = K2 * c) (b : K4 * c < 0) (d : U * Q * n2 = A * U * p - K2 * l) (hn2 : n2 < 0) :
    0 < p := by
  have hc : c ≠ 0 := by rintro rfl; simp at b
  have hK2 : K2 = 0 := by
    have : K2 * c = 0 := by rw [← a]; ring
    exact (mul_eq_zero.mp this).resolve_right hc
  rw [hK2, zero_mul, sub_zero] at d
  by_contra h; push Not at h
  have h1 : U * Q * n2 < 0 := mul_neg_of_pos_of_neg (mul_pos hU hQ) hn2
  have h2 : 0 ≤ A * U * p :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le hU.le) h
  linarith

/-- `r25zcx_alg0` at `Y = 0`. -/
theorem tieb_alg0z {U Q c K2 K42 l p B n6 n42 : ℝ} (hU : 0 < U) (hQ : 0 < Q) (hB : 0 < B)
    (a : U * Q * 0 = K2 * c) (f : U * Q * n42 = K42 * c) (hn42 : 0 < n42)
    (d : U * Q * n6 = B * U * p + K2 * l) (hn6 : n6 < 0) : p < 0 := by
  have hc : c ≠ 0 := by
    rintro rfl
    have : 0 < U * Q * n42 := mul_pos (mul_pos hU hQ) hn42
    rw [f] at this; simp at this
  have hK2 : K2 = 0 := by
    have : K2 * c = 0 := by rw [← a]; ring
    exact (mul_eq_zero.mp this).resolve_right hc
  rw [hK2, zero_mul, add_zero] at d
  by_contra h; push Not at h
  have h1 : U * Q * n6 < 0 := mul_neg_of_pos_of_neg (mul_pos hU hQ) hn6
  have h2 : 0 ≤ B * U * p := mul_nonneg (mul_nonneg hB.le hU.le) h
  linarith

/-- **`R25z`: `Y ≥ 0` forces `016` to face `+d`** (`r25zcx_N1` extended to `Y = 0`). -/
theorem tieb_cx_N1 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hY : 0 ≤ ⟪F.N 3, x 6 - x 2⟫) :
    0 < ⟪F.N 1, x 4 - x 5⟫ := by
  rcases hY.lt_or_eq with hY | hY
  · exact r25zcx_N1 F h4 h5 h25 h26 hY
  obtain ⟨hU, hQ, hid, hz2, hz6⟩ := r25zcx_data F h4 h5 h25 h26
  have e45 := offz_45u F h4 h5 h25 h26
  set u := x 0 - x 3
  set d := x 4 - x 5
  set L := cross u d
  have w62 : ⟪x 6 - x 2, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have w64 : ⟪x 6 - x 4, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have w46 : ⟪x 4 - x 6, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have w26 : ⟪x 2 - x 6, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have hN3d : ⟪F.N 3, d⟫ = 0 := r25z_N3_d F
  have ea := hid (F.N 3) _ w62
  have eb := hid (F.N 3) _ w64
  have ed := hid (F.N 1) _ w26
  have d64 : ⟪x 6 - x 4, d⟫ = 0 := by rw [inner_sub_left]; linarith
  have d26 : ⟪x 2 - x 6, d⟫ < 0 := by rw [inner_sub_left]; linarith
  have n64 : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), sub_zero]; exact F.neg 3 6 (by decide)
  have n26 : ⟪F.N 1, x 2 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 6 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
  have l26 : ⟪x 2 - x 6, L⟫ = -⟪x 6 - x 2, L⟫ := by rw [← inner_neg_left]; congr 1; abel
  rw [d64, hN3d] at eb
  rw [l26] at ed
  rw [hN3d] at ea
  refine tieb_alg1z (U := ⟪u, u⟫) (Q := ⟪d, d⟫) (c := ⟪F.N 3, L⟫) (K2 := ⟪x 6 - x 2, L⟫)
    (K4 := ⟪x 6 - x 4, L⟫) (l := ⟪F.N 1, L⟫) (p := ⟪F.N 1, d⟫) (A := ⟪x 2 - x 6, d⟫)
    (n2 := ⟪F.N 1, x 2 - x 6⟫) hU hQ d26 (by rw [← hY] at ea; linarith [ea]) ?_ (by rw [ed]; ring) n26
  have := mul_neg_of_pos_of_neg (mul_pos hU hQ) n64
  rw [eb] at this; linarith

/-- **`R25z`: `Y ≤ 0` forces `012` to face `-d`** (`r25zcx_N0` extended to `Y = 0`). -/
theorem tieb_cx_N0 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hY : ⟪F.N 3, x 6 - x 2⟫ ≤ 0) :
    ⟪F.N 0, x 4 - x 5⟫ < 0 := by
  rcases hY.lt_or_eq with hY | hY
  · exact r25zcx_N0 F h4 h5 h25 h26 hY
  obtain ⟨hU, hQ, hid, hz2, hz6⟩ := r25zcx_data F h4 h5 h25 h26
  have e45 := offz_45u F h4 h5 h25 h26
  have e03 := offz_03 F h4 h5 h25 h26
  have g543 := offz_543 F h4 h5 h25 h26
  set u := x 0 - x 3
  set d := x 4 - x 5
  set L := cross u d
  have w62 : ⟪x 6 - x 2, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have w42 : ⟪x 4 - x 2, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have hN3d : ⟪F.N 3, d⟫ = 0 := r25z_N3_d F
  have ea := hid (F.N 3) _ w62
  have ef := hid (F.N 3) _ w42
  have ed := hid (F.N 0) _ w62
  rw [hN3d] at ea ef
  have hB : 0 < ⟪x 4 - x 2, d⟫ := by rw [inner_sub_left]; linarith
  have hB' : ⟪x 6 - x 2, d⟫ = ⟪x 4 - x 2, d⟫ := by simp only [inner_sub_left]; linarith
  rw [hB'] at ed
  have n42 : 0 < ⟪F.N 3, x 4 - x 2⟫ := by
    rw [F.inner_sub, F.zero 3 4 (by decide), zero_sub]; linarith [F.neg 3 2 (by decide)]
  have n6 : ⟪F.N 0, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
  exact tieb_alg0z (U := ⟪u, u⟫) (Q := ⟪d, d⟫) (c := ⟪F.N 3, L⟫) (K2 := ⟪x 6 - x 2, L⟫)
    (K42 := ⟪x 4 - x 2, L⟫) (l := ⟪F.N 0, L⟫) (p := ⟪F.N 0, d⟫) (B := ⟪x 4 - x 2, d⟫)
    (n42 := ⟪F.N 3, x 4 - x 2⟫) (n6 := ⟪F.N 0, x 6 - x 2⟫) hU hQ hB (by rw [hY] at ea; linarith [ea])
    (by rw [ef]; ring) n42 (by linarith [ed]) n6

/-! ## 3.2 `N0` and `N1` strata: `K32` / `K36` with weak letters -/

/-- **Rim `0 3 2` with a tie `⟪N0, d⟫ = 0`** (slide `σ = -1`: `⟪N0, x 3 - x 0⟫ < 0` breaks the tie). -/
theorem tieb_fcv_K32w (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hN0 : 0 ≤ ⟪F.N 0, x 4 - x 5⟫) (hN7 : 0 < ⟪F.N 7, x 4 - x 5⟫) : FaceChordView F 3 := by
  have e03 := offz_03 F h4 h5 h25 h26
  have g23 := offz_23 F h4 h5 h25 h26 hv2
  have r0 : r25zRim32 0 = 0 := rfl
  have r1 : r25zRim32 1 = 3 := rfl
  have r2 : r25zRim32 2 = 2 := rfl
  have a01 : (0 : ZMod 3) + 1 = 1 := rfl
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have n30 : ⟪F.N 0, x 3 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero]; exact F.neg 0 3 (by decide)
  refine tieb_faceChordView_slide_cr (k := 3) (by norm_num) F 3 (x 4 - x 5) (-1) r25zRim32 0
    r25zTn32 r25zTp32 r25zSp32 r25z_cert32 (r25z_N3_d F) ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_
  · intro i hi
    rcases r25z_zmod3 i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨Or.inl (r25z_d_neg F 6 (by decide) (by decide)), Or.inl hN7⟩
    · refine ⟨Or.inl (r25z_d_neg F 2 (by decide) (by decide)), ?_⟩
      rcases hN0.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, by show 0 < (-1 : ℝ) * ⟪F.N 0, x 3 - x 0⟫; linarith⟩
  · rw [a01, r0, r1]
    exact r25z_cross_ne (ViewGen.sub_ne_zero_of_ne F (by decide)) (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm, inner_sub_left]; linarith)
  · intro q hq hqr
    rw [a01, r0, r1]
    obtain ⟨s, δ, hs, hs1, hδ, hx⟩ :=
      r25z_mid F q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
    exact ⟨s, δ, hδ, Or.inl ⟨hs, hs1⟩, hx⟩
  · intro i j hij hp
    rcases r25z_zmod3 i with rfl | rfl | rfl <;> rcases r25z_zmod3 j with rfl | rfl | rfl <;>
      try (first | exact absurd rfl hij | exact absurd (by decide) hp)
    all_goals simp only [r0, r1, r2]
    all_goals (left; rw [inner_sub_left]; intro h; linarith)
  · rw [a01, r0, r1]
    filter_upwards [self_mem_nhdsWithin, r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) g23,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) (show ⟪x 2, x 4 - x 5⟫ < ⟪x 0, x 4 - x 5⟫ by linarith)]
      with t ht c1 c2
    have ht' : (0 : ℝ) < t := ht
    have c0 : ⟪x 3, x 4 - x 5 + t • ((-1 : ℝ) • (x 3 - x 0))⟫ < ⟪x 0, x 4 - x 5 + t • ((-1 : ℝ) • (x 3 - x 0))⟫ := by
      have he : ⟪x 3, x 3 - x 0⟫ - ⟪x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 3 - x 0⟫ := by rw [← inner_sub_left]
      simp only [inner_add_right, real_inner_smul_right]
      nlinarith [mul_pos ht' hee]
    refine Or.inl (r25z_strictUnimodal_three _ ?_ ?_ ?_)
    · simp only [r0, r1]; exact c0.ne'
    · simp only [r1, r2]; exact c1.ne'
    · simp only [r2, r0]; exact c2.ne
  · rw [a01, r0, r1]
    refine ⟨2, by rw [r2]; decide, ?_, Or.inl ?_⟩
    · intro m hm hmT
      rcases r25z_zmod3 m with rfl | rfl | rfl
      · exact absurd (by decide) hmT
      · exact absurd (by decide) hmT
      · exact absurd rfl hm
    · rw [r2]; exact r25z_hoff F e03 2 (ne_of_lt (by linarith))

/-- **Rim `0 3 6` with a tie `⟪N1, d⟫ = 0`** (slide `σ = 1`: `⟪N1, x 3 - x 0⟫ < 0` breaks the tie). -/
theorem tieb_fcv_K36w (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫)
    (hN1 : ⟪F.N 1, x 4 - x 5⟫ ≤ 0) (hN7 : ⟪F.N 7, x 4 - x 5⟫ < 0) : FaceChordView F 3 := by
  have e03 := offz_03 F h4 h5 h25 h26
  have g543 := offz_543 F h4 h5 h25 h26
  have g36 : ⟪x 3, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ := by linarith [g543.2, offz_46 h4 h5]
  have r0 : r25zRim36 0 = 0 := rfl
  have r1 : r25zRim36 1 = 3 := rfl
  have r2 : r25zRim36 2 = 6 := rfl
  have a01 : (0 : ZMod 3) + 1 = 1 := rfl
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have n31 : ⟪F.N 1, x 3 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero]; exact F.neg 1 3 (by decide)
  refine tieb_faceChordView_slide_cr (k := 3) (by norm_num) F 3 (x 4 - x 5) 1 r25zRim36 0
    r25zTn36 r25zTp36 r25zSp36 r25z_cert36 (r25z_N3_d F) ?_ ?_ ?_ ?_ one_ne_zero ?_ ?_
  · intro i hi
    rcases r25z_zmod3 i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨Or.inl hN7, Or.inl (r25z_d_pos F 8 (by decide) (by decide))⟩
    · refine ⟨?_, Or.inl (r25z_d_pos F 4 (by decide) (by decide))⟩
      rcases hN1.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, by show (1 : ℝ) * ⟪F.N 1, x 3 - x 0⟫ < 0; linarith⟩
  · rw [a01, r0, r1]
    exact r25z_cross_ne (ViewGen.sub_ne_zero_of_ne F (by decide)) (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm, inner_sub_left]; linarith)
  · intro q hq hqr
    rw [a01, r0, r1]
    obtain ⟨s, δ, hs, hs1, hδ, hx⟩ :=
      r25z_mid F q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
    exact ⟨s, δ, hδ, Or.inl ⟨hs, hs1⟩, hx⟩
  · intro i j hij hp
    rcases r25z_zmod3 i with rfl | rfl | rfl <;> rcases r25z_zmod3 j with rfl | rfl | rfl <;>
      try (first | exact absurd rfl hij | exact absurd (by decide) hp)
    all_goals simp only [r0, r1, r2]
    all_goals (left; rw [inner_sub_left]; intro h; linarith)
  · rw [a01, r0, r1]
    filter_upwards [self_mem_nhdsWithin, r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) g36,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) (show ⟪x 0, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ by linarith)]
      with t ht c1 c2
    have ht' : (0 : ℝ) < t := ht
    have c0 : ⟪x 0, x 4 - x 5 + t • ((1 : ℝ) • (x 3 - x 0))⟫ < ⟪x 3, x 4 - x 5 + t • ((1 : ℝ) • (x 3 - x 0))⟫ := by
      have he : ⟪x 3, x 3 - x 0⟫ - ⟪x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 3 - x 0⟫ := by rw [← inner_sub_left]
      simp only [inner_add_right, real_inner_smul_right]
      nlinarith [mul_pos ht' hee]
    refine Or.inl (r25z_strictUnimodal_three _ ?_ ?_ ?_)
    · simp only [r0, r1]; exact c0.ne
    · simp only [r1, r2]; exact c1.ne
    · simp only [r2, r0]; exact c2.ne'
  · rw [a01, r0, r1]
    refine ⟨2, by rw [r2]; decide, ?_, Or.inl ?_⟩
    · intro m hm hmT
      rcases r25z_zmod3 m with rfl | rfl | rfl
      · exact absurd (by decide) hmT
      · exact absurd (by decide) hmT
      · exact absurd rfl hm
    · rw [r2]; exact r25z_hoff F e03 6 (ne_of_gt (by linarith))

/-! ## 3.3 `z1 = z0` stratum: `X2` / `X6` with germ depth letters -/

theorem tieb_germX (x : Fin 7 → ℝ³) (a b : Fin 7) :
    ⟪x a - x b, x 3 - x 0⟫ = ⟪x b, x 0 - x 3⟫ - ⟪x a, x 0 - x 3⟫ := by
  simp only [inner_sub_left, inner_sub_right]; ring

/-- a depth tie broken at first order along the slide -/
theorem tieb_ev_ne_tie {a b u0 w : ℝ³} (h0 : ⟪a, u0⟫ = ⟪b, u0⟫) (h1 : ⟪a - b, w⟫ ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪a, u0 + t • w⟫ ≠ ⟪b, u0 + t • w⟫ := by
  filter_upwards [self_mem_nhdsWithin] with t ht heq
  have ht' : (0 : ℝ) < t := ht
  have : t * ⟪a - b, w⟫ = 0 := by
    rw [inner_sub_left]
    simp only [inner_add_right, real_inner_smul_right] at heq
    linarith
  exact h1 ((mul_eq_zero.mp this).resolve_left ht'.ne')

/-- **Rim `0 3 2 1` with the tie `z1 = z0`** (`Y > 0`, `012` down; slide `σ = -1`; the tie is broken by
`X1 ≠ X0`, `X1 ≠ X3` with `X_i = ⟪x i, x 0 - x 3⟫`). -/
theorem tieb_fcv_X2z (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hN0 : ⟪F.N 0, x 4 - x 5⟫ < 0) (hY : 0 < ⟪F.N 3, x 6 - x 2⟫)
    (h10 : ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫)
    (hX10 : ⟪x 1, x 0 - x 3⟫ ≠ ⟪x 0, x 0 - x 3⟫) (hX13 : ⟪x 1, x 0 - x 3⟫ ≠ ⟪x 3, x 0 - x 3⟫)
    (hf : F.f 3 (x 2) < F.f 3 (x 1)) : FaceChordView F 3 := by
  have e03 := offz_03 F h4 h5 h25 h26
  have g23 := offz_23 F h4 h5 h25 h26 hv2
  have hN1 := r25zcx_N1 F h4 h5 h25 h26 hY
  have hN5 : 0 < ⟪F.N 5, x 4 - x 5⟫ := (mul_pos_iff_of_pos_left hY).mp
    (r25z_rimLetter F h4 h5 h25 h26 hv2 5 (by decide) (by decide) (by decide) hY.ne')
  have hN7 : 0 < ⟪F.N 7, x 4 - x 5⟫ := (mul_pos_iff_of_pos_left hY).mp
    (r25z_rimLetter F h4 h5 h25 h26 hv2 7 (by decide) (by decide) (by decide) hY.ne')
  have p01 : ⟪x 0 - x 1, x 3 - x 0⟫ ≠ 0 := by
    rw [tieb_germX]; exact sub_ne_zero.mpr hX10
  have p10 : ⟪x 1 - x 0, x 3 - x 0⟫ ≠ 0 := by
    rw [tieb_germX]; exact sub_ne_zero.mpr hX10.symm
  have p31 : ⟪x 3 - x 1, x 3 - x 0⟫ ≠ 0 := by
    rw [tieb_germX]; exact sub_ne_zero.mpr hX13
  have p13 : ⟪x 1 - x 3, x 3 - x 0⟫ ≠ 0 := by
    rw [tieb_germX]; exact sub_ne_zero.mpr hX13.symm
  have r0 : r25zRim2 0 = 0 := rfl
  have r1 : r25zRim2 1 = 3 := rfl
  have r2 : r25zRim2 2 = 2 := rfl
  have r3 : r25zRim2 3 = 1 := rfl
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  refine tieb_faceChordView_slide_cr (k := 4) (by norm_num) F 3 (x 4 - x 5) (-1) r25zRim2 0
    r25zTn2 r25zTp2 r25zSp2 r25z_cert2 (r25z_N3_d F) ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨Or.inl (r25z_d_neg F 6 (by decide) (by decide)), Or.inl hN7⟩
    · exact ⟨Or.inl hN0, Or.inl hN5⟩
    · exact ⟨Or.inl hN0, Or.inl hN1⟩
  · rw [a01, r0, r1]
    exact r25z_cross_ne (ViewGen.sub_ne_zero_of_ne F (by decide)) (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm, inner_sub_left]; linarith)
  · intro q hq hqr
    rw [a01, r0, r1]
    obtain ⟨s, δ, hs, hs1, hδ, hx⟩ :=
      r25z_mid F q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
    exact ⟨s, δ, hδ, Or.inl ⟨hs, hs1⟩, hx⟩
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      try (first | exact absurd rfl hij | exact absurd (by decide) hp)
    all_goals simp only [a01, r0, r1, r2, r3]
    all_goals first | exact Or.inr p01 | exact Or.inr p10 | exact Or.inr p31 | exact Or.inr p13 |
      (left; rw [inner_sub_left]; intro h; linarith)
  · rw [a01, r0, r1]
    have h21 : ⟪x 2, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫ := by linarith
    filter_upwards [self_mem_nhdsWithin, r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) g23,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) h21,
      tieb_ev_ne_tie (w := (-1 : ℝ) • (x 3 - x 0)) h10 (by
        rw [real_inner_smul_right]; exact mul_ne_zero (by norm_num) p10)]
      with t ht c1 c2 c3
    have ht' : (0 : ℝ) < t := ht
    have c0 : ⟪x 3, x 4 - x 5 + t • ((-1 : ℝ) • (x 3 - x 0))⟫ < ⟪x 0, x 4 - x 5 + t • ((-1 : ℝ) • (x 3 - x 0))⟫ := by
      have he : ⟪x 3, x 3 - x 0⟫ - ⟪x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 3 - x 0⟫ := by rw [← inner_sub_left]
      simp only [inner_add_right, real_inner_smul_right]
      nlinarith [mul_pos ht' hee]
    refine Or.inl (strictUnimodal_four_of_adj _ ?_ ?_ ?_)
    · intro i
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp only [a01, a12, a23, a30, r0, r1, r2, r3]
      · exact c0.ne'
      · exact c1.ne'
      · exact c2.ne
      · exact c3
    · exact Or.inr (Or.inr (Or.inl c1))
    · exact Or.inl c0
  · rw [a01, r0, r1]
    refine ⟨2, by rw [r2]; decide, ?_, Or.inl ?_⟩
    · intro m hm hmT
      rcases zmod4_cases m with rfl | rfl | rfl | rfl
      · exact absurd (by decide) hmT
      · exact absurd (by decide) hmT
      · exact absurd rfl hm
      · rw [r2, r3]; exact hf
    · rw [r2]; exact r25z_hoff F e03 2 (ne_of_lt (by linarith))

/-- **Rim `0 3 6 1` with the tie `z1 = z0`** (`Y < 0`, `016` up; slide `σ = 1`). -/
theorem tieb_fcv_X6z (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hN1 : 0 < ⟪F.N 1, x 4 - x 5⟫) (hY : ⟪F.N 3, x 6 - x 2⟫ < 0)
    (h10 : ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫)
    (hX10 : ⟪x 1, x 0 - x 3⟫ ≠ ⟪x 0, x 0 - x 3⟫) (hX13 : ⟪x 1, x 0 - x 3⟫ ≠ ⟪x 3, x 0 - x 3⟫)
    (hf : F.f 3 (x 6) < F.f 3 (x 1)) : FaceChordView F 3 := by
  have e03 := offz_03 F h4 h5 h25 h26
  have g543 := offz_543 F h4 h5 h25 h26
  have e46 := offz_46 h4 h5
  have g36 : ⟪x 3, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ := by linarith [g543.2]
  have h16 : ⟪x 1, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ := by
    have := r25z_lt4 F h4 h5 h25 h26 1 (by decide) (by decide); linarith [offz_46 h4 h5]
  have hN0 := r25zcx_N0 F h4 h5 h25 h26 hY
  have p5 := r25z_rimLetter F h4 h5 h25 h26 hv2 5 (by decide) (by decide) (by decide) hY.ne
  have p7 := r25z_rimLetter F h4 h5 h25 h26 hv2 7 (by decide) (by decide) (by decide) hY.ne
  have hN5 : ⟪F.N 5, x 4 - x 5⟫ < 0 := by nlinarith
  have hN7 : ⟪F.N 7, x 4 - x 5⟫ < 0 := by nlinarith
  have p01 : ⟪x 0 - x 1, x 3 - x 0⟫ ≠ 0 := by
    rw [tieb_germX]; exact sub_ne_zero.mpr hX10
  have p10 : ⟪x 1 - x 0, x 3 - x 0⟫ ≠ 0 := by
    rw [tieb_germX]; exact sub_ne_zero.mpr hX10.symm
  have p31 : ⟪x 3 - x 1, x 3 - x 0⟫ ≠ 0 := by
    rw [tieb_germX]; exact sub_ne_zero.mpr hX13
  have p13 : ⟪x 1 - x 3, x 3 - x 0⟫ ≠ 0 := by
    rw [tieb_germX]; exact sub_ne_zero.mpr hX13.symm
  have r0 : r25zRim6 0 = 0 := rfl
  have r1 : r25zRim6 1 = 3 := rfl
  have r2 : r25zRim6 2 = 6 := rfl
  have r3 : r25zRim6 3 = 1 := rfl
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  refine tieb_faceChordView_slide_cr (k := 4) (by norm_num) F 3 (x 4 - x 5) 1 r25zRim6 0
    r25zTn6 r25zTp6 r25zSp6 r25z_cert6 (r25z_N3_d F) ?_ ?_ ?_ ?_ one_ne_zero ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨Or.inl hN7, Or.inl (r25z_d_pos F 8 (by decide) (by decide))⟩
    · exact ⟨Or.inl hN5, Or.inl hN1⟩
    · exact ⟨Or.inl hN0, Or.inl hN1⟩
  · rw [a01, r0, r1]
    exact r25z_cross_ne (ViewGen.sub_ne_zero_of_ne F (by decide)) (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm, inner_sub_left]; linarith)
  · intro q hq hqr
    rw [a01, r0, r1]
    obtain ⟨s, δ, hs, hs1, hδ, hx⟩ :=
      r25z_mid F q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
    exact ⟨s, δ, hδ, Or.inl ⟨hs, hs1⟩, hx⟩
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      try (first | exact absurd rfl hij | exact absurd (by decide) hp)
    all_goals simp only [a01, r0, r1, r2, r3]
    all_goals first | exact Or.inr p01 | exact Or.inr p10 | exact Or.inr p31 | exact Or.inr p13 |
      (left; rw [inner_sub_left]; intro h; linarith)
  · rw [a01, r0, r1]
    filter_upwards [self_mem_nhdsWithin, r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) g36,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) h16,
      tieb_ev_ne_tie (w := (1 : ℝ) • (x 3 - x 0)) h10 (by
        rw [real_inner_smul_right]; exact mul_ne_zero (by norm_num) p10)]
      with t ht c1 c2 c3
    have ht' : (0 : ℝ) < t := ht
    have c0 : ⟪x 0, x 4 - x 5 + t • ((1 : ℝ) • (x 3 - x 0))⟫ < ⟪x 3, x 4 - x 5 + t • ((1 : ℝ) • (x 3 - x 0))⟫ := by
      have he : ⟪x 3, x 3 - x 0⟫ - ⟪x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 3 - x 0⟫ := by rw [← inner_sub_left]
      simp only [inner_add_right, real_inner_smul_right]
      nlinarith [mul_pos ht' hee]
    refine Or.inl (strictUnimodal_four_of_adj _ ?_ ?_ ?_)
    · intro i
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp only [a01, a12, a23, a30, r0, r1, r2, r3]
      · exact c0.ne
      · exact c1.ne
      · exact c2.ne'
      · exact c3
    · exact Or.inl c0
    · exact Or.inr (Or.inr (Or.inl c1))
  · rw [a01, r0, r1]
    refine ⟨2, by rw [r2]; decide, ?_, Or.inl ?_⟩
    · intro m hm hmT
      rcases zmod4_cases m with rfl | rfl | rfl | rfl
      · exact absurd (by decide) hmT
      · exact absurd (by decide) hmT
      · exact absurd rfl hm
      · rw [r2, r3]; exact hf
    · rw [r2]; exact r25z_hoff F e03 6 (ne_of_gt (by linarith))

/-! ## 3.4 `Y = 0` stratum: facet `7` slides -/

theorem tieb_zmod5 (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide

/-- A 5-cycle with one peak at index `1` (`z0 < z1 > z2 > z3`, `z4 < z0`) and distinct neighbours. -/
theorem tieb_strictUnimodal_five_a (z : ZMod 5 → ℝ) (hadj : ∀ i, z i ≠ z (i + 1))
    (h01 : z 0 < z 1) (h21 : z 2 < z 1) (h32 : z 3 < z 2) (h40 : z 4 < z 0) :
    Minimality.StrictUnimodal z := by
  refine ⟨hadj, ?_⟩
  rw [Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have s : ((0 : ZMod 5) - 1 = 4) ∧ ((1 : ZMod 5) - 1 = 0) ∧ ((2 : ZMod 5) - 1 = 1) ∧
      ((3 : ZMod 5) - 1 = 2) ∧ ((4 : ZMod 5) - 1 = 3) ∧ ((0 : ZMod 5) + 1 = 1) ∧
      ((1 : ZMod 5) + 1 = 2) ∧ ((2 : ZMod 5) + 1 = 3) ∧ ((3 : ZMod 5) + 1 = 4) ∧
      ((4 : ZMod 5) + 1 = 0) := by decide
  obtain ⟨s1, s2, s3, s4, s5, t1, t2, t3, t4, t5⟩ := s
  rcases tieb_zmod5 i with rfl | rfl | rfl | rfl | rfl
  · simp only [s1, t1]; constructor
    · rintro ⟨-, h⟩; linarith
    · intro h; exact absurd h (by decide)
  · simp only [s2, t2]; exact ⟨fun _ => trivial, fun _ => ⟨h01, h21⟩⟩
  · simp only [s3, t3]; constructor
    · rintro ⟨h, -⟩; linarith
    · intro h; exact absurd h (by decide)
  · simp only [s4, t4]; constructor
    · rintro ⟨h, -⟩; linarith
    · intro h; exact absurd h (by decide)
  · simp only [s5, t5]; constructor
    · rintro ⟨-, h⟩; linarith
    · intro h; exact absurd h (by decide)

/-- A 5-cycle with one peak at index `3` (`z1 < z2 < z3 > z4`, `z0 < z4`) and distinct neighbours. -/
theorem tieb_strictUnimodal_five_b (z : ZMod 5 → ℝ) (hadj : ∀ i, z i ≠ z (i + 1))
    (h12 : z 1 < z 2) (h23 : z 2 < z 3) (h43 : z 4 < z 3) (h04 : z 0 < z 4) :
    Minimality.StrictUnimodal z := by
  refine ⟨hadj, ?_⟩
  rw [Finset.card_eq_one]
  refine ⟨3, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have s : ((0 : ZMod 5) - 1 = 4) ∧ ((1 : ZMod 5) - 1 = 0) ∧ ((2 : ZMod 5) - 1 = 1) ∧
      ((3 : ZMod 5) - 1 = 2) ∧ ((4 : ZMod 5) - 1 = 3) ∧ ((0 : ZMod 5) + 1 = 1) ∧
      ((1 : ZMod 5) + 1 = 2) ∧ ((2 : ZMod 5) + 1 = 3) ∧ ((3 : ZMod 5) + 1 = 4) ∧
      ((4 : ZMod 5) + 1 = 0) := by decide
  obtain ⟨s1, s2, s3, s4, s5, t1, t2, t3, t4, t5⟩ := s
  rcases tieb_zmod5 i with rfl | rfl | rfl | rfl | rfl
  · simp only [s1, t1]; constructor
    · rintro ⟨h, -⟩; linarith
    · intro h; exact absurd h (by decide)
  · simp only [s2, t2]; constructor
    · rintro ⟨-, h⟩; linarith
    · intro h; exact absurd h (by decide)
  · simp only [s3, t3]; constructor
    · rintro ⟨-, h⟩; linarith
    · intro h; exact absurd h (by decide)
  · simp only [s4, t4]; exact ⟨fun _ => trivial, fun _ => ⟨h23, h43⟩⟩
  · simp only [s5, t5]; constructor
    · rintro ⟨h, -⟩; linarith
    · intro h; exact absurd h (by decide)

/-- `N ⊥ e, d` and `d ⊥ u`, `⟪e, d⟫ ≠ 0`, `⟪e, u⟫ ≠ 0` give `⟪N, cross e u⟫ ≠ 0` for `N ≠ 0`. -/
theorem tieb_det_ne {N e d u : ℝ³} (hN : N ≠ 0) (hNe : ⟪N, e⟫ = 0) (hNd : ⟪N, d⟫ = 0)
    (hdu : ⟪d, u⟫ = 0) (hed : ⟪e, d⟫ ≠ 0) (heu : ⟪e, u⟫ ≠ 0) : ⟪N, cross e u⟫ ≠ 0 := by
  have hpar := r25z_par hNe hNd
  have hid := r25z_inner_cross_cross e d u
  rw [hdu, mul_zero, zero_sub] at hid
  have hCD : ⟪cross e d, cross e u⟫ ≠ 0 := by
    rw [hid]; exact neg_ne_zero.mpr (mul_ne_zero hed heu)
  have hC : cross e d ≠ 0 := fun h => hCD (by rw [h]; simp)
  have hCC : ⟪cross e d, cross e d⟫ ≠ 0 := (real_inner_self_pos.mpr hC).ne'
  intro h0
  have e1 := congrArg (fun w => ⟪w, cross e u⟫) hpar
  simp only [real_inner_smul_left, h0, mul_zero] at e1
  have hc : ⟪N, cross e d⟫ = 0 := (mul_eq_zero.mp e1.symm).resolve_right hCD
  rw [hc, zero_smul] at hpar
  exact hN ((smul_eq_zero.mp hpar).resolve_left hCC)

/-- **`Y = 0`**: `x 6 - x 2` is a positive multiple of `d = x 4 - x 5`, so `126` and `236` are edge-on at `d`. -/
theorem tieb_Y0_par (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hY : ⟪F.N 3, x 6 - x 2⟫ = 0) :
    ∃ lam : ℝ, 0 < lam ∧ x 6 = x 2 + lam • (x 4 - x 5) ∧ ⟪F.N 5, x 4 - x 5⟫ = 0 ∧
      ⟪F.N 7, x 4 - x 5⟫ = 0 := by
  obtain ⟨hU, hQ, hid, hz2, hz6⟩ := r25zcx_data F h4 h5 h25 h26
  have e03 := offz_03 F h4 h5 h25 h26
  set u := x 0 - x 3
  set d := x 4 - x 5
  have hud : ⟪u, d⟫ = 0 := by simp only [u, d, inner_sub_left, inner_sub_right] at e03 ⊢; linarith
  have hwu : ⟪x 6 - x 2, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have hN3u : ⟪F.N 3, u⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 3 (by decide), sub_self]
  have hN3d : ⟪F.N 3, d⟫ = 0 := r25z_N3_d F
  have hpar := r25z_par hN3u hN3d
  have hL : cross u d ≠ 0 := r25z_cross_ne (ViewGen.sub_ne_zero_of_ne F (by decide))
    (ViewGen.sub_ne_zero_of_ne F (by decide)) hud
  have hLL : ⟪cross u d, cross u d⟫ ≠ 0 := (real_inner_self_pos.mpr hL).ne'
  have hc : ⟪F.N 3, cross u d⟫ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hpar
    exact ViewGen.N_ne_zero F 3 ((smul_eq_zero.mp hpar).resolve_left hLL)
  have hwL : ⟪x 6 - x 2, cross u d⟫ = 0 := by
    have e1 := congrArg (fun v => ⟪x 6 - x 2, v⟫) hpar
    simp only [real_inner_smul_right] at e1
    rw [real_inner_comm (F.N 3) (x 6 - x 2), hY, mul_zero] at e1
    exact (mul_eq_zero.mp e1.symm).resolve_left hc
  have hg := r25z_gram u d (x 6 - x 2)
  rw [hwu, hwL, hud] at hg
  have h02 : (0 : ℝ) ^ 2 = 0 := by norm_num
  simp only [h02, mul_zero, sub_zero, zero_mul, zero_smul, zero_add, add_zero] at hg
  have hwd : 0 < ⟪x 6 - x 2, d⟫ := by rw [inner_sub_left]; linarith
  have hUQ : ⟪u, u⟫ * ⟪d, d⟫ ≠ 0 := (mul_pos hU hQ).ne'
  have hw : x 6 - x 2 = (⟪x 6 - x 2, d⟫ / ⟪d, d⟫) • d := by
    have h2 := congrArg (fun v => (⟪u, u⟫ * ⟪d, d⟫)⁻¹ • v) hg
    simp only [smul_smul, inv_mul_cancel₀ hUQ, one_smul] at h2
    refine h2.trans ?_
    congr 1
    field_simp
  have hN : ∀ t : Fin 9, 2 ∈ s0x_S24 t → 6 ∈ s0x_S24 t → ⟪F.N t, d⟫ = 0 := by
    intro t h2 h6
    have e0 : ⟪F.N t, x 6 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero t 6 h6, F.zero t 2 h2, sub_self]
    rw [hw, real_inner_smul_right] at e0
    exact (mul_eq_zero.mp e0).resolve_left (div_pos hwd hQ).ne'
  refine ⟨⟪x 6 - x 2, d⟫ / ⟪d, d⟫, div_pos hwd hQ, ?_, hN 5 (by decide) (by decide),
    hN 7 (by decide) (by decide)⟩
  rw [← hw]; abel

/-- Certificate A on facet `7 = 236`: rim `0 4 3 2 1`, chord `3 → 2` (an edge of `236` and `235`). -/
def tiebRimA : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 1]
def tiebTnA : ZMod 5 → Fin 9 := ![3, 3, 6, 0, 0]
def tiebTpA : ZMod 5 → Fin 9 := ![4, 8, 7, 5, 1]
def tiebSpA : ZMod 5 → Fin 9 := ![0, 4, 8, 2, 5]
/-- Certificate B on facet `7`: rim `0 5 3 6 1`, chord `3 → 6` (an edge of `236` and `346`). -/
def tiebRimB : ZMod 5 → Fin 7 := ![0, 5, 3, 6, 1]
def tiebTnB : ZMod 5 → Fin 9 := ![2, 6, 8, 5, 0]
def tiebTpB : ZMod 5 → Fin 9 := ![3, 3, 7, 1, 1]
def tiebSpB : ZMod 5 → Fin 9 := ![0, 2, 6, 4, 5]

set_option synthInstance.maxSize 1024 in
theorem tieb_certA : Minimality.T24.Mer.RimCert 7 tiebRimA 2 tiebTnA tiebTpA tiebSpA := by decide
set_option synthInstance.maxSize 1024 in
theorem tieb_certB : Minimality.T24.Mer.RimCert 7 tiebRimB 2 tiebTnB tiebTpB tiebSpB := by decide

theorem tieb_ev_lt_tie {a b u0 w : ℝ³} (h0 : ⟪a, u0⟫ = ⟪b, u0⟫) (h1 : ⟪a - b, w⟫ < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪a, u0 + t • w⟫ < ⟪b, u0 + t • w⟫ := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  have : t * ⟪a - b, w⟫ < 0 := mul_neg_of_pos_of_neg ht' h1
  rw [inner_sub_left] at this
  simp only [inner_add_right, real_inner_smul_right]
  linarith

/-- On the facet `7` at `Y = 0`: `x 0` is farther from `236` than every vertex `q` of `0345` other than `0`, `3`. -/
theorem tieb_f7_lt (F : S0xFac 9 s0x_S24 x) (q : Fin 7) (hq : q ∈ s0x_S24 3) (hq0 : q ≠ 0) (hq3 : q ≠ 3)
    (hN7 : ⟪F.N 7, x 4 - x 5⟫ = 0) : F.f 7 (x 0) < F.f 7 (x q) := by
  obtain ⟨s, δ, hs, hs1, hδ, hx⟩ := r25z_mid F q hq hq0 hq3
  have h : x q - x 0 = s • (x 3 - x 0) + δ • (x 4 - x 5) := by rw [hx]; abel
  have e1 := F.inner_sub 7 q 0
  rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right, hN7, F.inner_sub,
    F.zero 7 3 (by decide)] at e1
  have h0 := F.neg 7 0 (by decide)
  nlinarith

/-- `⟪x 2 - x 3, x 0 - x 3⟫ > 0` on `R25z` (`2 ~ 4` along `u0`, `4` over the chord `03`). -/
theorem tieb_g03 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) :
    0 < ⟪x 2 - x 3, x 0 - x 3⟫ ∧ ⟪x 6 - x 3, x 0 - x 3⟫ = ⟪x 2 - x 3, x 0 - x 3⟫ ∧
      ⟪x 4 - x 5, x 0 - x 3⟫ = 0 := by
  have e03 := offz_03 F h4 h5 h25 h26
  have e45 := offz_45u F h4 h5 h25 h26
  have hdu : ⟪x 4 - x 5, x 0 - x 3⟫ = 0 := by rw [inner_sub_left]; linarith
  refine ⟨?_, by simp only [inner_sub_left]; linarith, hdu⟩
  obtain ⟨s, δ, hs, hs1, hδ, hx⟩ := r25z_mid F 4 (by decide) (by decide) (by decide)
  have hu : 0 < ⟪x 0 - x 3, x 0 - x 3⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have h : x 4 - x 3 = (1 - s) • (x 0 - x 3) + δ • (x 4 - x 5) := by
    ext j
    have hj := congrArg (fun v : ℝ³ => v j) hx
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hj ⊢
    linarith
  have e1 : ⟪x 2 - x 3, x 0 - x 3⟫ = ⟪x 4 - x 3, x 0 - x 3⟫ := by
    simp only [inner_sub_left]; linarith
  rw [e1, h, inner_add_left, real_inner_smul_left, real_inner_smul_left, hdu]
  nlinarith

theorem tieb_ne_swap {a b c : ℝ³} (h : ⟪a - b, c⟫ ≠ 0) : ⟪b - a, c⟫ ≠ 0 := by
  intro h'
  apply h
  rw [show a - b = -(b - a) by abel, inner_neg_left, h', neg_zero]

/-- **Certificate A (`Y = 0`, `z1 ≤ z0`)**: facet `7` slide, rim `0 4 3 2 1`, chord `3 → 2`, `σ = 1`.  The depth
slide `hz` is a hypothesis (`tieb_fcv_Y0` supplies it). -/
theorem tieb_fcv_Y0A (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hY : ⟪F.N 3, x 6 - x 2⟫ = 0) (hw : F.f 7 (x 0) < F.f 7 (x 1))
    (h21 : ⟪x 2, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫) (h10 : ⟪x 1, x 4 - x 5⟫ ≤ ⟪x 0, x 4 - x 5⟫)
    (hne0 : ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ → ⟪x 1 - x 0, x 2 - x 3⟫ ≠ 0)
    (hne3 : ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ → ⟪x 1 - x 3, x 2 - x 3⟫ ≠ 0)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (tiebRimA i)) (x 4 - x 5 + t • ((1 : ℝ) • (x 2 - x 3)))) :
    FaceChordView F 7 := by
  have e03 := offz_03 F h4 h5 h25 h26
  have g543 := offz_543 F h4 h5 h25 h26
  have g23 := offz_23 F h4 h5 h25 h26 hv2
  have hN0 := tieb_cx_N0 F h4 h5 h25 h26 hY.le
  have hN1 := tieb_cx_N1 F h4 h5 h25 h26 hY.ge
  obtain ⟨lam, hlam, hx6, hN5d, hN7d⟩ := tieb_Y0_par F h4 h5 h25 h26 hY
  obtain ⟨hg03, -, hdu⟩ := tieb_g03 F h4 h5 h25 h26
  have lt4 := r25z_lt4 F h4 h5 h25 h26
  have z14 := lt4 1 (by decide) (by decide)
  have n32 : ⟪F.N 3, x 2 - x 3⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), sub_zero]; exact F.neg 3 2 (by decide)
  have n52 : 0 < ⟪F.N 5, x 2 - x 3⟫ := by
    rw [F.inner_sub, F.zero 5 2 (by decide), zero_sub]; linarith [F.neg 5 3 (by decide)]
  have hN7e : ⟪F.N 7, x 2 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 2 (by decide), F.zero 7 3 (by decide), sub_self]
  have hed : ⟪x 2 - x 3, x 4 - x 5⟫ ≠ 0 := by
    rw [inner_sub_left]; intro h; linarith
  have p03 : ⟪x 0 - x 3, x 2 - x 3⟫ ≠ 0 := by
    rw [real_inner_comm (x 2 - x 3) (x 0 - x 3)]; exact hg03.ne'
  have p30 : ⟪x 3 - x 0, x 2 - x 3⟫ ≠ 0 := tieb_ne_swap p03
  have a23 : (2 : ZMod 5) + 1 = 3 := rfl
  have r0 : tiebRimA 0 = 0 := rfl
  have r1 : tiebRimA 1 = 4 := rfl
  have r2 : tiebRimA 2 = 3 := rfl
  have r3 : tiebRimA 3 = 2 := rfl
  have r4 : tiebRimA 4 = 1 := rfl
  refine tieb_faceChordView_slide (k := 5) (by norm_num) F 7 (x 4 - x 5) 1 tiebRimA 2
    tiebTnA tiebTpA tiebSpA tieb_certA hN7d ?_ ?_ ?_ ?_ one_ne_zero hz ?_
  · intro i hi
    rcases tieb_zmod5 i with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inr ⟨r25z_N3_d F, by show (1 : ℝ) * ⟪F.N 3, x 2 - x 3⟫ < 0; linarith⟩,
        Or.inl (r25z_d_pos F 4 (by decide) (by decide))⟩
    · exact ⟨Or.inr ⟨r25z_N3_d F, by show (1 : ℝ) * ⟪F.N 3, x 2 - x 3⟫ < 0; linarith⟩,
        Or.inl (r25z_d_pos F 8 (by decide) (by decide))⟩
    · exact absurd rfl hi
    · exact ⟨Or.inl hN0, Or.inr ⟨hN5d, by show 0 < (1 : ℝ) * ⟪F.N 5, x 2 - x 3⟫; linarith⟩⟩
    · exact ⟨Or.inl hN0, Or.inl hN1⟩
  · exact (r25z_d_neg F 6 (by decide) (by decide)).ne
  · intro q hq hqr
    fin_cases q <;> first
      | exact absurd hq (by decide)
      | exact absurd rfl (hqr 2)
      | exact absurd rfl (hqr 3)
      | exact ⟨1, lam, hlam.ne', Or.inr (Or.inl ⟨rfl, by linarith⟩), by
          show x 6 = x 3 + (1 : ℝ) • (x 2 - x 3) + lam • (x 4 - x 5)
          rw [hx6, one_smul]; abel⟩
  · intro i j hij hp
    rcases h10.lt_or_eq with hlt | heq
    · rcases tieb_zmod5 i with rfl | rfl | rfl | rfl | rfl <;>
        rcases tieb_zmod5 j with rfl | rfl | rfl | rfl | rfl <;>
        try (first | exact absurd rfl hij | exact absurd (by decide) hp)
      all_goals simp only [a23, r0, r1, r2, r3, r4]
      all_goals first | exact Or.inr p03 | exact Or.inr p30 |
        (left; rw [inner_sub_left]; intro h; linarith)
    · rcases tieb_zmod5 i with rfl | rfl | rfl | rfl | rfl <;>
        rcases tieb_zmod5 j with rfl | rfl | rfl | rfl | rfl <;>
        try (first | exact absurd rfl hij | exact absurd (by decide) hp)
      all_goals simp only [a23, r0, r1, r2, r3, r4]
      all_goals first | exact Or.inr p03 | exact Or.inr p30 | exact Or.inr (tieb_ne_swap (hne0 heq)) |
        exact Or.inr (hne0 heq) | exact Or.inr (tieb_ne_swap (hne3 heq)) | exact Or.inr (hne3 heq) |
        (left; rw [inner_sub_left]; intro h; linarith)
  · refine ⟨0, by decide, ?_, Or.inl ?_⟩
    · intro m hm hmT
      rcases tieb_zmod5 m with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hm
      · exact tieb_f7_lt F 4 (by decide) (by decide) (by decide) hN7d
      · exact absurd (by decide) hmT
      · exact absurd (by decide) hmT
      · exact hw
    · show ⟪F.N 7, cross (x 2 - x 3) (x 0 - x 3)⟫ ≠ 0
      exact tieb_det_ne (ViewGen.N_ne_zero F 7) hN7e hN7d hdu hed hg03.ne'

/-- **Certificate B (`Y = 0`, `z0 < z1`)**: facet `7` slide, rim `0 5 3 6 1`, chord `3 → 6`, `σ = -1`. -/
theorem tieb_fcv_Y0B (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫)
    (hY : ⟪F.N 3, x 6 - x 2⟫ = 0) (hw : F.f 7 (x 0) < F.f 7 (x 1))
    (h01 : ⟪x 0, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫) : FaceChordView F 7 := by
  have e03 := offz_03 F h4 h5 h25 h26
  have e46 := offz_46 h4 h5
  have g543 := offz_543 F h4 h5 h25 h26
  have hN0 := tieb_cx_N0 F h4 h5 h25 h26 hY.le
  have hN1 := tieb_cx_N1 F h4 h5 h25 h26 hY.ge
  obtain ⟨lam, hlam, hx6, hN5d, hN7d⟩ := tieb_Y0_par F h4 h5 h25 h26 hY
  obtain ⟨hg03, hg06, hdu⟩ := tieb_g03 F h4 h5 h25 h26
  have lt4 := r25z_lt4 F h4 h5 h25 h26
  have z14 := lt4 1 (by decide) (by decide)
  have n36 : ⟪F.N 3, x 6 - x 3⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), sub_zero]; exact F.neg 3 6 (by decide)
  have n56 : 0 < ⟪F.N 5, x 6 - x 3⟫ := by
    rw [F.inner_sub, F.zero 5 6 (by decide), zero_sub]; linarith [F.neg 5 3 (by decide)]
  have hN7e : ⟪F.N 7, x 6 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 3 (by decide), sub_self]
  have hed : ⟪x 6 - x 3, x 4 - x 5⟫ ≠ 0 := by
    rw [inner_sub_left]; intro h; linarith [g543.2]
  have p03 : ⟪x 0 - x 3, x 6 - x 3⟫ ≠ 0 := by
    rw [real_inner_comm (x 6 - x 3) (x 0 - x 3), hg06]; exact hg03.ne'
  have p30 : ⟪x 3 - x 0, x 6 - x 3⟫ ≠ 0 := tieb_ne_swap p03
  have a23 : (2 : ZMod 5) + 1 = 3 := rfl
  have r0 : tiebRimB 0 = 0 := rfl
  have r1 : tiebRimB 1 = 5 := rfl
  have r2 : tiebRimB 2 = 3 := rfl
  have r3 : tiebRimB 3 = 6 := rfl
  have r4 : tiebRimB 4 = 1 := rfl
  have hzB : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (tiebRimB i)) (x 4 - x 5 + t • ((-1 : ℝ) • (x 6 - x 3))) := by
    filter_upwards [r25z_ev_lt (w := (-1 : ℝ) • (x 6 - x 3)) g543.1,
      r25z_ev_lt (w := (-1 : ℝ) • (x 6 - x 3)) (show ⟪x 3, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ by
        linarith [g543.2]),
      r25z_ev_lt (w := (-1 : ℝ) • (x 6 - x 3)) (show ⟪x 1, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ by linarith),
      r25z_ev_lt (w := (-1 : ℝ) • (x 6 - x 3)) h01,
      r25z_ev_lt (w := (-1 : ℝ) • (x 6 - x 3)) (show ⟪x 5, x 4 - x 5⟫ < ⟪x 0, x 4 - x 5⟫ by
        linarith [g543.1])] with t c1 c2 c3 c4 c5
    refine Or.inl (tieb_strictUnimodal_five_b _ ?_ c1 c2 c3 c4)
    intro i
    rcases tieb_zmod5 i with rfl | rfl | rfl | rfl | rfl
    · exact c5.ne'
    · exact c1.ne
    · exact c2.ne
    · exact c3.ne'
    · exact c4.ne'
  refine tieb_faceChordView_slide (k := 5) (by norm_num) F 7 (x 4 - x 5) (-1) tiebRimB 2
    tiebTnB tiebTpB tiebSpB tieb_certB hN7d ?_ ?_ ?_ ?_ (by norm_num) hzB ?_
  · intro i hi
    rcases tieb_zmod5 i with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inl (r25z_d_neg F 2 (by decide) (by decide)),
        Or.inr ⟨r25z_N3_d F, by show 0 < (-1 : ℝ) * ⟪F.N 3, x 6 - x 3⟫; linarith⟩⟩
    · exact ⟨Or.inl (r25z_d_neg F 6 (by decide) (by decide)),
        Or.inr ⟨r25z_N3_d F, by show 0 < (-1 : ℝ) * ⟪F.N 3, x 6 - x 3⟫; linarith⟩⟩
    · exact absurd rfl hi
    · exact ⟨Or.inr ⟨hN5d, by show (-1 : ℝ) * ⟪F.N 5, x 6 - x 3⟫ < 0; linarith⟩, Or.inl hN1⟩
    · exact ⟨Or.inl hN0, Or.inl hN1⟩
  · exact (r25z_d_pos F 8 (by decide) (by decide)).ne'
  · intro q hq hqr
    fin_cases q <;> first
      | exact absurd hq (by decide)
      | exact absurd rfl (hqr 2)
      | exact absurd rfl (hqr 3)
      | exact ⟨1, -lam, by linarith, Or.inr (Or.inl ⟨rfl, by linarith⟩), by
          show x 2 = x 3 + (1 : ℝ) • (x 6 - x 3) + (-lam) • (x 4 - x 5)
          rw [hx6, one_smul]
          ext j
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          ring⟩
  · intro i j hij hp
    rcases tieb_zmod5 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases tieb_zmod5 j with rfl | rfl | rfl | rfl | rfl <;>
      try (first | exact absurd rfl hij | exact absurd (by decide) hp)
    all_goals simp only [a23, r0, r1, r2, r3, r4]
    all_goals first | exact Or.inr p03 | exact Or.inr p30 |
      (left; rw [inner_sub_left]; intro h; linarith [g543.1, g543.2])
  · refine ⟨0, by decide, ?_, Or.inl ?_⟩
    · intro m hm hmT
      rcases tieb_zmod5 m with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hm
      · exact tieb_f7_lt F 5 (by decide) (by decide) (by decide) hN7d
      · exact absurd (by decide) hmT
      · exact absurd (by decide) hmT
      · exact hw
    · show ⟪F.N 7, cross (x 6 - x 3) (x 0 - x 3)⟫ ≠ 0
      exact tieb_det_ne (ViewGen.N_ne_zero F 7) hN7e hN7d hdu hed (by rw [hg06]; exact hg03.ne')

/-- The `R25z` rim `0 4 3 2 1` on facet `7` has strictly unimodal depths along the slide when `x 1` is below `x 0`
along it. -/
theorem tieb_hzA (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (h21 : ⟪x 2, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫)
    (hv1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪x 1, x 4 - x 5 + t • ((1 : ℝ) • (x 2 - x 3))⟫ <
      ⟪x 0, x 4 - x 5 + t • ((1 : ℝ) • (x 2 - x 3))⟫) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (tiebRimA i)) (x 4 - x 5 + t • ((1 : ℝ) • (x 2 - x 3))) := by
  have e03 := offz_03 F h4 h5 h25 h26
  have g543 := offz_543 F h4 h5 h25 h26
  have g23 := offz_23 F h4 h5 h25 h26 hv2
  filter_upwards [r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 3)) (show ⟪x 0, x 4 - x 5⟫ < ⟪x 4, x 4 - x 5⟫ by
      linarith [g543.2]),
    r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 3)) g543.2,
    r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 3)) g23,
    r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 3)) h21, hv1] with t c1 c2 c3 c5 c4
  refine Or.inl (tieb_strictUnimodal_five_a _ ?_ c1 c2 c3 c4)
  intro i
  rcases tieb_zmod5 i with rfl | rfl | rfl | rfl | rfl
  · exact c1.ne
  · exact c2.ne'
  · exact c3.ne'
  · exact c5.ne
  · exact c4.ne

/-- The `Y = 0` depth-separated letters (`F3`, SAMPLED: `DepthSepAt`, `a = 3`, `c = 2` on 625 of 625 sample points):
at the double tie `z1 = z0` with `g = ⟪x 1 - x 0, x 2 - x 3⟫ > 0`, `UniOrSep` of rim `0 4 3 2 1` along the slide. -/
def TiebY0zSep {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ ∧ 0 < ⟪x 1 - x 0, x 2 - x 3⟫ ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (tiebRimA i)) (x 4 - x 5 + t • ((1 : ℝ) • (x 2 - x 3)))

/-- **`Y = 0` closes on facet `7`** (spec 3.4), with the sampled letters `hw` (`f7 x0 < f7 x1`), `h21`
(`z2 < z1`) and, at the double tie `z1 = z0`, `g < 0` or `TiebY0zSep`. -/
theorem tieb_fcv_Y0 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hY : ⟪F.N 3, x 6 - x 2⟫ = 0) (hw : F.f 7 (x 0) < F.f 7 (x 1))
    (h21 : ⟪x 2, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫)
    (hz : ⟪x 1, x 4 - x 5⟫ ≠ ⟪x 0, x 4 - x 5⟫ ∨
      (⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ ∧ ⟪x 1 - x 0, x 2 - x 3⟫ < 0 ∧
        ⟪x 1 - x 3, x 2 - x 3⟫ ≠ 0) ∨ TiebY0zSep F) :
    FaceChordView F 7 := by
  obtain ⟨hg03, -, -⟩ := tieb_g03 F h4 h5 h25 h26
  rcases hz with hne | ⟨htie, hg, hg3⟩ | ⟨htie, hg, hsep⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact tieb_fcv_Y0A F h4 h5 h25 h26 hv2 hY hw h21 hlt.le (fun h => absurd h hne)
        (fun h => absurd h hne)
        (tieb_hzA F h4 h5 h25 h26 hv2 h21 (r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 3)) hlt))
    · exact tieb_fcv_Y0B F h4 h5 h25 h26 hY hw hgt
  · exact tieb_fcv_Y0A F h4 h5 h25 h26 hv2 hY hw h21 htie.le (fun _ => hg.ne) (fun _ => hg3)
      (tieb_hzA F h4 h5 h25 h26 hv2 h21
        (tieb_ev_lt_tie htie (by rw [one_smul]; exact hg)))
  · refine tieb_fcv_Y0A F h4 h5 h25 h26 hv2 hY hw h21 htie.le (fun _ => hg.ne') (fun _ => ?_) hsep
    have : ⟪x 1 - x 3, x 2 - x 3⟫ = ⟪x 1 - x 0, x 2 - x 3⟫ + ⟪x 2 - x 3, x 0 - x 3⟫ := by
      rw [← real_inner_comm (x 2 - x 3) (x 0 - x 3), ← inner_add_left]; congr 1; abel
    rw [this]; exact (add_pos hg hg03).ne'

/-! ## 3.5 The reduced final statement -/

/-- **`tieb_far`** (F2, SAMPLED, open): the far vertex `X` (`2` for `Y > 0`, `6` for `Y < 0`) is strictly
farther from `0345` than `x 1`.  0 exceptions on 13213 generic and about 53000 tie points. -/
def tieb_far {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (0 < ⟪F.N 3, x 6 - x 2⟫ → F.f 3 (x 2) < F.f 3 (x 1)) ∧
    (⟪F.N 3, x 6 - x 2⟫ < 0 → F.f 3 (x 6) < F.f 3 (x 1))

/-- **`TiebLetters`** (F3, SAMPLED, open): the strict letters used by the tie-breaking certificates.
At `Y = 0`: `f7 x0 < f7 x1` (21430 of 21430), `z2 < z1` (14876 of 14876), and at the depth tie `z1 = z0` the
`g < 0` letters or `TiebY0zSep` (625 of 625).  At `z1 = z0`: `X1 ≠ X0` and `X1 ≠ X3` (`X3 < X1 < X0` on 7517
of 7517). -/
def TiebLetters {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪F.N 3, x 6 - x 2⟫ = 0 → F.f 7 (x 0) < F.f 7 (x 1) ∧ ⟪x 2, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫ ∧
    (⟪x 1, x 4 - x 5⟫ ≠ ⟪x 0, x 4 - x 5⟫ ∨
      (⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ ∧ ⟪x 1 - x 0, x 2 - x 3⟫ < 0 ∧
        ⟪x 1 - x 3, x 2 - x 3⟫ ≠ 0) ∨ TiebY0zSep F)) ∧
  (⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ →
    ⟪x 1, x 0 - x 3⟫ ≠ ⟪x 0, x 0 - x 3⟫ ∧ ⟪x 1, x 0 - x 3⟫ ≠ ⟪x 3, x 0 - x 3⟫)

/-- On `R25z` in the `5`-valley, `R25zThin2` with `tieb_far`, `TiebLetters` and no `Y > 0 ∧ z2 = z1` gives a
face chord. -/
theorem tieb_anyFaceChord (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hthin : R25zThin2 F) (hfar : tieb_far F) (hL : TiebLetters F)
    (hno : ¬ (0 < ⟪F.N 3, x 6 - x 2⟫ ∧ ⟪x 2, x 4 - x 5⟫ = ⟪x 1, x 4 - x 5⟫)) :
    ∃ T, FaceChordView F T := by
  by_cases hY : ⟪F.N 3, x 6 - x 2⟫ = 0
  · obtain ⟨hw, h21, hz⟩ := hL.1 hY
    exact ⟨7, tieb_fcv_Y0 F h4 h5 h25 h26 hv2 hY hw h21 hz⟩
  have rl : ∀ t : Fin 9, 2 ∈ s0x_S24 t → 6 ∈ s0x_S24 t → 4 ∉ s0x_S24 t →
      0 < ⟪F.N 3, x 6 - x 2⟫ * ⟪F.N t, x 4 - x 5⟫ := fun t a b c =>
    r25z_rimLetter F h4 h5 h25 h26 hv2 t a b c hY
  rcases hthin with h | h | h | h | ⟨hYp, h⟩ | ⟨hYn, h⟩
  · exact absurd h hY
  · rcases lt_or_gt_of_ne hY with hYn | hYp
    · exact absurd (r25zcx_N0 F h4 h5 h25 h26 hYn) (by rw [h]; exact lt_irrefl 0)
    · exact ⟨3, tieb_fcv_K32w F h4 h5 h25 h26 hv2 h.ge
        ((mul_pos_iff_of_pos_left hYp).mp (rl 7 (by decide) (by decide) (by decide)))⟩
  · rcases lt_or_gt_of_ne hY with hYn | hYp
    · exact ⟨3, tieb_fcv_K36w F h4 h5 h25 h26 h.le (by nlinarith [rl 7 (by decide) (by decide) (by decide)])⟩
    · exact absurd (r25zcx_N1 F h4 h5 h25 h26 hYp) (by rw [h]; exact lt_irrefl 0)
  · obtain ⟨hX10, hX13⟩ := hL.2 h
    rcases lt_or_gt_of_ne hY with hYn | hYp
    · by_cases hN1 : 0 < ⟪F.N 1, x 4 - x 5⟫
      · exact ⟨3, tieb_fcv_X6z F h4 h5 h25 h26 hv2 hN1 hYn h hX10 hX13 (hfar.2 hYn)⟩
      · exact ⟨3, tieb_fcv_K36w F h4 h5 h25 h26 (not_lt.mp hN1)
          (by nlinarith [rl 7 (by decide) (by decide) (by decide)])⟩
    · by_cases hN0 : ⟪F.N 0, x 4 - x 5⟫ < 0
      · exact ⟨3, tieb_fcv_X2z F h4 h5 h25 h26 hv2 hN0 hYp h hX10 hX13 (hfar.1 hYp)⟩
      · exact ⟨3, tieb_fcv_K32w F h4 h5 h25 h26 hv2 (not_lt.mp hN0)
          ((mul_pos_iff_of_pos_left hYp).mp (rl 7 (by decide) (by decide) (by decide)))⟩
  · rcases h with h | h
    · exact absurd ⟨hYp, h⟩ hno
    · exact absurd h (hfar.1 hYp).ne
  · exact absurd h (hfar.2 hYn).ne

/-- **`TiebCut`**: on `R25z` in the `5`-valley, `tieb_far` or `TiebLetters` fails, or `Y > 0 ∧ z2 = z1`. -/
def TiebCut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ →
    ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ → ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫ →
    ¬ tieb_far F ∨ ¬ TiebLetters F ∨ (0 < ⟪F.N 3, x 6 - x 2⟫ ∧ ⟪x 2, x 4 - x 5⟫ = ⟪x 1, x 4 - x 5⟫)

/-- **Reduced tie-breaking cut on the hole**, for `F` and `sym24 F`. -/
theorem tiebCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    TiebCut F ∧ TiebCut (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun h4 h5 hv2 h25 h26 => ?_, fun h4 h5 hv2 h25 h26 => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨hfar, hL, hno⟩ := hc
    exact hA (tieb_anyFaceChord F h4 h5 h25 h26 hv2 (r25z_thin2_of_hole hF h4 h5 hv2 h25 h26) hfar hL
      (fun h => hno h.1 h.2))
  · by_contra hc
    push Not at hc
    obtain ⟨hfar, hL, hno⟩ := hc
    obtain ⟨T, hT⟩ := tieb_anyFaceChord (Sym.sym24 F) h4 h5 h25 h26 hv2
      (r25z_thin2_of_hole_sym hF h4 h5 hv2 h25 h26) hfar hL (fun h => hno h.1 h.2)
    exact hA ⟨_, faceChordView_sym F hT⟩

end Minimality.T24.OSpec
