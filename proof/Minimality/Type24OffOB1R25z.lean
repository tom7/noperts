module

public import MathlibSubset
public import Minimality.Type24MerC6C10
public import Minimality.Type24OffOB1All5

/-!
# Type 24 off-`OB1`: the `R25z` corner by the diagonal slide face chord (job OFFR25Z)

nopert229 notes/RESMAP-OFFOB1.md section OFFR25Z.

On `R25z` (`J64GL3`, `Type24OffOB1All4.lean`: the `64` tie, `2 ~ 5` and `2 ~ 6` along `u0 = x 0 - x 3`) the diagonals
`03` and `45` of `0345` are perpendicular, so `d = x 4 - x 5` is the in-plane perpendicular of the chord `03`.  At the
view `d` the facet `0345` is edge-on, `4` and `5` lie over the chord (`025 235` down, `046 346` up), and the depths of
the chord ends tie (`offz_03`).  The rim is `0 3 X 1` with `X` the one of `2`, `6` that lies farther from `0345`:
`X = 2` when `126` and `236` face `+d`, `X = 6` when they face `-d`.  Slide along the chord, `u = d + t σ (x 3 - x 0)`:
with `σ = -1` on rim `0 3 2 1` and `σ = 1` on rim `0 3 6 1` the depth sequence is strictly unimodal for small `t > 0`
whatever the place of `x 1` along `d` (only `⟪x 1, d⟫ ≠ ⟪x 0, d⟫` is used).  The chord `03` is a diagonal of `0345`
(no second facet contains it), so the engine is the slide variant of `faceChordView_of_rimCert_cr`
(`r25z_faceChordView_slide_cr`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.Mer

/-- **Chord-slide rim engine for a diagonal chord** (`faceChordView_of_rimCert_slide` with the transversality
`hcr` of `faceChordView_of_rimCert_cr` for `hca`: `cross u (x (r (a + 1)) - x (r a))` does not change along the
slide).  Take `tn a = T` in the certificate. -/
theorem r25z_faceChordView_slide_cr {k : ℕ} [NeZero k] (hk : 3 ≤ k) {x : Fin 7 → ℝ³}
    (F : S0xFac 9 s0x_S24 x) (T : Fin 9) (u0 : ℝ³) (σ : ℝ) (r : ZMod k → Fin 7) (a : ZMod k)
    (tn tp sp : ZMod k → Fin 9) (hcert : RimCert T r a tn tp sp)
    (hnu : ⟪F.N T, u0⟫ = 0)
    (hsg : ∀ i, i ≠ a → ⟪F.N (tn i), u0⟫ < 0 ∧ 0 < ⟪F.N (tp i), u0⟫)
    (hcr : cross u0 (x (r (a + 1)) - x (r a)) ≠ 0)
    (hmid : ∀ q ∈ s0x_S24 T, (∀ j, q ≠ r j) → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q = x (r a) + s • (x (r (a + 1)) - x (r a)) + δ • u0)
    (hinj : ∀ i j : ZMod k, i ≠ j → ({i, j} : Finset (ZMod k)) ≠ {a, a + 1} →
      ⟪x (r i), u0⟫ ≠ ⟪x (r j), u0⟫)
    (hσ : σ ≠ 0)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (r i)) (u0 + t • (σ • (x (r (a + 1)) - x (r a)))))
    (hfar : ∃ w, r w ∉ s0x_S24 T ∧
      (∀ m, m ≠ w → r m ∉ s0x_S24 T → F.f T (x (r w)) < F.f T (x (r m))) ∧
      (⟪F.N T, cross (x (r (a + 1)) - x (r a)) (x (r w) - x (r a))⟫ ≠ 0 ∨
        ⟪x (r w) - x (r a), x (r (a + 1)) - x (r a)⟫ < 0 ∨
        ⟪x (r w) - x (r (a + 1)), x (r a) - x (r (a + 1))⟫ < 0)) :
    FaceChordView F T := by
  set e := x (r (a + 1)) - x (r a)
  have he_ne : e ≠ 0 := by
    intro h0
    have hsp := hcert.2.2.2.1 a
    have h1 := F.zero (sp a) (r a) hsp.1
    have h2 := F.neg (sp a) (r (a + 1)) hsp.2
    have heq : x (r (a + 1)) = x (r a) := sub_eq_zero.mp h0
    rw [heq, h1] at h2
    exact lt_irrefl 0 h2
  have hee_pos : 0 < ⟪e, e⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr he_ne)
  have hNT_e : ⟪F.N T, e⟫ = 0 := by
    have hc := hcert.2.2.1
    have := (F.hN T (x (r (a + 1))) (x (r a))).symm
    rw [F.zero T (r (a + 1)) hc.2.1, F.zero T (r a) hc.1, sub_self] at this
    exact this
  have h_open_lt : ∀ (v : ℝ³) (c : ℝ), ⟪v, u0⟫ < c →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪v, u0 + t • (σ • e)⟫ < c := by
    intro v c hvc
    have hcont : ContinuousAt (fun t : ℝ => ⟪v, u0 + t • (σ • e)⟫) 0 := by
      have : (fun t : ℝ => ⟪v, u0 + t • (σ • e)⟫) = fun t : ℝ => ⟪v, u0⟫ + t * (σ * ⟪v, e⟫) := by
        ext t; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [this]
      exact continuous_const.add (continuous_id.mul continuous_const) |>.continuousAt
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using hvc))
  have h_open_gt : ∀ (v : ℝ³) (c : ℝ), c < ⟪v, u0⟫ →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), c < ⟪v, u0 + t • (σ • e)⟫ := by
    intro v c hvc
    have hcont : ContinuousAt (fun t : ℝ => ⟪v, u0 + t • (σ • e)⟫) 0 := by
      have : (fun t : ℝ => ⟪v, u0 + t • (σ • e)⟫) = fun t : ℝ => ⟪v, u0⟫ + t * (σ * ⟪v, e⟫) := by
        ext t; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [this]
      exact continuous_const.add (continuous_id.mul continuous_const) |>.continuousAt
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by simpa using hvc))
  have h_open_ne : ∀ (v : ℝ³), ⟪v, u0⟫ ≠ 0 →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪v, u0 + t • (σ • e)⟫ ≠ 0 := by
    intro v hv
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact (h_open_lt v 0 hlt).mono fun _ h => h.ne
    · exact (h_open_gt v 0 hgt).mono fun _ h => h.ne'
  have h_sg : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : ZMod k, i ≠ a →
      ⟪F.N (tn i), u0 + t • (σ • e)⟫ < 0 ∧ 0 < ⟪F.N (tp i), u0 + t • (σ • e)⟫ := by
    rw [eventually_all]
    intro i
    by_cases hia : i = a
    · exact Eventually.of_forall fun _ hi => absurd hia hi
    · have h1 := h_open_lt (F.N (tn i)) 0 (hsg i hia).1
      have h2 := h_open_gt (F.N (tp i)) 0 (hsg i hia).2
      exact (h1.and h2).mono fun _ ⟨ha, hb⟩ _ => ⟨ha, hb⟩
  have h_ca : ∀ᶠ t in 𝓝[>] (0 : ℝ), cross (u0 + t • (σ • e)) e ≠ 0 := Eventually.of_forall fun t => by
    rw [show cross (u0 + t • (σ • e)) e = cross u0 e by ext j; fin_cases j <;> simp [cross] <;> ring]; exact hcr
  have h_mid : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q ∈ s0x_S24 T, (∀ j, q ≠ r j) →
      ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
        x q = x (r a) + s • e + δ • (u0 + t • (σ • e)) := by
    rw [eventually_all]
    intro q
    by_cases hqT : q ∈ s0x_S24 T
    · by_cases hqr : ∀ j, q ≠ r j
      · obtain ⟨s, δ, hs, hs1, hδ, hx⟩ := hmid q hqT hqr
        set c := |δ * σ| + 1
        have hpos_eps : 0 < min s (1 - s) / c := div_pos (lt_min hs (by linarith)) (by positivity)
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 (min s (1 - s) / c) :=
          Ioo_mem_nhdsGT hpos_eps
        refine hev.mono fun t ⟨ht, ht_lt⟩ _ _ => ?_
        have htc : t * c < min s (1 - s) := (lt_div_iff₀ (by positivity)).mp ht_lt
        have h_abs : |t * δ * σ| ≤ t * c := by
          rw [mul_assoc, abs_mul, abs_of_pos ht]
          exact mul_le_mul_of_nonneg_left (by dsimp [c]; linarith) ht.le
        have h_abs' : |t * δ * σ| < min s (1 - s) := lt_of_le_of_lt h_abs htc
        have h_lo : -(1 - s) < t * δ * σ := by
          have := neg_lt_of_abs_lt (lt_of_lt_of_le h_abs' (min_le_right _ _))
          linarith
        have h_hi : t * δ * σ < s :=
          lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le h_abs' (min_le_left _ _))
        refine ⟨s - t * δ * σ, δ, by linarith, by linarith, hδ, ?_⟩
        rw [hx]
        ext j; simp [e]; ring
      · exact Eventually.of_forall fun _ _ h => absurd h hqr
    · exact Eventually.of_forall fun _ h => absurd h hqT
  have h_chord_ne : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪e, u0 + t • (σ • e)⟫ ≠ 0 := by
    have h_pos_set : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → ⟪e, u0 + t • (σ • e)⟫ ≠ 0 := by
      by_cases h0 : ⟪e, u0⟫ = 0
      · refine ⟨1, one_pos, fun t ht _ => ?_⟩
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h0, zero_add]
        exact mul_ne_zero ht.ne' (mul_ne_zero hσ hee_pos.ne')
      · refine ⟨|⟪e, u0⟫| / (|σ * ⟪e, e⟫| + 1), div_pos (abs_pos.mpr h0) (by positivity),
          fun t ht ht_lt => ?_⟩
        have htc : t * (|σ * ⟪e, e⟫| + 1) < |⟪e, u0⟫| := (lt_div_iff₀ (by positivity)).mp ht_lt
        have h_abs : |t * (σ * ⟪e, e⟫)| < |⟪e, u0⟫| := by
          rw [abs_mul, abs_of_pos ht]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) ht.le) htc
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        intro heq
        have : |t * (σ * ⟪e, e⟫)| = |⟪e, u0⟫| := by
          rw [show t * (σ * ⟪e, e⟫) = -⟪e, u0⟫ by linarith, abs_neg]
        linarith
    obtain ⟨ε, hε, hε_ne⟩ := h_pos_set
    exact Filter.Eventually.mono (Ioo_mem_nhdsGT hε) fun t ⟨ht, ht_lt⟩ => hε_ne t ht ht_lt
  have h_inj : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Function.Injective fun i : ZMod k => ⟪x (r i), u0 + t • (σ • e)⟫ := by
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
        · have hne : ⟪x (r i) - x (r j), u0⟫ ≠ 0 := by
            rw [inner_sub_left, sub_ne_zero]
            exact hinj i j hij hpair
          exact (h_open_ne (x (r i) - x (r j)) hne).mono fun _ h _ => h
    refine h_pairs.mono fun t ht i j hij => ?_
    by_contra hne
    apply ht i j hne
    dsimp at hij
    rw [inner_sub_left, hij, sub_self]
  have h_all : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ i, i ≠ a → ⟪F.N (tn i), u0 + t • (σ • e)⟫ < 0 ∧ 0 < ⟪F.N (tp i), u0 + t • (σ • e)⟫) ∧
      cross (u0 + t • (σ • e)) e ≠ 0 ∧
      (∀ q ∈ s0x_S24 T, (∀ j, q ≠ r j) → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
        x q = x (r a) + s • e + δ • (u0 + t • (σ • e))) ∧
      Function.Injective (fun i => ⟪x (r i), u0 + t • (σ • e)⟫) ∧
      UniOrSep (fun i => x (r i)) (u0 + t • (σ • e)) :=
    h_sg.and (h_ca.and (h_mid.and (h_inj.and hz)))
  obtain ⟨t, hsg_t, hca_t, hmid_t, hinj_t, hz_t⟩ := h_all.exists
  have hnu_t : ⟪F.N T, u0 + t • (σ • e)⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hnu, hNT_e, mul_zero,
      mul_zero, add_zero]
  exact faceChordView_of_rimCert_cr hk F T (u0 + t • (σ • e)) r a tn tp sp hcert
    hnu_t hsg_t hca_t hmid_t hinj_t hz_t hfar


end Minimality.T24.Mer

namespace Minimality.T24.OSpec

open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

/-! ## Vector identities -/

theorem r25z_cross_cross_eq (a b n : ℝ³) : cross (cross a b) n = ⟪a, n⟫ • b - ⟪b, n⟫ • a := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
      cross_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] <;> ring

private theorem r25z_inner_cross_cross (A B C : ℝ³) :
    ⟪cross A B, cross A C⟫ = ⟪A, A⟫ * ⟪B, C⟫ - ⟪A, B⟫ * ⟪A, C⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp; ring

/-- Two nonzero perpendicular vectors have a nonzero cross product. -/
theorem r25z_cross_ne {a b : ℝ³} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ⟪a, b⟫ = 0) : cross a b ≠ 0 := by
  intro h
  have e := r25z_inner_cross_cross a b b
  rw [h, inner_zero_left, hab] at e
  have h1 : 0 < ⟪a, a⟫ := real_inner_self_pos.mpr ha
  have h2 : 0 < ⟪b, b⟫ := real_inner_self_pos.mpr hb
  nlinarith

/-- `⟪N_T, cross e v⟫ ≠ 0` for `e, d` in the facet plane, `e ⊥ d`, and `⟪v, d⟫ ≠ 0`. -/
theorem r25z_det_ne {N e d v : ℝ³} (hN : N ≠ 0) (he : e ≠ 0) (hd : d ≠ 0) (hNe : ⟪N, e⟫ = 0)
    (hNd : ⟪N, d⟫ = 0) (hed : ⟪e, d⟫ = 0) (hv : ⟪d, v⟫ ≠ 0) : ⟪N, cross e v⟫ ≠ 0 := by
  set L := cross e d
  have hL : L ≠ 0 := r25z_cross_ne he hd hed
  have hLN : cross L N = 0 := by
    rw [r25z_cross_cross_eq, real_inner_comm, hNe, real_inner_comm, hNd, zero_smul, zero_smul, sub_zero]
  have key : ⟪L, L⟫ • N = ⟪N, L⟫ • L := by
    have := r25z_cross_cross_eq L N L
    rw [hLN] at this
    have h0 : cross (0 : ℝ³) L = 0 := by ext i; fin_cases i <;> simp [cross]
    rw [h0] at this
    exact (sub_eq_zero.mp this.symm)
  have hLL : 0 < ⟪L, L⟫ := real_inner_self_pos.mpr hL
  have hLv : ⟪L, cross e v⟫ = ⟪e, e⟫ * ⟪d, v⟫ := by
    rw [r25z_inner_cross_cross, hed, zero_mul, sub_zero]
  have hee : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr he
  intro h0
  have e2 := congrArg (fun w => ⟪w, cross e v⟫) key
  simp only [real_inner_smul_left, h0, mul_zero, hLv] at e2
  have hNL : ⟪N, L⟫ = 0 := by
    rcases mul_eq_zero.mp e2.symm with h | h
    · exact h
    · exact absurd h (mul_ne_zero hee.ne' hv)
  rw [hNL, zero_smul] at key
  exact hN ((smul_eq_zero.mp key).resolve_left hLL.ne')

/-- Strict depth order persists along a slide for small `t > 0`. -/
theorem r25z_ev_lt {a b u0 w : ℝ³} (h : ⟪a, u0⟫ < ⟪b, u0⟫) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪a, u0 + t • w⟫ < ⟪b, u0 + t • w⟫ := by
  have hf : (fun t : ℝ => ⟪b, u0 + t • w⟫ - ⟪a, u0 + t • w⟫) =
      fun t => (⟪b, u0⟫ - ⟪a, u0⟫) + t * (⟪b, w⟫ - ⟪a, w⟫) := by
    ext t; simp only [inner_add_right, real_inner_smul_right]; ring
  have hc : ContinuousAt (fun t : ℝ => ⟪b, u0 + t • w⟫ - ⟪a, u0 + t • w⟫) 0 := by
    rw [hf]; exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
  have h0 : (0 : ℝ) < (fun t : ℝ => ⟪b, u0 + t • w⟫ - ⟪a, u0 + t • w⟫) 0 := by
    simp only [zero_smul, add_zero]; linarith
  filter_upwards [(hc.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds] with t ht
  exact sub_pos.mp ht

private theorem r25z_ev_ne {a b u0 w : ℝ³} (h : ⟪a, u0⟫ ≠ ⟪b, u0⟫) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪a, u0 + t • w⟫ ≠ ⟪b, u0 + t • w⟫ := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (r25z_ev_lt h).mono fun _ h => h.ne
  · exact (r25z_ev_lt h).mono fun _ h => h.ne'

/-! ## Membership letters along `d = x 4 - x 5` -/

private theorem r25z_d_pos (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h4 : 4 ∈ s0x_S24 t) (h5 : 5 ∉ s0x_S24 t) :
    0 < ⟪F.N t, x 4 - x 5⟫ := by
  rw [F.inner_sub, F.zero t 4 h4]; linarith [F.neg t 5 h5]

private theorem r25z_d_neg (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h4 : 4 ∉ s0x_S24 t) (h5 : 5 ∈ s0x_S24 t) :
    ⟪F.N t, x 4 - x 5⟫ < 0 := by
  rw [F.inner_sub, F.zero t 5 h5]; linarith [F.neg t 4 h4]

private theorem r25z_N3_d (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 4 - x 5⟫ = 0 := by
  rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 5 (by decide), sub_self]

theorem r25z_N3_e (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 3 - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 0 (by decide), sub_self]

/-- `4` and `5` lie over the chord `03` at the view `d` (`046 346` up, `025 235` down). -/
private theorem r25z_mid (F : S0xFac 9 s0x_S24 x) (q : Fin 7) (hq : q ∈ s0x_S24 3) (hq0 : q ≠ 0) (hq3 : q ≠ 3) :
    ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ x q = x 0 + s • (x 3 - x 0) + δ • (x 4 - x 5) := by
  have hq' : q = 4 ∨ q = 5 := by revert q; decide
  rcases hq' with rfl | rfl
  · exact (chord_middle_iff_facet_signs F (x 4 - x 5) 3 4 8 0 3 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (r25z_N3_d F)).2
      (mul_pos (r25z_d_pos F 4 (by decide) (by decide)) (r25z_d_pos F 8 (by decide) (by decide)))
  · exact (chord_middle_iff_facet_signs F (x 4 - x 5) 3 2 6 0 3 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (r25z_N3_d F)).2
      (mul_pos_of_neg_of_neg (r25z_d_neg F 2 (by decide) (by decide)) (r25z_d_neg F 6 (by decide) (by decide)))

/-- The far-vertex transversality: `⟪N3, cross (x 3 - x 0) (x w - x 0)⟫ ≠ 0` when `w` is off the depth of `0`. -/
private theorem r25z_hoff (F : S0xFac 9 s0x_S24 x) (h03 : ⟪x 0, x 4 - x 5⟫ = ⟪x 3, x 4 - x 5⟫) (w : Fin 7)
    (hw : ⟪x w, x 4 - x 5⟫ ≠ ⟪x 0, x 4 - x 5⟫) : ⟪F.N 3, cross (x 3 - x 0) (x w - x 0)⟫ ≠ 0 := by
  refine r25z_det_ne (ViewGen.N_ne_zero F 3) (ViewGen.sub_ne_zero_of_ne F (by decide))
    (ViewGen.sub_ne_zero_of_ne F (by decide)) (r25z_N3_e F) (r25z_N3_d F) ?_ ?_
  · rw [inner_sub_left]; linarith
  · rw [real_inner_comm, inner_sub_left]; exact sub_ne_zero.mpr hw

/-! ## The two rims at `d` -/

/-- Rim `0 3 2 1` (`X = 2`), its negative / positive ridge facets and the separating facets. -/
def r25zRim2 : ZMod 4 → Fin 7 := ![0, 3, 2, 1]
def r25zTn2 : ZMod 4 → Fin 9 := ![3, 6, 0, 0]
def r25zTp2 : ZMod 4 → Fin 9 := ![3, 7, 5, 1]
def r25zSp2 : ZMod 4 → Fin 9 := ![0, 8, 2, 5]
/-- Rim `0 3 6 1` (`X = 6`). -/
def r25zRim6 : ZMod 4 → Fin 7 := ![0, 3, 6, 1]
def r25zTn6 : ZMod 4 → Fin 9 := ![3, 7, 5, 0]
def r25zTp6 : ZMod 4 → Fin 9 := ![3, 8, 1, 1]
def r25zSp6 : ZMod 4 → Fin 9 := ![0, 6, 4, 5]

set_option synthInstance.maxSize 1024 in
theorem r25z_cert2 : Minimality.T24.Mer.RimCert 3 r25zRim2 0 r25zTn2 r25zTp2 r25zSp2 := by decide
set_option synthInstance.maxSize 1024 in
theorem r25z_cert6 : Minimality.T24.Mer.RimCert 3 r25zRim6 0 r25zTn6 r25zTp6 r25zSp6 := by decide

/-- **Rim `0 3 2 1`** (`126`, `236` up along `d`): the chord-`03` slide with `σ = -1` (`0` above `3` along the
slide) gives `FaceChordView F 3`. -/
private theorem r25z_fcv_X2 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hN0 : ⟪F.N 0, x 4 - x 5⟫ < 0) (hN1 : 0 < ⟪F.N 1, x 4 - x 5⟫)
    (hN5 : 0 < ⟪F.N 5, x 4 - x 5⟫) (hN7 : 0 < ⟪F.N 7, x 4 - x 5⟫)
    (h10 : ⟪x 1, x 4 - x 5⟫ ≠ ⟪x 0, x 4 - x 5⟫) (h21 : ⟪x 2, x 4 - x 5⟫ ≠ ⟪x 1, x 4 - x 5⟫)
    (hf : F.f 3 (x 2) ≠ F.f 3 (x 1)) : FaceChordView F 3 := by
  have e03 := offz_03 F h4 h5 h25 h26
  have g23 := offz_23 F h4 h5 h25 h26 hv2
  have r0 : r25zRim2 0 = 0 := rfl
  have r1 : r25zRim2 1 = 3 := rfl
  have r2 : r25zRim2 2 = 2 := rfl
  have r3 : r25zRim2 3 = 1 := rfl
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  refine r25z_faceChordView_slide_cr (k := 4) (by norm_num) F 3 (x 4 - x 5) (-1) r25zRim2 0
    r25zTn2 r25zTp2 r25zSp2 r25z_cert2 (r25z_N3_d F) ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨r25z_d_neg F 6 (by decide) (by decide), hN7⟩
    · exact ⟨hN0, hN5⟩
    · exact ⟨hN0, hN1⟩
  · rw [a01, r0, r1]
    exact r25z_cross_ne (ViewGen.sub_ne_zero_of_ne F (by decide)) (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm, inner_sub_left]; linarith)
  · intro q hq hqr
    rw [a01, r0, r1]
    exact r25z_mid F q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      try (first | exact absurd rfl hij | exact absurd (by decide) hp)
    all_goals simp only [r0, r1, r2, r3]
    all_goals first | (intro h; linarith only [e03, g23, h]) | (intro h; exact h10 (by linarith only [e03, g23, h])) | (intro h; exact h21 (by linarith only [e03, g23, h]))
  · rw [a01, r0, r1]
    filter_upwards [self_mem_nhdsWithin, r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) g23,
      r25z_ev_ne (w := (-1 : ℝ) • (x 3 - x 0)) h21, r25z_ev_ne (w := (-1 : ℝ) • (x 3 - x 0)) h10]
      with t ht c1 c2 c3
    have ht' : (0 : ℝ) < t := ht
    have c0 : ⟪x 3, x 4 - x 5 + t • ((-1 : ℝ) • (x 3 - x 0))⟫ < ⟪x 0, x 4 - x 5 + t • ((-1 : ℝ) • (x 3 - x 0))⟫ := by
      have he : ⟪x 3, x 3 - x 0⟫ - ⟪x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 3 - x 0⟫ := by rw [← inner_sub_left]
      simp only [inner_add_right, real_inner_smul_right]
      nlinarith only [mul_pos ht' hee, e03, ht', hee, he]
    refine Or.inl (strictUnimodal_four_of_adj _ ?_ ?_ ?_)
    · intro i
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp only [a01, a12, a23, a30, r0, r1, r2, r3]
      · exact c0.ne'
      · exact c1.ne'
      · exact c2
      · exact c3
    · exact Or.inr (Or.inr (Or.inl c1))
    · exact Or.inl c0
  · rw [a01, r0, r1]
    rcases lt_or_gt_of_ne hf with hlt | hlt
    · refine ⟨2, by rw [r2]; decide, ?_, Or.inl ?_⟩
      · intro m hm hmT
        rcases zmod4_cases m with rfl | rfl | rfl | rfl
        · exact absurd (by decide) hmT
        · exact absurd (by decide) hmT
        · exact absurd rfl hm
        · rw [r2, r3]; exact hlt
      · rw [r2]; exact r25z_hoff F e03 2 (ne_of_lt (by linarith))
    · refine ⟨3, by rw [r3]; decide, ?_, Or.inl ?_⟩
      · intro m hm hmT
        rcases zmod4_cases m with rfl | rfl | rfl | rfl
        · exact absurd (by decide) hmT
        · exact absurd (by decide) hmT
        · rw [r2, r3]; exact hlt
        · exact absurd rfl hm
      · rw [r3]; exact r25z_hoff F e03 1 h10

/-- **Rim `0 3 6 1`** (`126`, `236` down along `d`): the chord-`03` slide with `σ = 1` gives `FaceChordView F 3`. -/
private theorem r25z_fcv_X6 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫)
    (hN0 : ⟪F.N 0, x 4 - x 5⟫ < 0) (hN1 : 0 < ⟪F.N 1, x 4 - x 5⟫)
    (hN5 : ⟪F.N 5, x 4 - x 5⟫ < 0) (hN7 : ⟪F.N 7, x 4 - x 5⟫ < 0)
    (h10 : ⟪x 1, x 4 - x 5⟫ ≠ ⟪x 0, x 4 - x 5⟫) (h16 : ⟪x 1, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫)
    (hf : F.f 3 (x 6) ≠ F.f 3 (x 1)) : FaceChordView F 3 := by
  have e03 := offz_03 F h4 h5 h25 h26
  have g543 := offz_543 F h4 h5 h25 h26
  have e46 := offz_46 h4 h5
  have g36 : ⟪x 3, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ := by linarith [g543.2]
  have r0 : r25zRim6 0 = 0 := rfl
  have r1 : r25zRim6 1 = 3 := rfl
  have r2 : r25zRim6 2 = 6 := rfl
  have r3 : r25zRim6 3 = 1 := rfl
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  refine r25z_faceChordView_slide_cr (k := 4) (by norm_num) F 3 (x 4 - x 5) 1 r25zRim6 0
    r25zTn6 r25zTp6 r25zSp6 r25z_cert6 (r25z_N3_d F) ?_ ?_ ?_ ?_ one_ne_zero ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, r25z_d_pos F 8 (by decide) (by decide)⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN0, hN1⟩
  · rw [a01, r0, r1]
    exact r25z_cross_ne (ViewGen.sub_ne_zero_of_ne F (by decide)) (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm, inner_sub_left]; linarith)
  · intro q hq hqr
    rw [a01, r0, r1]
    exact r25z_mid F q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      try (first | exact absurd rfl hij | exact absurd (by decide) hp)
    all_goals simp only [r0, r1, r2, r3]
    all_goals first | (intro h; linarith) | (intro h; exact h10 (by linarith))
  · rw [a01, r0, r1]
    filter_upwards [self_mem_nhdsWithin, r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) g36,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) h16, r25z_ev_ne (w := (1 : ℝ) • (x 3 - x 0)) h10]
      with t ht c1 c2 c3
    have ht' : (0 : ℝ) < t := ht
    have c0 : ⟪x 0, x 4 - x 5 + t • ((1 : ℝ) • (x 3 - x 0))⟫ < ⟪x 3, x 4 - x 5 + t • ((1 : ℝ) • (x 3 - x 0))⟫ := by
      have he : ⟪x 3, x 3 - x 0⟫ - ⟪x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 3 - x 0⟫ := by rw [← inner_sub_left]
      simp only [inner_add_right, real_inner_smul_right]
      nlinarith only [mul_pos ht' hee, e03, ht', hee, he]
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
    rcases lt_or_gt_of_ne hf with hlt | hlt
    · refine ⟨2, by rw [r2]; decide, ?_, Or.inl ?_⟩
      · intro m hm hmT
        rcases zmod4_cases m with rfl | rfl | rfl | rfl
        · exact absurd (by decide) hmT
        · exact absurd (by decide) hmT
        · exact absurd rfl hm
        · rw [r2, r3]; exact hlt
      · rw [r2]; exact r25z_hoff F e03 6 (ne_of_gt (by linarith))
    · refine ⟨3, by rw [r3]; decide, ?_, Or.inl ?_⟩
      · intro m hm hmT
        rcases zmod4_cases m with rfl | rfl | rfl | rfl
        · exact absurd (by decide) hmT
        · exact absurd (by decide) hmT
        · rw [r2, r3]; exact hlt
        · exact absurd rfl hm
      · rw [r3]; exact r25z_hoff F e03 1 h10


/-! ## The two `k = 3` rims at `d` (`1` hidden) -/

/-- A `3`-cycle of pairwise distinct values is strictly unimodal (one local maximum). -/
theorem r25z_strictUnimodal_three (z : ZMod 3 → ℝ) (h01 : z 0 ≠ z 1) (h12 : z 1 ≠ z 2) (h20 : z 2 ≠ z 0) :
    Minimality.StrictUnimodal z := by
  have hadj : ∀ i, z i ≠ z (i + 1) := by
    intro i
    fin_cases i
    · exact h01
    · exact h12
    · exact h20
  refine ⟨hadj, ?_⟩
  rw [Finset.card_filter]
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu]
  have e1 : (0 : ZMod 3) - 1 = 2 := by decide
  have e2 : (1 : ZMod 3) - 1 = 0 := by decide
  have e3 : (2 : ZMod 3) - 1 = 1 := by decide
  have f1 : (0 : ZMod 3) + 1 = 1 := by decide
  have f2 : (1 : ZMod 3) + 1 = 2 := by decide
  have f3 : (2 : ZMod 3) + 1 = 0 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, e1, e2, e3, f1, f2, f3]
  rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h12 with b | b <;>
    rcases lt_or_gt_of_ne h20 with c | c <;> simp [not_lt_of_gt, *] <;> (exfalso; linarith)

theorem r25z_zmod3 (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

/-- Rim `0 3 2` (`1` hidden): edges `0-3` (chord), `3-2` (`235` down, `236` up), `2-0` (`025` down, `012` up). -/
def r25zRim32 : ZMod 3 → Fin 7 := ![0, 3, 2]
def r25zTn32 : ZMod 3 → Fin 9 := ![3, 6, 2]
def r25zTp32 : ZMod 3 → Fin 9 := ![3, 7, 0]
def r25zSp32 : ZMod 3 → Fin 9 := ![0, 8, 5]
/-- Rim `0 3 6` (`1` hidden): edges `0-3` (chord), `3-6` (`236` down, `346` up), `6-0` (`016` down, `046` up). -/
def r25zRim36 : ZMod 3 → Fin 7 := ![0, 3, 6]
def r25zTn36 : ZMod 3 → Fin 9 := ![3, 7, 1]
def r25zTp36 : ZMod 3 → Fin 9 := ![3, 8, 4]
def r25zSp36 : ZMod 3 → Fin 9 := ![0, 6, 5]

set_option synthInstance.maxSize 1024 in
theorem r25z_cert32 : Minimality.T24.Mer.RimCert 3 r25zRim32 0 r25zTn32 r25zTp32 r25zSp32 := by decide
set_option synthInstance.maxSize 1024 in
theorem r25z_cert36 : Minimality.T24.Mer.RimCert 3 r25zRim36 0 r25zTn36 r25zTp36 r25zSp36 := by decide

/-- **Rim `0 3 2`** (`126`, `236` up, `012` up along `d`; `1` is hidden): the chord-`03` slide gives
`FaceChordView F 3`. -/
private theorem r25z_fcv_K32 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hN0 : 0 < ⟪F.N 0, x 4 - x 5⟫) (hN7 : 0 < ⟪F.N 7, x 4 - x 5⟫) : FaceChordView F 3 := by
  have e03 := offz_03 F h4 h5 h25 h26
  have g23 := offz_23 F h4 h5 h25 h26 hv2
  have r0 : r25zRim32 0 = 0 := rfl
  have r1 : r25zRim32 1 = 3 := rfl
  have r2 : r25zRim32 2 = 2 := rfl
  have a01 : (0 : ZMod 3) + 1 = 1 := rfl
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  refine r25z_faceChordView_slide_cr (k := 3) (by norm_num) F 3 (x 4 - x 5) 1 r25zRim32 0
    r25zTn32 r25zTp32 r25zSp32 r25z_cert32 (r25z_N3_d F) ?_ ?_ ?_ ?_ one_ne_zero ?_ ?_
  · intro i hi
    rcases r25z_zmod3 i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨r25z_d_neg F 6 (by decide) (by decide), hN7⟩
    · exact ⟨r25z_d_neg F 2 (by decide) (by decide), hN0⟩
  · rw [a01, r0, r1]
    exact r25z_cross_ne (ViewGen.sub_ne_zero_of_ne F (by decide)) (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm, inner_sub_left]; linarith)
  · intro q hq hqr
    rw [a01, r0, r1]
    exact r25z_mid F q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
  · intro i j hij hp
    rcases r25z_zmod3 i with rfl | rfl | rfl <;> rcases r25z_zmod3 j with rfl | rfl | rfl <;>
      try (first | exact absurd rfl hij | exact absurd (by decide) hp)
    all_goals simp only [r0, r1, r2]
    all_goals (intro h; linarith)
  · rw [a01, r0, r1]
    filter_upwards [self_mem_nhdsWithin, r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) g23,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) (show ⟪x 2, x 4 - x 5⟫ < ⟪x 0, x 4 - x 5⟫ by linarith)]
      with t ht c1 c2
    have ht' : (0 : ℝ) < t := ht
    have c0 : ⟪x 0, x 4 - x 5 + t • ((1 : ℝ) • (x 3 - x 0))⟫ < ⟪x 3, x 4 - x 5 + t • ((1 : ℝ) • (x 3 - x 0))⟫ := by
      have he : ⟪x 3, x 3 - x 0⟫ - ⟪x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 3 - x 0⟫ := by rw [← inner_sub_left]
      simp only [inner_add_right, real_inner_smul_right]
      nlinarith only [mul_pos ht' hee, e03, ht', hee, he]
    refine Or.inl (r25z_strictUnimodal_three _ ?_ ?_ ?_)
    · simp only [r0, r1]; exact c0.ne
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

/-- **Rim `0 3 6`** (`016` down, `046` up along `d`, `236` down; `1` is hidden): the chord-`03` slide gives
`FaceChordView F 3`. -/
private theorem r25z_fcv_K36 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫)
    (hN1 : ⟪F.N 1, x 4 - x 5⟫ < 0) (hN7 : ⟪F.N 7, x 4 - x 5⟫ < 0) : FaceChordView F 3 := by
  have e03 := offz_03 F h4 h5 h25 h26
  have g543 := offz_543 F h4 h5 h25 h26
  have g36 : ⟪x 3, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ := by linarith [g543.2, offz_46 h4 h5]
  have r0 : r25zRim36 0 = 0 := rfl
  have r1 : r25zRim36 1 = 3 := rfl
  have r2 : r25zRim36 2 = 6 := rfl
  have a01 : (0 : ZMod 3) + 1 = 1 := rfl
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  refine r25z_faceChordView_slide_cr (k := 3) (by norm_num) F 3 (x 4 - x 5) 1 r25zRim36 0
    r25zTn36 r25zTp36 r25zSp36 r25z_cert36 (r25z_N3_d F) ?_ ?_ ?_ ?_ one_ne_zero ?_ ?_
  · intro i hi
    rcases r25z_zmod3 i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, r25z_d_pos F 8 (by decide) (by decide)⟩
    · exact ⟨hN1, r25z_d_pos F 4 (by decide) (by decide)⟩
  · rw [a01, r0, r1]
    exact r25z_cross_ne (ViewGen.sub_ne_zero_of_ne F (by decide)) (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm, inner_sub_left]; linarith)
  · intro q hq hqr
    rw [a01, r0, r1]
    exact r25z_mid F q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
  · intro i j hij hp
    rcases r25z_zmod3 i with rfl | rfl | rfl <;> rcases r25z_zmod3 j with rfl | rfl | rfl <;>
      try (first | exact absurd rfl hij | exact absurd (by decide) hp)
    all_goals simp only [r0, r1, r2]
    all_goals (intro h; linarith)
  · rw [a01, r0, r1]
    filter_upwards [self_mem_nhdsWithin, r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) g36,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) (show ⟪x 0, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ by linarith)]
      with t ht c1 c2
    have ht' : (0 : ℝ) < t := ht
    have c0 : ⟪x 0, x 4 - x 5 + t • ((1 : ℝ) • (x 3 - x 0))⟫ < ⟪x 3, x 4 - x 5 + t • ((1 : ℝ) • (x 3 - x 0))⟫ := by
      have he : ⟪x 3, x 3 - x 0⟫ - ⟪x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 3 - x 0⟫ := by rw [← inner_sub_left]
      simp only [inner_add_right, real_inner_smul_right]
      nlinarith only [mul_pos ht' hee, e03, ht', hee, he]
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


/-! ## The rim letter: `126` and `236` along `d` from the height letter of `2`, `6` over `0345` -/

/-- Gram decomposition along `u`, `v`, `cross u v`. -/
private theorem r25z_gram (u v y : ℝ³) :
    (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) • y = (⟪y, u⟫ * ⟪v, v⟫ - ⟪y, v⟫ * ⟪u, v⟫) • u +
      (⟪y, v⟫ * ⟪u, u⟫ - ⟪y, u⟫ * ⟪u, v⟫) • v + ⟪y, cross u v⟫ • cross u v := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
      cross_apply_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] <;> ring

/-- The sign bookkeeping of `r25z_rimLetter` (pure algebra). -/
private theorem r25z_alg {U Q LL A A' D K H P c Y f g n : ℝ} (hU : 0 < U) (hQ : 0 < Q) (hLL : 0 < LL) (hA : 0 < A)
    (hA' : A' = A) (hf : f < 0) (hg : g = 0) (i4 : U * Q * f = A * U * D + H * P)
    (i6 : U * Q * g = A' * U * D + K * P) (hn : 0 < n) (hn' : n * LL = c * (H - K))
    (nY : Y * LL = c * K) (hY : Y ≠ 0) : 0 < Y * D := by
  subst hg; rw [hA'] at i6
  have e1 : (H - K) * P = U * Q * f := by linear_combination i6 - i4
  have hHK : (H - K) * P < 0 := by rw [e1]; exact mul_neg_of_pos_of_neg (mul_pos hU hQ) hf
  have hcHK : 0 < c * (H - K) := by rw [← hn']; exact mul_pos hn hLL
  have hcK : c * K ≠ 0 := by rw [← nY]; exact mul_ne_zero hY hLL.ne'
  have eq : Y * D * (A * U * LL * (c * (H - K))) = -(c * K) ^ 2 * ((H - K) * P) := by
    linear_combination (D * A * U * c * (H - K)) * nY - (c ^ 2 * K * (H - K)) * i6
  have hM : 0 < A * U * LL * (c * (H - K)) := mul_pos (mul_pos (mul_pos hA hU) hLL) hcHK
  have h1 : 0 < (c * K) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hcK))
  have hR : 0 < -(c * K) ^ 2 * ((H - K) * P) := by
    have := mul_pos h1 (neg_pos.mpr hHK); linarith
  rw [← eq] at hR
  exact (mul_pos_iff_of_pos_right hM).mp hR

/-- **The rim letter is the height letter** [derived]: on `R25z`, every facet `t` through `2` and `6` but not `4` faces
`d = x 4 - x 5` with the sign of `⟪N3, x 6 - x 2⟫` (`6` below `2` over `0345` iff `t` faces `+d`).  All of `2, 4, 5, 6`
lie in the plane through the diagonal crossing perpendicular to `u0`; in its frame `(d, cross u0 d)` the facet trace
through `2 6` has `4` on its inner side. -/
private theorem r25z_rimLetter (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (t : Fin 9) (h2t : 2 ∈ s0x_S24 t) (h6t : 6 ∈ s0x_S24 t) (h4t : 4 ∉ s0x_S24 t)
    (hY : ⟪F.N 3, x 6 - x 2⟫ ≠ 0) : 0 < ⟪F.N 3, x 6 - x 2⟫ * ⟪F.N t, x 4 - x 5⟫ := by
  have e03 := offz_03 F h4 h5 h25 h26
  have e45 := offz_45u F h4 h5 h25 h26
  have e46 := offz_46 h4 h5
  have g543 := offz_543 F h4 h5 h25 h26
  have g23 := offz_23 F h4 h5 h25 h26 hv2
  set u := x 0 - x 3
  set d := x 4 - x 5
  set L := cross u d
  have hud : ⟪u, d⟫ = 0 := by simp only [u, d, inner_sub_left] at e03 ⊢; linarith
  have hU : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hQ : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hLL : 0 < ⟪L, L⟫ := real_inner_self_pos.mpr (r25z_cross_ne (ViewGen.sub_ne_zero_of_ne F (by decide))
    (ViewGen.sub_ne_zero_of_ne F (by decide)) hud)
  -- the functional of facet `t` on vectors perpendicular to `u`
  have hid : ∀ w : ℝ³, ⟪w, u⟫ = 0 →
      (⟪u, u⟫ * ⟪d, d⟫) * ⟪F.N t, w⟫ = ⟪w, d⟫ * ⟪u, u⟫ * ⟪F.N t, d⟫ + ⟪w, L⟫ * ⟪F.N t, L⟫ := by
    intro w hw
    have := congrArg (fun y => ⟪F.N t, y⟫) (r25z_gram u d w)
    simp only [inner_add_right, real_inner_smul_right, hud, hw] at this
    linarith
  -- `N3` is parallel to `L`
  have hNu : ⟪F.N 3, u⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 3 (by decide), sub_self]
  have hNd : ⟪F.N 3, d⟫ = 0 := r25z_N3_d F
  have key : ⟪L, L⟫ • F.N 3 = ⟪F.N 3, L⟫ • L := by
    have hLN : cross L (F.N 3) = 0 := by
      rw [r25z_cross_cross_eq, real_inner_comm, hNu, real_inner_comm, hNd, zero_smul, zero_smul, sub_zero]
    have := r25z_cross_cross_eq L (F.N 3) L
    rw [hLN] at this
    have h0 : cross (0 : ℝ³) L = 0 := by ext i; fin_cases i <;> simp [cross]
    rw [h0] at this
    exact (sub_eq_zero.mp this.symm)
  have hNw : ∀ w : ℝ³, ⟪F.N 3, w⟫ * ⟪L, L⟫ = ⟪F.N 3, L⟫ * ⟪L, w⟫ := by
    intro w
    have := congrArg (fun y => ⟪y, w⟫) key
    simp only [real_inner_smul_left] at this
    linarith
  -- the data
  have w6u : ⟪x 6 - x 2, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have w4u : ⟪x 4 - x 2, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have f6 : ⟪F.N t, x 6 - x 2⟫ = 0 := by rw [F.inner_sub, F.zero t 6 h6t, F.zero t 2 h2t, sub_self]
  have f4 : ⟪F.N t, x 4 - x 2⟫ < 0 := by rw [F.inner_sub, F.zero t 2 h2t, sub_zero]; exact F.neg t 4 h4t
  have n46 : 0 < ⟪F.N 3, x 4 - x 6⟫ := by
    rw [F.inner_sub, F.zero 3 4 (by decide), zero_sub]; linarith [F.neg 3 6 (by decide)]
  have A6 : ⟪x 6 - x 2, d⟫ = ⟪x 4 - x 2, d⟫ := by simp only [inner_sub_left]; linarith
  have hA : 0 < ⟪x 4 - x 2, d⟫ := by rw [inner_sub_left]; linarith [g543.2]
  have i6 := hid _ w6u
  have i4 := hid _ w4u
  have i46 : ⟪L, x 4 - x 6⟫ = ⟪x 4 - x 2, L⟫ - ⟪x 6 - x 2, L⟫ := by
    rw [real_inner_comm, ← inner_sub_left]; congr 1; abel
  have n46' := hNw (x 4 - x 6)
  have nY := hNw (x 6 - x 2)
  rw [i46] at n46'
  rw [real_inner_comm (x 6 - x 2) L] at nY
  exact r25z_alg hU hQ hLL hA A6 f4 f6 i4 i6 n46 n46' nY hY

/-! ## The depth letter of `x 1` against `x 6`: derived -/

/-- A vector perpendicular to `u` and `d` is parallel to `cross u d`. -/
theorem r25z_par {u d N : ℝ³} (hNu : ⟪N, u⟫ = 0) (hNd : ⟪N, d⟫ = 0) :
    ⟪cross u d, cross u d⟫ • N = ⟪N, cross u d⟫ • cross u d := by
  have hLN : cross (cross u d) N = 0 := by
    rw [r25z_cross_cross_eq, real_inner_comm, hNu, real_inner_comm, hNd, zero_smul, zero_smul, sub_zero]
  have := r25z_cross_cross_eq (cross u d) N (cross u d)
  rw [hLN] at this
  have h0 : cross (0 : ℝ³) (cross u d) = 0 := by ext i; fin_cases i <;> simp [cross]
  rw [h0] at this
  exact (sub_eq_zero.mp this.symm)

/-- The sign bookkeeping of `r25z_lt4` (pure algebra). -/
private theorem r25z_alg2 {U Q s a1 b1 a2 b2 z0 z3 m z p1 p2 : ℝ} (hU : 0 < U) (hQ : 0 < Q) (hs : 0 < s) (hs1 : s < 1)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hz0 : z0 < 0) (hz3 : z3 < 0)
    (E1 : U * Q * 0 = a1 * Q * (s * U) + b1 * U * z0)
    (E2 : U * Q * 0 = a2 * Q * (-((1 - s) * U)) + b2 * U * z3)
    (I1 : U * Q * p1 = a1 * Q * m + b1 * U * z) (I2 : U * Q * p2 = a2 * Q * m + b2 * U * z)
    (hp1 : p1 < 0) (hp2 : p2 < 0) : z < 0 := by
  have hUQ : 0 < U * Q := mul_pos hU hQ
  have ha1 : 0 < a1 := by
    have : a1 * (Q * s * U) = -(b1 * U * z0) := by linear_combination -E1
    have h2 : 0 < -(b1 * U * z0) := by nlinarith only [mul_pos hb1 hU, hz0, hb1, hU]
    have h3 : 0 < Q * s * U := by positivity
    rw [← this] at h2; exact (mul_pos_iff_of_pos_right h3).mp h2
  have ha2 : a2 < 0 := by
    have : a2 * (Q * (1 - s) * U) = b2 * U * z3 := by linear_combination E2
    have h2 : b2 * U * z3 < 0 := by nlinarith only [mul_pos hb2 hU, hz3, hb2, hU]
    have h3 : 0 < Q * (1 - s) * U := mul_pos (mul_pos hQ (by linarith)) hU
    rw [← this] at h2; by_contra hc; push Not at hc; linarith only [mul_nonneg hc h3.le, h2, hc, h3]
  have hcomb : (a1 * b2 - a2 * b1) * U * z = U * Q * (a1 * p2 - a2 * p1) := by
    linear_combination a2 * I1 - a1 * I2
  have hL : U * Q * (a1 * p2 - a2 * p1) < 0 := by
    have : a1 * p2 - a2 * p1 < 0 := by nlinarith only [hp1, ha2, hp2, ha1]
    exact mul_neg_of_pos_of_neg hUQ this
  have hk : 0 < (a1 * b2 - a2 * b1) * U := mul_pos (by nlinarith only [hb1, ha2, hb2, ha1]) hU
  rw [← hcomb] at hL
  by_contra hc; push Not at hc; linarith only [mul_nonneg hk.le hc, hL, hk, hc]

/-- **Every vertex off `046` and `346` is below `4` along `d`** [derived] (on `R25z`: `d` is a positive combination
of the normals of `046` and `346`, which lie in the plane of `0345` by the `64` tie). -/
private theorem r25z_lt4 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (q : Fin 7) (hq4 : q ∉ s0x_S24 4) (hq8 : q ∉ s0x_S24 8) :
    ⟪x q, x 4 - x 5⟫ < ⟪x 4, x 4 - x 5⟫ := by
  have e03 := offz_03 F h4 h5 h25 h26
  have e45 := offz_45u F h4 h5 h25 h26
  have e46 := offz_46 h4 h5
  have g543 := offz_543 F h4 h5 h25 h26
  obtain ⟨s, δ, hs, hs1, -, hx4⟩ := r25z_mid F 4 (by decide) (by decide) (by decide)
  have hud : ⟪x 0 - x 3, x 4 - x 5⟫ = 0 := by rw [inner_sub_left]; linarith
  have hU : 0 < ⟪x 0 - x 3, x 0 - x 3⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hQ : 0 < ⟪x 4 - x 5, x 4 - x 5⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  -- `x 6 - x 4` is parallel to `L = cross u0 d`, so the normals of `046`, `346` are perpendicular to `L`
  have k64 := r25z_par (u := x 0 - x 3) (d := x 4 - x 5) (N := x 6 - x 4)
    (by rw [inner_sub_left]; linarith) (by rw [inner_sub_left]; linarith)
  have hL0 : ⟪x 6 - x 4, cross (x 0 - x 3) (x 4 - x 5)⟫ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at k64
    have hLL : 0 < ⟪cross (x 0 - x 3) (x 4 - x 5), cross (x 0 - x 3) (x 4 - x 5)⟫ :=
      real_inner_self_pos.mpr (r25z_cross_ne (ViewGen.sub_ne_zero_of_ne F (by decide))
        (ViewGen.sub_ne_zero_of_ne F (by decide)) hud)
    exact (ViewGen.sub_ne_zero_of_ne F (by decide : (6 : Fin 7) ≠ 4)) ((smul_eq_zero.mp k64).resolve_left hLL.ne')
  have perpL : ∀ t : Fin 9, 4 ∈ s0x_S24 t → 6 ∈ s0x_S24 t → ⟪F.N t, cross (x 0 - x 3) (x 4 - x 5)⟫ = 0 := by
    intro t h4t h6t
    have hz : ⟪F.N t, x 6 - x 4⟫ = 0 := by rw [F.inner_sub, F.zero t 6 h6t, F.zero t 4 h4t, sub_self]
    have := congrArg (fun y => ⟪F.N t, y⟫) k64
    simp only [real_inner_smul_right, hz, mul_zero] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h hL0
    · exact h
  have hid : ∀ t : Fin 9, 4 ∈ s0x_S24 t → 6 ∈ s0x_S24 t → ∀ w : ℝ³,
      ⟪x 0 - x 3, x 0 - x 3⟫ * ⟪x 4 - x 5, x 4 - x 5⟫ * ⟪F.N t, w⟫ =
        ⟪F.N t, x 0 - x 3⟫ * ⟪x 4 - x 5, x 4 - x 5⟫ * ⟪x 0 - x 3, w⟫ +
          ⟪F.N t, x 4 - x 5⟫ * ⟪x 0 - x 3, x 0 - x 3⟫ * ⟪x 4 - x 5, w⟫ := by
    intro t h4t h6t w
    have := congrArg (fun y => ⟪y, w⟫) (r25z_gram (x 0 - x 3) (x 4 - x 5) (F.N t))
    simp only [inner_add_left, real_inner_smul_left, hud, perpL t h4t h6t] at this
    linarith
  have hu0 : ⟪x 0 - x 3, x 0 - x 4⟫ = s * ⟪x 0 - x 3, x 0 - x 3⟫ := by
    rw [hx4]
    have : x 0 - (x 0 + s • (x 3 - x 0) + δ • (x 4 - x 5)) = s • (x 0 - x 3) - δ • (x 4 - x 5) := by module
    rw [this, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hud]; ring
  have hu3 : ⟪x 0 - x 3, x 3 - x 4⟫ = -((1 - s) * ⟪x 0 - x 3, x 0 - x 3⟫) := by
    have : x 3 - x 4 = (x 0 - x 4) - (x 0 - x 3) := by abel
    rw [this, inner_sub_right, hu0]; ring
  have E1 := hid 4 (by decide) (by decide) (x 0 - x 4)
  have E2 := hid 8 (by decide) (by decide) (x 3 - x 4)
  have I1 := hid 4 (by decide) (by decide) (x q - x 4)
  have I2 := hid 8 (by decide) (by decide) (x q - x 4)
  rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide), sub_self, hu0] at E1
  rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide), sub_self, hu3] at E2
  rw [F.inner_sub, F.zero 4 4 (by decide), sub_zero] at I1
  rw [F.inner_sub, F.zero 8 4 (by decide), sub_zero] at I2
  have hz0 : ⟪x 4 - x 5, x 0 - x 4⟫ < 0 := by rw [real_inner_comm, inner_sub_left]; linarith [g543.2]
  have hz3 : ⟪x 4 - x 5, x 3 - x 4⟫ < 0 := by rw [real_inner_comm, inner_sub_left]; linarith [g543.2]
  have := r25z_alg2 hU hQ hs hs1 (r25z_d_pos F 4 (by decide) (by decide)) (r25z_d_pos F 8 (by decide) (by decide))
    hz0 hz3 E1 E2 I1 I2 (F.neg 4 q hq4) (F.neg 8 q hq8)
  rw [real_inner_comm, inner_sub_left] at this; linarith

/-! ## The region theorem -/

/-- The `k = 4` letters of the chord-`03` slide on `R25z`: `012` down and `016` up along `d` (`1` on the rim), `1` off
the depth of `0` along `d`, and per side of the height letter `⟪N3, x 6 - x 2⟫` the depth letter `z2 ≠ z1` along `d`
(`X = 2` only; for `X = 6` it is derived, `r25z_lt4`; the order `z2 < z1` is not needed: `z2 < z3 = z0` is derived) and
`X ≠ 1` in height over `0345`. -/
def R25zLet4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, x 4 - x 5⟫ < 0 ∧ 0 < ⟪F.N 1, x 4 - x 5⟫ ∧ ⟪x 1, x 4 - x 5⟫ ≠ ⟪x 0, x 4 - x 5⟫ ∧
    ((0 < ⟪F.N 3, x 6 - x 2⟫ ∧ ⟪x 2, x 4 - x 5⟫ ≠ ⟪x 1, x 4 - x 5⟫ ∧ F.f 3 (x 2) ≠ F.f 3 (x 1)) ∨
      (⟪F.N 3, x 6 - x 2⟫ < 0 ∧ F.f 3 (x 6) ≠ F.f 3 (x 1)))

/-- The letters of the chord-`03` slide on `R25z`: the `k = 4` rims `0 3 2 1` / `0 3 6 1` (`R25zLet4`), or the `k = 3`
rim `0 3 2` (`1` hidden: `X = 2` by the height letter and `012` up) or `0 3 6` (`X = 6` and `016` down).  What is left
undecided: the ties and the cross combinations
(`012` up with `X = 6`, `016` down with `X = 2`). -/
def R25zLet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  R25zLet4 F ∨ (0 < ⟪F.N 3, x 6 - x 2⟫ ∧ 0 < ⟪F.N 0, x 4 - x 5⟫) ∨
    (⟪F.N 3, x 6 - x 2⟫ < 0 ∧ ⟪F.N 1, x 4 - x 5⟫ < 0)

/-- [PROVED] **`OFFR25Z`: on `R25z` in the `5`-valley the letters `R25zLet` give `FaceChordView F 3`** (the chord-`03`
slide of `0345` at `d = x 4 - x 5`; rim `0 3 2 1`, `0 3 6 1`, `0 3 2` or `0 3 6` by the height letter, the `126` /
`236` facet letters derived by `r25z_rimLetter`). -/
theorem r25z_faceChordView (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hL : R25zLet F) : FaceChordView F 3 := by
  rcases hL with ⟨hN0, hN1, h10, ⟨hY, h21, hf⟩ | ⟨hY, hf⟩⟩ | ⟨hY, hN0⟩ | ⟨hY, hN1⟩
  · have p5 := r25z_rimLetter F h4 h5 h25 h26 hv2 5 (by decide) (by decide) (by decide) hY.ne'
    have p7 := r25z_rimLetter F h4 h5 h25 h26 hv2 7 (by decide) (by decide) (by decide) hY.ne'
    exact r25z_fcv_X2 F h4 h5 h25 h26 hv2 hN0 hN1 ((mul_pos_iff_of_pos_left hY).mp p5)
      ((mul_pos_iff_of_pos_left hY).mp p7) h10 h21 hf
  · have p5 := r25z_rimLetter F h4 h5 h25 h26 hv2 5 (by decide) (by decide) (by decide) hY.ne
    have p7 := r25z_rimLetter F h4 h5 h25 h26 hv2 7 (by decide) (by decide) (by decide) hY.ne
    have h16 : ⟪x 1, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ := by
      have := r25z_lt4 F h4 h5 h25 h26 1 (by decide) (by decide); linarith [offz_46 h4 h5]
    exact r25z_fcv_X6 F h4 h5 h25 h26 hN0 hN1 (by nlinarith only [p5, hY, p7]) (by nlinarith only [p5, hY, p7]) h10 h16 hf
  · have p7 := r25z_rimLetter F h4 h5 h25 h26 hv2 7 (by decide) (by decide) (by decide) hY.ne'
    exact r25z_fcv_K32 F h4 h5 h25 h26 hv2 hN0 ((mul_pos_iff_of_pos_left hY).mp p7)
  · have p7 := r25z_rimLetter F h4 h5 h25 h26 hv2 7 (by decide) (by decide) (by decide) hY.ne
    exact r25z_fcv_K36 F h4 h5 h25 h26 hN1 (by nlinarith)

/-- [PROVED] **Off a face chord, `R25zLet` fails on `R25z`** (the cut for a later narrowing of the `R25z` disjunct). -/
private theorem r25z_not_let (F : S0xFac 9 s0x_S24 x) (hA : ¬ Gen.AnyFaceChord F) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) :
    ¬ R25zLet F :=
  fun hL => hA ⟨3, r25z_faceChordView F h4 h5 h25 h26 hv2 hL⟩


/-! ## The cut for a narrowing of the `R25z` disjunct -/

/-- **`R25zCut`**: on `R25z` in the `5`-valley (`64` tie, `2 ~ 5` and `2 ~ 6` along `u0`, `β ≥ 0`), the slide letters
`R25zLet` fail.  Every `J64GL` premise beyond these is unused. -/
def R25zCut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ →
    ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ → ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫ → ¬ R25zLet F

/-- [PROVED] **On the hole, `R25zCut` holds on both sides** (`F` and, through `π24`, `sym24 F`). -/
theorem r25zCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) : R25zCut F ∧ R25zCut (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun h4 h5 hv2 h25 h26 => r25z_not_let F hA h4 h5 h25 h26 hv2, ?_⟩
  intro h4 h5 hv2 h25 h26 hL
  exact hA ⟨_, faceChordView_sym F (r25z_faceChordView (Sym.sym24 F) h4 h5 h25 h26 hv2 hL)⟩

end Minimality.T24.OSpec
