module

public import Minimality.Type24MerC2C5

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.Mer

/-! ### (A) Two engine variants -/

/-- **Rim engine, explicit chord transversality.**  As `faceChordView_of_rimCert`, with `hca` replaced by
`hcr` (for a chord that is a diagonal of `T`, where no second facet contains it; then take `tn a = T`
in the certificate). -/
theorem faceChordView_of_rimCert_cr {k : ℕ} [NeZero k] (hk : 3 ≤ k) {x : Fin 7 → ℝ³}
    (F : S0xFac 9 s0x_S24 x) (T : Fin 9) (u : ℝ³) (r : ZMod k → Fin 7) (a : ZMod k)
    (tn tp sp : ZMod k → Fin 9) (hcert : RimCert T r a tn tp sp)
    (hnu : ⟪F.N T, u⟫ = 0)
    (hsg : ∀ i, i ≠ a → ⟪F.N (tn i), u⟫ < 0 ∧ 0 < ⟪F.N (tp i), u⟫)
    (hcr : cross u (x (r (a + 1)) - x (r a)) ≠ 0)
    (hmid : ∀ q ∈ s0x_S24 T, (∀ j, q ≠ r j) → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q = x (r a) + s • (x (r (a + 1)) - x (r a)) + δ • u)
    (hinj : Function.Injective fun i => ⟪x (r i), u⟫)
    (hz : UniOrSep (fun i => x (r i)) u)
    (hfar : ∃ w, r w ∉ s0x_S24 T ∧
      (∀ m, m ≠ w → r m ∉ s0x_S24 T → F.f T (x (r w)) < F.f T (x (r m))) ∧
      (⟪F.N T, cross (x (r (a + 1)) - x (r a)) (x (r w) - x (r a))⟫ ≠ 0 ∨
        ⟪x (r w) - x (r a), x (r (a + 1)) - x (r a)⟫ < 0 ∨
        ⟪x (r w) - x (r (a + 1)), x (r a) - x (r (a + 1))⟫ < 0)) :
    FaceChordView F T := by
  rcases hcert with ⟨hr_inj, h_ridge, h_chord, h_sp, h_off⟩
  have h_edge : ∀ i : ZMod k, ∃ σ : ℝ, σ ≠ 0 ∧
      ∀ y : Fin 7, y ≠ r i → y ≠ r (i + 1) → (y ∉ s0x_S24 T ∨ ∃ j, y = r j) →
        0 < σ * det3 (x (r (i + 1)) - x (r i)) (x y - x (r i)) u := by
    intro i
    by_cases hia : i = a
    · subst hia
      obtain ⟨σ, hσ_ne, hσ⟩ :=
        det3_sign_edgeOn F T (r i) (r (i + 1)) h_chord.1 h_chord.2.1 u hnu hcr
      refine ⟨σ, hσ_ne, fun y hy1 hy2 hyT => hσ y ?_⟩
      have := h_off i y hy1 hy2 hyT
      simpa using this
    · have hri := h_ridge i hia
      have hcri : cross u (x (r (i + 1)) - x (r i)) ≠ 0 :=
        cross_ne_zero_of_facet_sign F (tn i) (r i) (r (i + 1))
          hri.1 hri.2.1 (hsg i hia).1.ne (sp i) (h_sp i).1 (h_sp i).2
      obtain ⟨σ, hσ_ne, hσ⟩ :=
        det3_sign_ridge F (tn i) (tp i) (r i) (r (i + 1))
          ⟨hri.1, hri.2.2.1⟩ ⟨hri.2.1, hri.2.2.2⟩ u (hsg i hia) hcri
      refine ⟨σ, hσ_ne, fun y hy1 hy2 hyT => hσ y ?_⟩
      have := h_off i y hy1 hy2 hyT
      simpa [hia] using this
  choose σ hσ_ne hσ using h_edge
  have : Fact (1 < k) := ⟨by omega⟩
  have h1_ne : (1 : ZMod k) ≠ 0 := by
    intro h0
    have : (1 : ZMod k).val = (0 : ZMod k).val := congrArg ZMod.val h0
    rw [ZMod.val_one, ZMod.val_zero] at this
    exact one_ne_zero this
  have h2_ne : (2 : ZMod k) ≠ 0 := by
    intro h0
    have hval : ((2 : ℕ) : ZMod k).val = 0 := by simpa using congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hlink : ∀ i : ZMod k, 0 < σ i * σ (i + 1) := by
    intro i
    have hne20 : r (i + 2) ≠ r i := fun heq => h2_ne (by
      have := hr_inj heq
      linear_combination this)
    have hne21 : r (i + 2) ≠ r (i + 1) := fun heq => h1_ne (by
      have := hr_inj heq
      linear_combination this)
    have hne01 : r i ≠ r (i + 1) := fun heq => h1_ne (by
      have := hr_inj heq
      linear_combination -this)
    have hne02 : r i ≠ r (i + 2) := hne20.symm
    have h1 := hσ i (r (i + 2)) hne20 hne21 (Or.inr ⟨i + 2, rfl⟩)
    have h2 := hσ (i + 1) (r i) hne01
      (by rw [add_assoc, show (1 : ZMod k) + 1 = 2 by ring]; exact hne02) (Or.inr ⟨i, rfl⟩)
    have hcyc_tri : det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r i)) u =
        det3 (x (r (i + 2)) - x (r (i + 1))) (x (r i) - x (r (i + 1))) u := by
      simpa [add_assoc] using det3_cycle_triangle (x (r i)) (x (r (i + 1))) (x (r (i + 2))) u
    rw [hcyc_tri] at h1
    rw [show i + 1 + 1 = i + 2 by ring] at h2
    exact sign_prod h1 h2
  have hchain : ∀ n : ℕ, 0 < σ 0 * σ (n : ZMod k) := by
    intro n
    induction n with
    | zero => simpa using mul_self_pos.mpr (hσ_ne 0)
    | succ n ih =>
      rw [Nat.cast_succ]
      exact sign_transfer ih (hlink (n : ZMod k))
  have h0_all : ∀ i : ZMod k, 0 < σ 0 * σ i := fun i => by
    have := hchain i.val
    simpa [ZMod.natCast_zmod_val] using this
  obtain ⟨w, hwS, hwfar, hwoff⟩ := hfar
  refine ⟨u, k, inferInstance, r, a, w, σ 0, hnu, hk, h_chord.1, h_chord.2.1, hσ_ne 0,
    ?_, ?_, hmid, hinj, hz, hwS, hwfar, hwoff⟩
  · intro i j hji hji1
    have hne1 : r j ≠ r i := fun heq => hji (hr_inj heq)
    have hne2 : r j ≠ r (i + 1) := fun heq => hji1 (hr_inj heq)
    exact sign_transfer (h0_all i) (hσ i (r j) hne1 hne2 (Or.inr ⟨j, rfl⟩))
  · intro q hqS hqr i
    exact sign_transfer (h0_all i) (hσ i q (hqr i) (hqr (i + 1)) (Or.inl hqS))

/-! ### (B1) tie-ray identity (Carbon A56) -/

/-! ### (B2) chord middle by two facet signs (Carbon A56) -/

/-- **Chord middle by two facet signs.**  On the face circle of `T ∋ A, B, M`, with facets `FA ∋ A, M`,
`B ∉ FA` and `FB ∋ B, M`, `A ∉ FB`: `M` lies strictly over the chord `A B` iff `⟪N_FA,u⟫ ⟪N_FB,u⟫ > 0`. -/
theorem chord_middle_iff_facet_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (u : ℝ³)
    (T FA FB : Fin 9) (A B M : Fin 7) (hAT : A ∈ s0x_S24 T) (hBT : B ∈ s0x_S24 T) (hMT : M ∈ s0x_S24 T)
    (hAA : A ∈ s0x_S24 FA) (hMA : M ∈ s0x_S24 FA) (hBA : B ∉ s0x_S24 FA)
    (hBB : B ∈ s0x_S24 FB) (hMB : M ∈ s0x_S24 FB) (hAB : A ∉ s0x_S24 FB)
    (hnu : ⟪F.N T, u⟫ = 0) :
    (∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ x M = x A + s • (x B - x A) + δ • u) ↔
      0 < ⟪F.N FA, u⟫ * ⟪F.N FB, u⟫ := by
  constructor
  · rintro ⟨s, δ, hs, hs1, hδ, hx⟩
    have hMA_AB : x M - x A = s • (x B - x A) + δ • u := by rw [hx]; abel
    have hδu : δ • u = (1 - s) • (x M - x A) + s • (x M - x B) := by
      rw [show x M - x B = (x M - x A) - (x B - x A) by abel, hMA_AB]
      module
    have hFA_MA : ⟪F.N FA, x M - x A⟫ = 0 := by
      have := (F.hN FA (x M) (x A)).symm
      rwa [F.zero FA M hMA, F.zero FA A hAA, sub_self] at this
    have hFA_MB : ⟪F.N FA, x M - x B⟫ = - F.f FA (x B) := by
      have := (F.hN FA (x M) (x B)).symm
      rwa [F.zero FA M hMA, zero_sub] at this
    have hFB_MB : ⟪F.N FB, x M - x B⟫ = 0 := by
      have := (F.hN FB (x M) (x B)).symm
      rwa [F.zero FB M hMB, F.zero FB B hBB, sub_self] at this
    have hFB_MA : ⟪F.N FB, x M - x A⟫ = - F.f FB (x A) := by
      have := (F.hN FB (x M) (x A)).symm
      rwa [F.zero FB M hMB, zero_sub] at this
    have hFA_u : 0 < δ * ⟪F.N FA, u⟫ := by
      rw [← real_inner_smul_right, hδu, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hFA_MA, hFA_MB, mul_zero, zero_add]
      exact mul_pos hs (neg_pos.mpr (F.neg FA B hBA))
    have hFB_u : 0 < δ * ⟪F.N FB, u⟫ := by
      rw [← real_inner_smul_right, hδu, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hFB_MA, hFB_MB, mul_zero, add_zero]
      exact mul_pos (by linarith) (neg_pos.mpr (F.neg FB A hAB))
    have hmul : (δ * δ) * (⟪F.N FA, u⟫ * ⟪F.N FB, u⟫) = (δ * ⟪F.N FA, u⟫) * (δ * ⟪F.N FB, u⟫) := by ring
    have hpos : 0 < (δ * δ) * (⟪F.N FA, u⟫ * ⟪F.N FB, u⟫) := by
      rw [hmul]; exact mul_pos hFA_u hFB_u
    exact pos_of_mul_pos_right hpos (mul_self_nonneg δ)
  · intro h_signs
    have hFA_u_ne : ⟪F.N FA, u⟫ ≠ 0 := fun h0 => by rw [h0, zero_mul] at h_signs; exact lt_irrefl 0 h_signs
    have hFB_u_ne : ⟪F.N FB, u⟫ ≠ 0 := fun h0 => by rw [h0, mul_zero] at h_signs; exact lt_irrefl 0 h_signs
    have hu_ne : u ≠ 0 := fun h0 => by apply hFA_u_ne; rw [h0, inner_zero_right]
    have hu_pos : 0 < ⟪u, u⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    have hNT_ne : F.N T ≠ 0 := by
      have hne_univ : ∃ y : Fin 7, y ∉ s0x_S24 T := by
        fin_cases T <;> first | exact ⟨0, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨1, by decide⟩
      obtain ⟨y, hy⟩ := hne_univ
      intro h0
      have := (F.hN T (x y) (x A)).symm
      rw [h0, inner_zero_left, F.zero T A hAT, sub_zero] at this
      have hy_neg := F.neg T y hy
      linarith
    have hNT_pos : 0 < ⟪F.N T, F.N T⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hNT_ne)
    set L := cross (F.N T) u
    have hLL_eq : ⟪L, L⟫ = ⟪F.N T, F.N T⟫ * ⟪u, u⟫ := by
      have hlag : ⟪L, L⟫ = ⟪F.N T, F.N T⟫ * ⟪u, u⟫ - ⟪F.N T, u⟫ ^ 2 := by
        simp only [L, cross, PiLp.inner_apply, Fin.sum_univ_three]
        simp
        ring
      rw [hlag, hnu, sq, mul_zero, sub_zero]
    have hLL_pos : 0 < ⟪L, L⟫ := by rw [hLL_eq]; exact mul_pos hNT_pos hu_pos
    have hL_ne : L ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at hLL_pos; exact lt_irrefl 0 hLL_pos
    set e := x B - x A
    set d := x M - x A
    have hNT_e : ⟪F.N T, e⟫ = 0 := by
      have := (F.hN T (x B) (x A)).symm
      rwa [F.zero T B hBT, F.zero T A hAT, sub_self] at this
    have hNT_d : ⟪F.N T, d⟫ = 0 := by
      have := (F.hN T (x M) (x A)).symm
      rwa [F.zero T M hMT, F.zero T A hAT, sub_self] at this
    have h_basis : ∀ v : ℝ³, ⟪F.N T, v⟫ = 0 →
        v = (⟪v, u⟫ / ⟪u, u⟫) • u + (⟪v, L⟫ / ⟪L, L⟫) • L := by
      intro v hv
      set rem := v - ((⟪v, u⟫ / ⟪u, u⟫) • u + (⟪v, L⟫ / ⟪L, L⟫) • L)
      have hrem_NT : ⟪F.N T, rem⟫ = 0 := by
        dsimp [rem]
        rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hv, hnu, show ⟪F.N T, L⟫ = 0 from by rw [real_inner_comm]; exact inner_cross_left _ _,
          mul_zero, mul_zero, add_zero, sub_zero]
      have hrem_u : ⟪u, rem⟫ = 0 := by
        dsimp [rem]
        rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          show ⟪u, L⟫ = ⟪L, u⟫ from real_inner_comm _ _, show ⟪L, u⟫ = 0 from inner_cross_right _ _,
          mul_zero, add_zero, real_inner_comm u v, div_mul_cancel₀ _ hu_pos.ne', sub_self]
      have hrem_L : ⟪L, rem⟫ = 0 := by
        dsimp [rem]
        rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          show ⟪L, u⟫ = 0 from inner_cross_right _ _, mul_zero, zero_add,
          real_inner_comm L v, div_mul_cancel₀ _ hLL_pos.ne', sub_self]
      have hrem0 : rem = 0 := by
        by_contra hne
        have hNT_u_cr : cross (F.N T) u ≠ 0 := hL_ne
        have hcr : cross L rem = 0 := by
          refine cross_eq_zero_of_perp2 ?_ ?_ ?_ ?_ hNT_u_cr
          · exact inner_cross_left _ _
          · exact inner_cross_right _ _
          · rwa [real_inner_comm]
          · rwa [real_inner_comm]
        have hrem_smul : rem = (⟪rem, L⟫ / ⟪L, L⟫) • L := eq_smul_of_cross_eq_zero hL_ne hcr
        rw [real_inner_comm] at hrem_L
        rw [hrem_L, zero_div, zero_smul] at hrem_smul
        exact hne hrem_smul
      exact sub_eq_zero.mp hrem0
    have hd_decomp := h_basis d hNT_d
    have hed_NT : ⟪F.N T, e - d⟫ = 0 := by rw [inner_sub_right, hNT_e, hNT_d, sub_zero]
    have hed_decomp := h_basis (e - d) hed_NT
    set α1 := ⟪d, u⟫ / ⟪u, u⟫
    set β1 := ⟪d, L⟫ / ⟪L, L⟫
    set α2 := ⟪e - d, u⟫ / ⟪u, u⟫
    set β2 := ⟪e - d, L⟫ / ⟪L, L⟫
    have hFA_d : ⟪F.N FA, d⟫ = 0 := by
      have := (F.hN FA (x M) (x A)).symm
      rwa [F.zero FA M hMA, F.zero FA A hAA, sub_self] at this
    have hFB_ed : ⟪F.N FB, e - d⟫ = 0 := by
      have := (F.hN FB (x B) (x M)).symm
      rw [show x B - x M = e - d by dsimp [e, d]; abel, F.zero FB B hBB, F.zero FB M hMB, sub_self] at this
      exact this
    have hFA_e : ⟪F.N FA, e⟫ < 0 := by
      have := (F.hN FA (x B) (x A)).symm
      rw [F.zero FA A hAA, sub_zero] at this
      dsimp [e]; rw [this]; exact F.neg FA B hBA
    have hFB_e : 0 < ⟪F.N FB, e⟫ := by
      have := (F.hN FB (x B) (x A)).symm
      rw [F.zero FB B hBB, zero_sub] at this
      dsimp [e]; rw [this]; exact neg_pos.mpr (F.neg FB A hAB)
    have hFA_rel : α1 * ⟪F.N FA, u⟫ + β1 * ⟪F.N FA, L⟫ = 0 := by
      have := congrArg (fun v => ⟪F.N FA, v⟫) hd_decomp
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at this
      linarith
    have hFB_rel : α2 * ⟪F.N FB, u⟫ + β2 * ⟪F.N FB, L⟫ = 0 := by
      have := congrArg (fun v => ⟪F.N FB, v⟫) hed_decomp
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at this
      linarith
    have he_eq : e = (α1 + α2) • u + (β1 + β2) • L := by
      calc e = d + (e - d) := by abel
        _ = (α1 • u + β1 • L) + (α2 • u + β2 • L) := by rw [hed_decomp, hd_decomp]
        _ = (α1 + α2) • u + (β1 + β2) • L := by module
    have h_eq1 : β1 * ⟪F.N FA, e⟫ = -(α1 * β2 - β1 * α2) * ⟪F.N FA, u⟫ := by
      have h1 : ⟪F.N FA, e⟫ = (α1 + α2) * ⟪F.N FA, u⟫ + (β1 + β2) * ⟪F.N FA, L⟫ := by
        rw [he_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [h1]
      linear_combination (β1 + β2) * hFA_rel
    have h_eq2 : β2 * ⟪F.N FB, e⟫ = (α1 * β2 - β1 * α2) * ⟪F.N FB, u⟫ := by
      have h2 : ⟪F.N FB, e⟫ = (α1 + α2) * ⟪F.N FB, u⟫ + (β1 + β2) * ⟪F.N FB, L⟫ := by
        rw [he_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [h2]
      linear_combination (β1 + β2) * hFB_rel
    have hdet_ne : α1 * β2 - β1 * α2 ≠ 0 := by
      intro h0
      rw [h0, neg_zero, zero_mul] at h_eq1
      rcases mul_eq_zero.mp h_eq1 with hβ1 | hFA0
      · have hα1 : α1 = 0 := by
          rw [hβ1, zero_mul, add_zero] at hFA_rel
          exact (mul_eq_zero.mp hFA_rel).resolve_right hFA_u_ne
        have hd0 : d = 0 := by rw [hd_decomp, hα1, hβ1, zero_smul, zero_smul, add_zero]
        have hFB_d0 : ⟪F.N FB, d⟫ = 0 := by rw [hd0, inner_zero_right]
        have : ⟪F.N FB, e⟫ = 0 := by
          rw [show e = d + (e - d) by abel, inner_add_right, hFB_d0, hFB_ed, add_zero]
        linarith
      · exact hFA_e.ne hFA0
    have hβ12_pos : 0 < β1 * β2 := by
      have hmul_eq : (β1 * β2) * (⟪F.N FA, e⟫ * ⟪F.N FB, e⟫) =
          -(α1 * β2 - β1 * α2) ^ 2 * (⟪F.N FA, u⟫ * ⟪F.N FB, u⟫) := by
        linear_combination ⟪F.N FB, e⟫ * β2 * h_eq1 + (-(α1 * β2 - β1 * α2) * ⟪F.N FA, u⟫) * h_eq2
      have h_rhs_neg : -(α1 * β2 - β1 * α2) ^ 2 * (⟪F.N FA, u⟫ * ⟪F.N FB, u⟫) < 0 := by
        have hsq : 0 < (α1 * β2 - β1 * α2) ^ 2 := sq_pos_of_ne_zero hdet_ne
        nlinarith
      have h_fe_neg : ⟪F.N FA, e⟫ * ⟪F.N FB, e⟫ < 0 := mul_neg_of_neg_of_pos hFA_e hFB_e
      have h_lhs_neg : (β1 * β2) * (⟪F.N FA, e⟫ * ⟪F.N FB, e⟫) < 0 := by linarith
      exact pos_of_mul_neg_left h_lhs_neg h_fe_neg.le
    have hdL_edL_pos : 0 < ⟪d, L⟫ * ⟪e - d, L⟫ := by
      have h_mul : β1 * β2 = (⟪d, L⟫ * ⟪e - d, L⟫) / (⟪L, L⟫ * ⟪L, L⟫) := by
        dsimp [β1, β2]; ring
      rw [h_mul] at hβ12_pos
      have hL2 : 0 < ⟪L, L⟫ * ⟪L, L⟫ := mul_pos hLL_pos hLL_pos
      have hmul2 := mul_pos hβ12_pos hL2
      rwa [div_mul_cancel₀ _ hL2.ne'] at hmul2
    -- Solve `s = ⟪d, L⟫ / ⟪e, L⟫`
    have heL_split : ⟪e, L⟫ = ⟪d, L⟫ + ⟪e - d, L⟫ := by rw [← inner_add_left, add_sub_cancel]
    have hprod : 0 < ⟪d, L⟫ * (⟪e, L⟫ - ⟪d, L⟫) := by simpa [heL_split] using hdL_edL_pos
    have heL_ne : ⟪e, L⟫ ≠ 0 := by
      intro h0
      rw [h0, zero_sub, mul_neg] at hprod
      have : 0 ≤ ⟪d, L⟫ * ⟪d, L⟫ := mul_self_nonneg _
      linarith
    set s := ⟪d, L⟫ / ⟪e, L⟫
    have heL2_pos : 0 < ⟪e, L⟫ ^ 2 := sq_pos_of_ne_zero heL_ne
    have hs_prod : s * (1 - s) * ⟪e, L⟫ ^ 2 = ⟪d, L⟫ * (⟪e, L⟫ - ⟪d, L⟫) := by
      dsimp [s]; field_simp
    have hs01 : 0 < s * (1 - s) := pos_of_mul_pos_left (by linarith) heL2_pos.le
    have hs_pos : 0 < s := by
      by_contra hs_le
      push Not at hs_le
      by_cases h0 : s = 0
      · rw [h0, zero_mul] at hs01; exact lt_irrefl 0 hs01
      · have hs_neg : s < 0 := lt_of_le_of_ne hs_le h0
        have : s * (1 - s) < 0 := mul_neg_of_neg_of_pos hs_neg (by linarith)
        linarith
    have hs_lt : s < 1 := by
      by_contra h1_le
      push Not at h1_le
      have : s * (1 - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le (by linarith)
      linarith
    set D := d - s • e
    have hD_NT : ⟪F.N T, D⟫ = 0 := by
      dsimp [D]; rw [inner_sub_right, real_inner_smul_right, hNT_d, hNT_e, mul_zero, sub_zero]
    have hD_L : ⟪D, L⟫ = 0 := by
      dsimp [D, s]; rw [inner_sub_left, real_inner_smul_left]; field_simp; ring
    have hD_decomp := h_basis D hD_NT
    rw [hD_L, zero_div, zero_smul, add_zero] at hD_decomp
    set δ := ⟪D, u⟫ / ⟪u, u⟫
    have hδ_ne : δ ≠ 0 := by
      intro h0
      have hD0 : D = 0 := by rw [hD_decomp, h0, zero_smul]
      have hds : d = s • e := sub_eq_zero.mp hD0
      have : s * ⟪F.N FA, e⟫ = 0 := by
        rw [← real_inner_smul_right, ← hds, hFA_d]
      rcases mul_eq_zero.mp this with hs0 | hFA0
      · exact hs_pos.ne' hs0
      · exact hFA_e.ne hFA0
    refine ⟨s, δ, hs_pos, hs_lt, hδ_ne, ?_⟩
    have : x M = x A + d := by dsimp [d]; abel
    rw [this, show d = s • e + D by dsimp [D]; abel, hD_decomp]
    dsimp [e]; abel

/-- The chord is transversal to `u` when the two facet signs agree (used for the diagonal chord of C10). -/
theorem cross_ne_zero_of_facet_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (u : ℝ³)
    (FA FB : Fin 9) (A B : Fin 7) (hAA : A ∈ s0x_S24 FA) (hBA : B ∉ s0x_S24 FA)
    (hBB : B ∈ s0x_S24 FB) (hAB : A ∉ s0x_S24 FB) (h : 0 < ⟪F.N FA, u⟫ * ⟪F.N FB, u⟫) :
    cross u (x B - x A) ≠ 0 := by
  intro hcr
  have he : x B - x A ≠ 0 := by
    intro h0
    have h1 := F.zero FA A hAA
    have h2 := F.neg FA B hBA
    have heq : x B = x A := sub_eq_zero.mp h0
    rw [heq, h1] at h2
    exact lt_irrefl 0 h2
  have hcr' : cross (x B - x A) u = 0 := by
    rw [show cross (x B - x A) u = - cross u (x B - x A) by
      ext j; fin_cases j <;> simp [cross] <;> ring, hcr, neg_zero]
  set k := ⟪u, x B - x A⟫ / ⟪x B - x A, x B - x A⟫
  have hk : u = k • (x B - x A) := eq_smul_of_cross_eq_zero he hcr'
  have hFA : ⟪F.N FA, u⟫ = k * F.f FA (x B) := by
    rw [hk, real_inner_smul_right]
    have := (F.hN FA (x B) (x A)).symm
    rw [F.zero FA A hAA, sub_zero] at this
    rw [this]
  have hFB : ⟪F.N FB, u⟫ = k * (- F.f FB (x A)) := by
    rw [hk, real_inner_smul_right]
    have := (F.hN FB (x B) (x A)).symm
    rw [F.zero FB B hBB, zero_sub] at this
    rw [this]
  rw [hFA, hFB] at h
  have hprod : ⟪F.N FA, u⟫ * ⟪F.N FB, u⟫ = (k * k) * (F.f FA (x B) * (- F.f FB (x A))) := by
    rw [hFA, hFB]; ring
  have hneg : F.f FA (x B) * (- F.f FB (x A)) < 0 :=
    mul_neg_of_neg_of_pos (F.neg FA B hBA) (neg_pos.mpr (F.neg FB A hAB))
  have hle : (k * k) * (F.f FA (x B) * (- F.f FB (x A))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg k) hneg.le
  linarith

/-! ### Type II views (C9, C10): the view is on the face circle -/

/-! ### Per-case statements, base cases proved from the engines -/

end Minimality.T24.Mer
