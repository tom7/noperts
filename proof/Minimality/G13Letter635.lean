module

public import Minimality.G13Mix

@[expose] public section

/-!
# G13Letter635: reduction of the G13 letter `LCRows F 6 3 5 2` to its rim-case facts

(Carbon A400, hand; every identity below is Lean-checked.)  View `m = footVec (x 3) (x 5) (x 2)`, `lam = footLam ..`.
* `innerFoot635`: `<N_t, m> = (1-lam) (f_t x3 - f_t x2) + lam (f_t x5 - f_t x2)`.
* `n3_pos`: `N6.m = 0`, `N3.m > 0` always; `N2.m < 0 <=> lam < 1`; `N7.m < 0 <=> lam > 0`; `N0.m, N5.m < 0` for `0 <= lam <= 1`.
* `lcRows_of_cyc`: generic closer (any triangular facet `f = {a,b,d}`, any facet `g` through `a,b` not `d`):
  `LCRows F f a b d` from an `S0xCycUD` rim and `IsCyclicUnimodal` heights.
* `lcRows635_R1 .. lcRows635_R5`: the five strict rims, facts = `0 < lam < 1`, signs of N1, N4, N8 at `m`, heights.
* `Res635`, `lcRows635_of_res`, and the letter Props from the residue Props.
-/

namespace Minimality.G13Letter635

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails5 Minimality.ChainTails6
  Minimality.ChainTails7 Minimality.ChainTails8 Minimality.ChainTails9 Minimality.ChainTails13
  Minimality.G13Assembly2 Minimality.G13Corner3Proof Minimality.G13Corner7Proof
  Minimality.G13Corner8Proof Minimality.G13Corner9Proof Minimality.MirrorSym Minimality.T24.Kenobi
  Minimality.G13Mix

private theorem det3_perp_identity' (e nU nD v1 v2 : ℝ³)
    (hU : ⟪nU, e⟫ = 0) (hD : ⟪nD, e⟫ = 0) :
    ⟪e, e⟫ * (⟪nU, v1⟫ * ⟪nD, v2⟫ - ⟪nD, v1⟫ * ⟪nU, v2⟫) =
      det3 e nU nD * det3 e v1 v2 := by
  simp only [det3_expand, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three] at hU hD ⊢
  linear_combination
    ((e.ofLp 0 * v2.ofLp 0 + e.ofLp 1 * v2.ofLp 1 + e.ofLp 2 * v2.ofLp 2) *
      (nU.ofLp 0 * v1.ofLp 0 + nU.ofLp 1 * v1.ofLp 1 + nU.ofLp 2 * v1.ofLp 2) -
     (e.ofLp 0 * v1.ofLp 0 + e.ofLp 1 * v1.ofLp 1 + e.ofLp 2 * v1.ofLp 2) *
      (nU.ofLp 0 * v2.ofLp 0 + nU.ofLp 1 * v2.ofLp 1 + nU.ofLp 2 * v2.ofLp 2)) * hD -
    ((e.ofLp 0 * v2.ofLp 0 + e.ofLp 1 * v2.ofLp 1 + e.ofLp 2 * v2.ofLp 2) *
      (nD.ofLp 0 * v1.ofLp 0 + nD.ofLp 1 * v1.ofLp 1 + nD.ofLp 2 * v1.ofLp 2) -
     (e.ofLp 0 * v1.ofLp 0 + e.ofLp 1 * v1.ofLp 1 + e.ofLp 2 * v1.ofLp 2) *
      (nD.ofLp 0 * v2.ofLp 0 + nD.ofLp 1 * v2.ofLp 1 + nD.ofLp 2 * v2.ofLp 2)) * hU

private theorem mul_pos_of_sq_mul_pos {a b : ℝ} (h : 0 < a ^ 2 * b) : 0 < b := by
  by_contra hle; push Not at hle
  have : a ^ 2 * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hle
  linarith

/-- Two vertices over a silhouette edge (up facet `nU`, down facet `nD`, both containing `e`) see
`e` on the same side of the view `m`. -/
private theorem det3_same_sign (e nU nD m v1 v2 : ℝ³) (he : e ≠ 0)
    (hUe : ⟪nU, e⟫ = 0) (hDe : ⟪nD, e⟫ = 0) (hU : 0 < ⟪nU, m⟫) (hD : ⟪nD, m⟫ < 0)
    (h1 : ⟪nU, v1⟫ ≤ 0 ∧ ⟪nD, v1⟫ ≤ 0) (h1' : ⟪nU, v1⟫ < 0 ∨ ⟪nD, v1⟫ < 0)
    (h2 : ⟪nU, v2⟫ ≤ 0 ∧ ⟪nD, v2⟫ ≤ 0) (h2' : ⟪nU, v2⟫ < 0 ∨ ⟪nD, v2⟫ < 0) :
    0 < det3 e v1 m * det3 e v2 m := by
  have hA : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr he
  have key : ∀ v : ℝ³, (⟪nU, v⟫ ≤ 0 ∧ ⟪nD, v⟫ ≤ 0) → (⟪nU, v⟫ < 0 ∨ ⟪nD, v⟫ < 0) →
      0 < det3 e nU nD * det3 e v m := by
    intro v hv hv'
    rw [← det3_perp_identity' e nU nD v m hUe hDe]
    refine mul_pos hA ?_
    rcases hv' with h | h
    · have ha := mul_pos_of_neg_of_neg h hD
      have hb := mul_nonpos_of_nonpos_of_nonneg hv.2 hU.le
      linarith
    · have ha := mul_nonneg_of_nonpos_of_nonpos hv.1 hD.le
      have hb := mul_neg_of_neg_of_pos h hU
      linarith
  have p1 := key v1 h1 h1'
  have p2 := key v2 h2 h2'
  have hsq : (det3 e nU nD) ^ 2 * (det3 e v1 m * det3 e v2 m) > 0 := by
    have : (det3 e nU nD) ^ 2 * (det3 e v1 m * det3 e v2 m) =
        (det3 e nU nD * det3 e v1 m) * (det3 e nU nD * det3 e v2 m) := by ring
    rw [this]; exact mul_pos p1 p2
  exact mul_pos_of_sq_mul_pos hsq

/-- **Generic level-chord closer** for a triangular facet `f = {a, b, d}`: any rim `r` (starting `a, b`,
avoiding `d`, injective) that is an `S0xCycUD` silhouette for the signs of `<N_t, m>` and whose heights
(without `r 0`) are cyclically unimodal gives `LCRows F f a b d`. `g` is any facet through `a, b`
not through `d` (it gives `m ≠ 0`). -/
theorem lcRows_of_cyc {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f g : Fin 9} {a b d : Fin 7}
    (hfac : s0x_S24 f = {a, b, d}) (hab : a ≠ b)
    (hga : a ∈ s0x_S24 g) (hgb : b ∈ s0x_S24 g) (hgd : d ∉ s0x_S24 g)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {r : ZMod (N + 1) → Fin 7} (hr : Function.Injective r)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 r U Dn)
    (hr0 : r 0 = a) (hr1 : r 1 = b) (hr_nod : ∀ i, r i ≠ d)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, footVec (x a) (x b) (x d)⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ f → ⟪F.N t, footVec (x a) (x b) (x d)⟫ < 0)
    (hUni : IsCyclicUnimodal (skipAt (fun i => ⟪x (r i), footVec (x a) (x b) (x d)⟫) 0)) :
    LCRows F f a b d := by
  have : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  have hx := Minimality.H24.SAT.inj_of_fac F
  have haf : a ∈ s0x_S24 f := by rw [hfac]; simp
  have hbf : b ∈ s0x_S24 f := by rw [hfac]; simp
  have hdf : d ∈ s0x_S24 f := by rw [hfac]; simp
  set m := footVec (x a) (x b) (x d) with hm
  have hxab : x a ≠ x b := fun h => hab (hx h)
  have hperp : ⟪F.N f, m⟫ = 0 :=
    footVec_perp (kfacet_perp F haf hdf) (kfacet_perp F hbf hdf)
  have hbaV : ⟪x b - x a, m⟫ = 0 := by
    have := footVec_tie (C := x d) hxab
    rw [← hm] at this; rw [inner_sub_left]; linarith
  have hgm : 0 < ⟪F.N g, m⟫ := by
    rw [hm, footVec_eq, inner_sub_right, real_inner_smul_right,
      kfacet_perp F hga hgb, mul_zero, sub_zero, F.inner_sub, F.zero g a hga]
    have := F.neg g d hgd; linarith
  have hVne : m ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hgm; exact lt_irrefl _ hgm
  have hD : 0 < ⟪m, m⟫ := real_inner_self_pos.mpr hVne
  have hadV : ⟪x a - x d, m⟫ = ⟪m, m⟫ := by
    have h1 : x a - x d = m + footLam (x a) (x b) (x d) • (x a - x b) := by
      rw [hm, footVec_eq]; abel
    have h05V : ⟪x a - x b, m⟫ = 0 := by
      rw [show x a - x b = -(x b - x a) from by abel, inner_neg_left, hbaV, neg_zero]
    rw [h1, inner_add_left, real_inner_smul_left, h05V, mul_zero, add_zero]
  have hdaV : ⟪x d - x a, m⟫ = -⟪m, m⟫ := by
    rw [show x d - x a = -(x a - x d) from by abel, inner_neg_left, hadV]
  have h10 : (1 : ZMod (N + 1)) ≠ 0 := by
    intro h
    have hd := congr_arg ZMod.val h
    have h1 : (1 : ZMod (N + 1)) = ((1 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hd
    omega
  have h20 : (2 : ZMod (N + 1)) ≠ 0 := by
    intro h; have hd := congr_arg ZMod.val h
    have h2 : (2 : ZMod (N + 1)) = ((2 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hd; omega
  have h21 : (2 : ZMod (N + 1)) ≠ 1 := by
    intro h
    have : (1 : ZMod (N + 1)) = 0 := by linear_combination h
    exact h10 this
  have hi0 : ∀ i : ZMod (N + 1), i ≠ 0 → ∀ t ∈ Dn, r i ∈ s0x_S24 t → r (i + 1) ∈ s0x_S24 t →
      t ≠ f := by
    intro i hi t _ hci hci1 ht; subst ht
    rw [hfac] at hci hci1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hci hci1
    rcases hci with h0 | h5 | h2
    · exact hi (hr (h0.trans hr0.symm))
    · have hi1 : i = 1 := hr (h5.trans hr1.symm)
      subst hi1
      have h12' : (1 : ZMod (N + 1)) + 1 = 2 := by ring
      rw [h12'] at hci1
      rcases hci1 with h0' | h5' | h2'
      · exact h20 (hr (h0'.trans hr0.symm))
      · exact h21 (hr (h5'.trans hr1.symm))
      · exact hr_nod 2 h2'
    · exact hr_nod i h2
  have hNf_ne : F.N f ≠ 0 := by
    obtain ⟨q, hq⟩ : ∃ q : Fin 7, q ∉ s0x_S24 f := by
      by_contra hh; push Not at hh
      have hsub : (Finset.univ : Finset (Fin 7)) ⊆ {a, b, d} := fun q _ => hfac ▸ hh q
      have h1 := Finset.card_le_card hsub
      have h2 : ({a, b, d} : Finset (Fin 7)).card ≤ 3 := Finset.card_le_three
      simp at h1; omega
    intro h0
    have hh : ⟪F.N f, x q - x a⟫ = 0 := by rw [h0, inner_zero_left]
    rw [F.inner_sub, F.zero f a haf, sub_zero] at hh
    exact absurd hh (F.neg f q hq).ne
  have hbaN : ⟪F.N f, x b - x a⟫ = 0 := by
    rw [F.inner_sub, F.zero f b hbf, F.zero f a haf, sub_self]
  have hbaN' : ⟪m, x b - x a⟫ = 0 := by rw [real_inner_comm]; exact hbaV
  have hdN : ⟪F.N f, x d - x a⟫ = 0 := by
    rw [F.inner_sub, F.zero f d hdf, F.zero f a haf, sub_self]
  have hmd : ⟪m, x d - x a⟫ = -⟪m, m⟫ := by rw [real_inner_comm]; exact hdaV
  have hbne : x b - x a ≠ 0 := sub_ne_zero.mpr hxab.symm
  have hs_ne : det3 (x b - x a) (x d - x a) (F.N f) ≠ 0 := by
    intro h0
    have h2 := det3_perp_identity' (x b - x a) (F.N f) m (x d - x a) (F.N f) hbaN hbaN'
    rw [h0, mul_zero, hdN, zero_mul, hmd, zero_sub, neg_mul, neg_neg] at h2
    have hpos : 0 < ⟪x b - x a, x b - x a⟫ * (⟪m, m⟫ * ⟪F.N f, F.N f⟫) :=
      mul_pos (real_inner_self_pos.mpr hbne) (mul_pos hD (real_inner_self_pos.mpr hNf_ne))
    linarith
  let s : ℝ := if 0 < det3 (x b - x a) (x d - x a) (F.N f) then 1 else -1
  have hs_pos : 0 < s * det3 (x b - x a) (x d - x a) (F.N f) := by
    by_cases h : 0 < det3 (x b - x a) (x d - x a) (F.N f)
    · simp [s, h]
    · simp [s, h]; exact lt_of_le_of_ne (not_lt.mp h) hs_ne
  have hr2_f : r 2 ∉ s0x_S24 f := by
    rw [hfac]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => h20 (hr (h.trans hr0.symm)), fun h => h21 (hr (h.trans hr1.symm)), hr_nod 2⟩
  have hNr2 : ⟪F.N f, x (r 2) - x a⟫ < 0 := by
    rw [F.inner_sub, F.zero f a haf, sub_zero]; exact F.neg f _ hr2_f
  have heq : det3 (x b - x a) (x (r 2) - x a) m =
      det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m := by
    rw [hr0, hr1]; simp only [det3_expand, PiLp.sub_apply]; ring
  have hid := det3_perp_identity' (x b - x a) (F.N f) m (x (r 2) - x a) m hbaN hbaN'
  rw [hperp, mul_zero, sub_zero] at hid
  have hlhs : ⟪x b - x a, x b - x a⟫ * (⟪F.N f, x (r 2) - x a⟫ * ⟪m, m⟫) < 0 :=
    mul_neg_of_pos_of_neg (real_inner_self_pos.mpr hbne) (mul_neg_of_neg_of_pos hNr2 hD)
  have hc20_det_ne : det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m ≠ 0 := by
    intro h0
    rw [← heq] at h0
    rw [h0, mul_zero] at hid
    linarith
  let σ : ℝ := if 0 < det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases h : 0 < det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m <;> simp [σ, h]
  have hσ_pos : 0 < σ * det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m := by
    by_cases h : 0 < det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m
    · simp [σ, h]
    · simp [σ, h]; exact lt_of_le_of_ne (not_lt.mp h) hc20_det_ne
  have edge : ∀ i : ZMod (N + 1), i ≠ 0 → ∀ q1 q2 : Fin 7, q1 ≠ r i → q1 ≠ r (i + 1) →
      q2 ≠ r i → q2 ≠ r (i + 1) →
      0 < det3 (x (r (i + 1)) - x (r i)) (x q1 - x (r i)) m *
        det3 (x (r (i + 1)) - x (r i)) (x q2 - x (r i)) m := by
    intro i hi q1 q2 q1a q1b q2a q2b
    have hci_ne : r (i + 1) ≠ r i := fun h => h10 (by have := hr h; linear_combination this)
    have he : x (r (i + 1)) - x (r i) ≠ 0 := sub_ne_zero.mpr (fun h => hci_ne (hx h))
    obtain ⟨tU, htU, tD, htD, hiU, hiD, hi1U, hi1D, hsep⟩ := hcyc i
    have hUe : ⟪F.N tU, x (r (i + 1)) - x (r i)⟫ = 0 := by
      rw [F.inner_sub, F.zero tU (r (i + 1)) hi1U, F.zero tU (r i) hiU, sub_self]
    have hDe : ⟪F.N tD, x (r (i + 1)) - x (r i)⟫ = 0 := by
      rw [F.inner_sub, F.zero tD (r (i + 1)) hi1D, F.zero tD (r i) hiD, sub_self]
    have hq_le : ∀ q : Fin 7, ⟪F.N tU, x q - x (r i)⟫ ≤ 0 ∧ ⟪F.N tD, x q - x (r i)⟫ ≤ 0 :=
      fun q => by
      constructor
      · rw [F.inner_sub, F.zero tU (r i) hiU, sub_zero]
        by_cases h : q ∈ s0x_S24 tU
        · rw [F.zero tU q h]
        · exact (F.neg tU q h).le
      · rw [F.inner_sub, F.zero tD (r i) hiD, sub_zero]
        by_cases h : q ∈ s0x_S24 tD
        · rw [F.zero tD q h]
        · exact (F.neg tD q h).le
    have hq_lt : ∀ q : Fin 7, q ≠ r i → q ≠ r (i + 1) →
        ⟪F.N tU, x q - x (r i)⟫ < 0 ∨ ⟪F.N tD, x q - x (r i)⟫ < 0 := fun q hqa hqb => by
      rcases hsep q hqa hqb with h | h
      · exact Or.inl (by rw [F.inner_sub, F.zero tU (r i) hiU, sub_zero]; exact F.neg tU q h)
      · exact Or.inr (by rw [F.inner_sub, F.zero tD (r i) hiD, sub_zero]; exact F.neg tD q h)
    exact det3_same_sign _ _ _ m _ _ he hUe hDe (hU tU htU)
      (hD_fac tD htD (hi0 i hi tD htD hiD hi1D)) (hq_le q1) (hq_lt q1 q1a q1b)
      (hq_le q2) (hq_lt q2 q2a q2b)
  refine ⟨N, inferInstance, r, σ, s, hN, hσ, hr0, hr1, ?_, ?_, ?_, hUni⟩
  · have hrhs : det3 (x b - x a) (F.N f) m * det3 (x b - x a) (x (r 2) - x a) m =
        -(det3 (F.N f) (x b - x a) m * det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m) := by
      rw [hr0, hr1]; simp only [det3_expand, PiLp.sub_apply]; ring
    have hsame_m : 0 < det3 (F.N f) (x b - x a) m *
        det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m := by
      have := hid; rw [hrhs] at this; linarith
    refine mul_pos_of_sq_mul_pos (a := det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m) ?_
    nlinarith [mul_pos hσ_pos hsame_m,
      show (σ * det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m) *
          (det3 (F.N f) (x b - x a) m * det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m) =
        (det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) m) ^ 2 *
          (σ * det3 (F.N f) (x b - x a) m) from by ring]
  · intro q hq hq0 hq5
    rw [hfac] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact absurd rfl hq0
    · exact absurd rfl hq5
    · exact hs_pos
  · have hstep : ∀ i : ZMod (N + 1), i ≠ 0 →
        0 < σ * det3 (x (r (i + 1)) - x (r i)) (x (r (i - 1)) - x (r i)) m →
        ∀ q : Fin 7, x q ≠ x (r i) → x q ≠ x (r (i + 1)) →
          0 < σ * det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) m := by
      intro i hi hbase q hq1 hq2
      have hqi : q ≠ r i := fun h => hq1 (by rw [h])
      have hqi1 : q ≠ r (i + 1) := fun h => hq2 (by rw [h])
      have him1 : r (i - 1) ≠ r i := fun h => h10 (by have := hr h; linear_combination -this)
      have him1' : r (i - 1) ≠ r (i + 1) :=
        fun h => h20 (by have := hr h; linear_combination -this)
      have hsame_m := edge i hi q (r (i - 1)) hqi hqi1 him1 him1'
      have hne0 : det3 (x (r (i + 1)) - x (r i)) (x (r (i - 1)) - x (r i)) m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hbase; exact lt_irrefl _ hbase
      refine mul_pos_of_sq_mul_pos
        (a := det3 (x (r (i + 1)) - x (r i)) (x (r (i - 1)) - x (r i)) m) ?_
      nlinarith [mul_pos hbase hsame_m,
        show (σ * det3 (x (r (i + 1)) - x (r i)) (x (r (i - 1)) - x (r i)) m) *
            (det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) m *
              det3 (x (r (i + 1)) - x (r i)) (x (r (i - 1)) - x (r i)) m) =
          (det3 (x (r (i + 1)) - x (r i)) (x (r (i - 1)) - x (r i)) m) ^ 2 *
            (σ * det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) m) from by ring]
    have hnat : ∀ n : ℕ, 1 ≤ n → n ≤ N →
        0 < σ * det3 (x (r ((n : ZMod (N + 1)) + 1)) - x (r (n : ZMod (N + 1))))
          (x (r ((n : ZMod (N + 1)) - 1)) - x (r (n : ZMod (N + 1)))) m := by
      intro n hn1 hnN
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hn1 with hk | hk
        · have hk0 : k = 0 := by omega
          subst hk0
          have h1c : ((0 + 1 : ℕ) : ZMod (N + 1)) = 1 := by simp
          rw [h1c, show (1 : ZMod (N + 1)) + 1 = 2 from by ring,
            show (1 : ZMod (N + 1)) - 1 = 0 from by ring]
          exact hσ_pos
        · have hk1 : 1 ≤ k := by omega
          have hkN : k ≤ N := by omega
          have ihk := ih hk1 hkN
          have hk_ne : (k : ZMod (N + 1)) ≠ 0 := by
            intro h0; have := congrArg ZMod.val h0
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this; omega
          have hk2_ne_k : x (r ((k : ZMod (N + 1)) + 2)) ≠ x (r (k : ZMod (N + 1))) := by
            intro h; apply h20; have := hr (hx h); linear_combination this
          have hk2_ne_k1 : x (r ((k : ZMod (N + 1)) + 2)) ≠ x (r ((k : ZMod (N + 1)) + 1)) := by
            intro h; apply h10; have := hr (hx h); linear_combination this
          have hnxt := hstep (k : ZMod (N + 1)) hk_ne ihk (r ((k : ZMod (N + 1)) + 2))
            hk2_ne_k hk2_ne_k1
          have heq_det : det3 (x (r ((k : ZMod (N + 1)) + 1)) - x (r (k : ZMod (N + 1))))
              (x (r ((k : ZMod (N + 1)) + 2)) - x (r (k : ZMod (N + 1)))) m =
              det3 (x (r (((k + 1 : ℕ) : ZMod (N + 1)) + 1)) - x (r ((k + 1 : ℕ) : ZMod (N + 1))))
                (x (r (((k + 1 : ℕ) : ZMod (N + 1)) - 1)) - x (r ((k + 1 : ℕ) : ZMod (N + 1)))) m := by
            simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
            rw [show (k : ZMod (N + 1)) + 1 + 1 = (k : ZMod (N + 1)) + 2 from by ring]
            simp only [det3_expand, PiLp.sub_apply]; ring
          rwa [← heq_det]
    intro i hi q hq1 hq2
    have hval1 : 1 ≤ i.val := by
      by_contra h; have h0 : i.val = 0 := by omega
      exact hi (by rw [← ZMod.natCast_zmod_val i, h0, Nat.cast_zero])
    have hvalN : i.val ≤ N := Nat.le_of_lt_succ (ZMod.val_lt i)
    have hbase := hnat i.val hval1 hvalN
    rw [ZMod.natCast_zmod_val] at hbase
    exact hstep i hi hbase q hq1 hq2

/-! ### The view `m = footVec (x 3) (x 5) (x 2)`: identities and automatic facings -/

/-- Master identity (A400 `ID-NT-U635`): `<N_t, m> = (1-lam)(f_t x3 - f_t x2) + lam (f_t x5 - f_t x2)`. -/
theorem innerFoot635 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, footVec (x 3) (x 5) (x 2)⟫ =
      (1 - footLam (x 3) (x 5) (x 2)) * (F.f t (x 3) - F.f t (x 2)) +
        footLam (x 3) (x 5) (x 2) * (F.f t (x 5) - F.f t (x 2)) := by
  unfold footVec
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

/-- A400 sec. 1.1/1.2: the six facings fixed by `0 < lam < 1`.  (`N6.m = 0`, `N3.m > 0` need no
condition on `lam`; `N2.m < 0 <-> lam < 1`; `N7.m < 0 <-> lam > 0`.) -/
theorem facings635 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 3) (x 5) (x 2)) (h1 : footLam (x 3) (x 5) (x 2) < 1) :
    ⟪F.N 6, footVec (x 3) (x 5) (x 2)⟫ = 0 ∧ 0 < ⟪F.N 3, footVec (x 3) (x 5) (x 2)⟫ ∧
    ⟪F.N 0, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧ ⟪F.N 2, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧
    ⟪F.N 5, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧ ⟪F.N 7, footVec (x 3) (x 5) (x 2)⟫ < 0 := by
  set l := footLam (x 3) (x 5) (x 2) with hl
  have a1 : 0 < 1 - l := by linarith
  refine ⟨footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [innerFoot635, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]
    have := F.neg 3 2 (by decide); nlinarith
  · rw [innerFoot635, F.zero 0 2 (by decide)]
    have := F.neg 0 3 (by decide); have := F.neg 0 5 (by decide)
    nlinarith [mul_pos a1 (neg_pos.2 ‹F.f 0 (x 3) < 0›), mul_pos h0 (neg_pos.2 ‹F.f 0 (x 5) < 0›)]
  · rw [innerFoot635, F.zero 2 2 (by decide), F.zero 2 5 (by decide)]
    have := F.neg 2 3 (by decide); nlinarith [mul_pos a1 (neg_pos.2 this)]
  · rw [innerFoot635, F.zero 5 2 (by decide)]
    have := F.neg 5 3 (by decide); have := F.neg 5 5 (by decide)
    nlinarith [mul_pos a1 (neg_pos.2 ‹F.f 5 (x 3) < 0›), mul_pos h0 (neg_pos.2 ‹F.f 5 (x 5) < 0›)]
  · rw [innerFoot635, F.zero 7 2 (by decide), F.zero 7 3 (by decide)]
    have := F.neg 7 5 (by decide); nlinarith [mul_pos h0 (neg_pos.2 this)]

/-! ### The five strict rims -/

def rim635_1 : ZMod 4 → Fin 7 := ![3, 5, 0, 6]
def rim635_2 : ZMod 5 → Fin 7 := ![3, 5, 0, 1, 6]
def rim635_3 : ZMod 5 → Fin 7 := ![3, 5, 0, 4, 6]
def rim635_4 : ZMod 5 → Fin 7 := ![3, 5, 0, 6, 4]
def rim635_5 : ZMod 6 → Fin 7 := ![3, 5, 0, 1, 6, 4]

theorem inj635_1 : Function.Injective rim635_1 := by decide
theorem inj635_2 : Function.Injective rim635_2 := by decide
theorem inj635_3 : Function.Injective rim635_3 := by decide
theorem inj635_4 : Function.Injective rim635_4 := by decide
theorem inj635_5 : Function.Injective rim635_5 := by decide

theorem cyc635_1 : S0xCycUD s0x_S24 rim635_1 {3, 4, 8} {0, 1, 2, 5, 6, 7} := by decide
theorem cyc635_2 : S0xCycUD s0x_S24 rim635_2 {1, 3, 4, 8} {0, 2, 5, 6, 7} := by decide
theorem cyc635_3 : S0xCycUD s0x_S24 rim635_3 {3, 8} {0, 1, 2, 4, 5, 6, 7} := by decide
theorem cyc635_4 : S0xCycUD s0x_S24 rim635_4 {3, 4} {0, 1, 2, 5, 6, 7, 8} := by decide
theorem cyc635_5 : S0xCycUD s0x_S24 rim635_5 {1, 3, 4} {0, 2, 5, 6, 7, 8} := by decide

/-- Generic assembly of `LCRows F 6 3 5 2` from a rim. -/
theorem lcRows635_of_rim {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {r : ZMod (N + 1) → Fin 7} (hr : Function.Injective r) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD s0x_S24 r U Dn) (hr0 : r 0 = 3) (hr1 : r 1 = 5) (hnod : ∀ i, r i ≠ 2)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, footVec (x 3) (x 5) (x 2)⟫)
    (hD : ∀ t ∈ Dn, t ≠ 6 → ⟪F.N t, footVec (x 3) (x 5) (x 2)⟫ < 0)
    (hUni : IsCyclicUnimodal (skipAt (fun i => ⟪x (r i), footVec (x 3) (x 5) (x 2)⟫) 0)) :
    LCRows F 6 3 5 2 :=
  lcRows_of_cyc F (f := 6) (g := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hr hcyc hr0 hr1 hnod hU hD hUni

/-- Rim rim635_1 `3-5-0-6` (N1.u > 0, N4.u < 0, N8.u < 0): only distinct heights of `5, 0, 6`. -/
theorem lcRows635_R1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 3) (x 5) (x 2)) (h1 : footLam (x 3) (x 5) (x 2) < 1)
    (n1 : ⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ < 0) (n4 : 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫)
    (n8 : 0 < ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫)
    (hdist : Function.Injective
      (skipAt (m := 3) (fun i => ⟪x (rim635_1 i), footVec (x 3) (x 5) (x 2)⟫) 0)) :
    LCRows F 6 3 5 2 := by
  obtain ⟨n6, n3, n0, n2, n5, n7⟩ := facings635 F h0 h1
  refine lcRows635_of_rim (N := 3) F (by norm_num) inj635_1 cyc635_1 (by decide) (by decide)
    (by decide) ?_ ?_ (isCyclicUnimodal_three _ hdist)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro t ht h6; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact absurd rfl h6

/-- Rim rim635_2 `3-5-0-1-6` (N1.u < 0, N4.u < 0, N8.u < 0). -/
theorem lcRows635_R2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 3) (x 5) (x 2)) (h1 : footLam (x 3) (x 5) (x 2) < 1)
    (n1 : 0 < ⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫) (n4 : 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫)
    (n8 : 0 < ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫)
    (hU : IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_2 i), footVec (x 3) (x 5) (x 2)⟫) 0)) :
    LCRows F 6 3 5 2 := by
  obtain ⟨n6, n3, n0, n2, n5, n7⟩ := facings635 F h0 h1
  refine lcRows635_of_rim (N := 4) F (by norm_num) inj635_2 cyc635_2 (by decide) (by decide)
    (by decide) ?_ ?_ hU
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro t ht h6; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact absurd rfl h6

/-- Rim rim635_3 `3-5-0-4-6` (N1.u > 0, N4.u > 0, N8.u < 0): the case of 105 of the 118 sampled sides. -/
theorem lcRows635_R3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 3) (x 5) (x 2)) (h1 : footLam (x 3) (x 5) (x 2) < 1)
    (n1 : ⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ < 0) (n4 : ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫ < 0)
    (n8 : 0 < ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫)
    (hU : IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_3 i), footVec (x 3) (x 5) (x 2)⟫) 0)) :
    LCRows F 6 3 5 2 := by
  obtain ⟨n6, n3, n0, n2, n5, n7⟩ := facings635 F h0 h1
  refine lcRows635_of_rim (N := 4) F (by norm_num) inj635_3 cyc635_3 (by decide) (by decide)
    (by decide) ?_ ?_ hU
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · intro t ht h6; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact absurd rfl h6

/-- Rim rim635_4 `3-5-0-6-4` (N1.u > 0, N4.u < 0, N8.u > 0). -/
theorem lcRows635_R4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 3) (x 5) (x 2)) (h1 : footLam (x 3) (x 5) (x 2) < 1)
    (n1 : ⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ < 0) (n4 : 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫)
    (n8 : ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ < 0)
    (hU : IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_4 i), footVec (x 3) (x 5) (x 2)⟫) 0)) :
    LCRows F 6 3 5 2 := by
  obtain ⟨n6, n3, n0, n2, n5, n7⟩ := facings635 F h0 h1
  refine lcRows635_of_rim (N := 4) F (by norm_num) inj635_4 cyc635_4 (by decide) (by decide)
    (by decide) ?_ ?_ hU
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · intro t ht h6; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact absurd rfl h6

/-- Rim rim635_5 `3-5-0-1-6-4` (N1.u < 0, N4.u < 0, N8.u > 0). -/
theorem lcRows635_R5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 3) (x 5) (x 2)) (h1 : footLam (x 3) (x 5) (x 2) < 1)
    (n1 : 0 < ⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫) (n4 : 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫)
    (n8 : ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ < 0)
    (hU : IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_5 i), footVec (x 3) (x 5) (x 2)⟫) 0)) :
    LCRows F 6 3 5 2 := by
  obtain ⟨n6, n3, n0, n2, n5, n7⟩ := facings635 F h0 h1
  refine lcRows635_of_rim (N := 5) F (by norm_num) inj635_5 cyc635_5 (by decide) (by decide)
    (by decide) ?_ ?_ hU
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro t ht h6; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact absurd rfl h6

/-! ### The residue Props -/

/-- **Residue (one side).**  `0 < lam < 1` and the facts of one of the five strict rims (signs are of
`<N_t, m>`, `m = footVec (x 3) (x 5) (x 2)`; `<N_t, m> < 0` means `N_t.u_635 > 0`). -/
def Res635 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 3) (x 5) (x 2) ∧ footLam (x 3) (x 5) (x 2) < 1 ∧
  ((⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧ 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫ ∧
      0 < ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ ∧ Function.Injective
      (skipAt (m := 3) (fun i => ⟪x (rim635_1 i), footVec (x 3) (x 5) (x 2)⟫) 0)) ∨
   (0 < ⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ ∧ 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫ ∧
      0 < ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ ∧
      IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_2 i), footVec (x 3) (x 5) (x 2)⟫) 0)) ∨
   (⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧ ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧
      0 < ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ ∧
      IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_3 i), footVec (x 3) (x 5) (x 2)⟫) 0)) ∨
   (⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧ 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫ ∧
      ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧
      IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_4 i), footVec (x 3) (x 5) (x 2)⟫) 0)) ∨
   (0 < ⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ ∧ 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫ ∧
      ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧
      IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_5 i), footVec (x 3) (x 5) (x 2)⟫) 0)))

theorem lcRows635_of_res {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : Res635 F) :
    LCRows F 6 3 5 2 := by
  obtain ⟨h0, h1, h⟩ := h
  rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact lcRows635_R1 F h0 h1 a b c d
  · exact lcRows635_R2 F h0 h1 a b c d
  · exact lcRows635_R3 F h0 h1 a b c d
  · exact lcRows635_R4 F h0 h1 a b c d
  · exact lcRows635_R5 F h0 h1 a b c d

theorem letterEither_of_res {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (h : Res635 F ∨ Res635 (sym24 F)) : LetterEither F 6 3 5 2 :=
  h.imp lcRows635_of_res lcRows635_of_res

/-- **Open residue Prop (mixed corner)**: the letter Prop's conclusion replaced by `Res635` at `x` or
at the mirror. -/
def G13MixL_res : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → B1LCorner8 x F →
    BoxR1a x F → Res635 F ∨ Res635 (sym24 F)

/-- **Open residue Prop (tie-tie corner, left disjunct).** -/
def G13TieTie_res : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → BoxR1b x F → B1LCorner8 x F → B1LCorner8 (x ∘ pi24) (sym24 F) →
    ((H3_num x ≤ 0 ∨ H4_num x ≤ 0) ∧ LC012Tie x F) → Res635 F ∨ Res635 (sym24 F)

theorem g13MixL_letter_of_res (h : G13MixL_res) : G13MixL_letter 6 3 5 2 :=
  fun x F s t hh h1 h2 h3 h4 h5 => letterEither_of_res (h x F s t hh h1 h2 h3 h4 h5)

theorem g13TieTie_letter_of_res (h : G13TieTie_res) : G13TieTie_letter 6 3 5 2 :=
  fun x F s t hh h1 h2 h3 h4 h5 => letterEither_of_res (h x F s t hh h1 h2 h3 h4 h5)

/-- Both corner Props from the two residue Props (using the letter `f6 a3 b5 c2` for both). -/
theorem g13_corners_of_res (hM : G13MixL_res) (hT : G13TieTie_res) :
    G13MixL_open9 ∧ G13MixR_open9 ∧ G13TieTie_open9 :=
  g13_corners_of_letters (f := 6) (a := 3) (b := 5) (c := 2) (f' := 6) (a' := 3) (b' := 5)
    (c' := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (g13MixL_letter_of_res hM) (g13TieTie_letter_of_res hT)

end Minimality.G13Letter635
