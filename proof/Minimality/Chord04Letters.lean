module

public import Minimality.LongestEdge
public import Minimality.G11bT3Small
public import Minimality.G12CellLetters
public import Minimality.OffBandT2Signs

@[expose] public section

/-!
# Chord04Letters: closers for the two chord 0-4 letters of A430 (Case 1: f3(0,4,3), Case 2: f4(0,4,6))

Views `m = footVec (x 0) (x 4) (x c)` (foot minus apex; Carbon's `m` is `-m`, so every Carbon sign AND every
Carbon depth order is flipped here).  Heights are `<x_i, m>`.
* Letter 1: facet 3 = {0,3,4,5} (QUAD), chord 0-4, apex 3, `m3 = t * m5` (quad decomposition).
* Letter 2: facet 4 = {0,4,6}, chord 0-4, apex 6.
`lcRows_of_cyc_q` generalizes `G13Letter635.lcRows_of_cyc` from triangular to arbitrary facets.
-/

namespace Minimality.Chord04Letters

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.RimCell
  Minimality.G11bT3Letter Minimality.G11bT3Small Minimality.G12CellLetters Minimality.G13Letter635
  Minimality.LongestEdge Minimality.OffBandT2Signs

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

/-- **Generic level-chord closer** for ANY facet `f` containing `a, b, d` (not only a triangle; generalizes
`G13Letter635.lcRows_of_cyc`): `hside` says every other vertex of `f` lies on the same side of the chord line `ab`
(inside `f`) as `d`; `hnof`: the rim leaves `f` after `a, b`.  Any rim `r` (starting `a, b`, injective) that is an `S0xCycUD` silhouette for the signs of `<N_t, m>` and whose heights
(without `r 0`) are cyclically unimodal gives `LCRows F f a b d`. `g` is any facet through `a, b`
not through `d` (it gives `m ≠ 0`). -/
theorem lcRows_of_cyc_q {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f g : Fin 9} {a b d : Fin 7}
    (haf : a ∈ s0x_S24 f) (hbf : b ∈ s0x_S24 f) (hdf : d ∈ s0x_S24 f) (hab : a ≠ b)
    (hoff : ∃ q : Fin 7, q ∉ s0x_S24 f)
    (hga : a ∈ s0x_S24 g) (hgb : b ∈ s0x_S24 g) (hgd : d ∉ s0x_S24 g)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {r : ZMod (N + 1) → Fin 7} (hr : Function.Injective r)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 r U Dn)
    (hr0 : r 0 = a) (hr1 : r 1 = b)
    (hnof : ∀ i : ZMod (N + 1), i ≠ 0 → i ≠ 1 → r i ∉ s0x_S24 f)
    (hside : ∀ q ∈ s0x_S24 f, q ≠ d → x q ≠ x a → x q ≠ x b →
      ∃ κ : ℝ, 0 < κ ∧
        det3 (x b - x a) (x q - x a) (F.N f) = κ * det3 (x b - x a) (x d - x a) (F.N f))
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, footVec (x a) (x b) (x d)⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ f → ⟪F.N t, footVec (x a) (x b) (x d)⟫ < 0)
    (hUni : IsCyclicUnimodal (skipAt (fun i => ⟪x (r i), footVec (x a) (x b) (x d)⟫) 0)) :
    LCRows F f a b d := by
  have : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  have hx := Minimality.H24.SAT.inj_of_fac F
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
    by_cases h1 : i = 1
    · subst h1
      have h12' : (1 : ZMod (N + 1)) + 1 = 2 := by ring
      rw [h12'] at hci1
      exact hnof 2 h20 h21 hci1
    · exact hnof i hi h1 hci
  have hNf_ne : F.N f ≠ 0 := by
    obtain ⟨q, hq⟩ := hoff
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
    exact hnof 2 h20 h21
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
    by_cases hqd : q = d
    · rw [hqd]; exact hs_pos
    · obtain ⟨κ, hκ, hk⟩ := hside q hq hqd hq0 hq5
      rw [hk, mul_left_comm]; exact mul_pos hκ hs_pos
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

/-! ### Quad decomposition: the apex-3 view is `t` times the apex-5 view -/

theorem det3_quad (e v n : ℝ³) (s t : ℝ) :
    det3 e (s • e + t • v) n = t * det3 e v n := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem x0_sub_x3 {x : Fin 7 → ℝ³} {s t : ℝ}
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 0 - x 3 = s • (x 0 - x 4) + t • (x 0 - x 5) := by
  have : x 3 = x 0 + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hq]; abel
  rw [this]; module

theorem footLam_x3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    footLam (x 0) (x 4) (x 3) = s + t * footLam (x 0) (x 4) (x 5) := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hD : ⟪x 0 - x 4, x 0 - x 4⟫ ≠ 0 :=
    (real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))).ne'
  unfold footLam
  rw [x0_sub_x3 hq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  field_simp

/-- **Quad decomposition**: `footVec x0 x4 x3 = t • footVec x0 x4 x5`. -/
theorem footVec_x3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    footVec (x 0) (x 4) (x 3) = t • footVec (x 0) (x 4) (x 5) := by
  rw [footVec_eq, footVec_eq, footLam_x3 F hq, x0_sub_x3 hq]; module

/-! ### Letter 1: facet 3 (quad 0345), chord 0-4, apex 3 -/

/-- Automatic signs (file sign, `0 < lam < 1`): `N3 = 0`, `N4 > 0`, `N6, N7, N8 < 0`. -/
theorem facings043 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 4) (x 3)) (h1 : footLam (x 0) (x 4) (x 3) < 1) :
    ⟪F.N 3, footVec (x 0) (x 4) (x 3)⟫ = 0 ∧ 0 < ⟪F.N 4, footVec (x 0) (x 4) (x 3)⟫ ∧
    ⟪F.N 6, footVec (x 0) (x 4) (x 3)⟫ < 0 ∧ ⟪F.N 7, footVec (x 0) (x 4) (x 3)⟫ < 0 ∧
    ⟪F.N 8, footVec (x 0) (x 4) (x 3)⟫ < 0 :=
  ⟨footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide)),
   inner_foot_pos F (by decide) (by decide) (by decide),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide))⟩

def rimA043 : ZMod 4 → Fin 7 := ![0, 4, 6, 1]
theorem injA043 : Function.Injective rimA043 := by decide
theorem cycA043 : S0xCycUD s0x_S24 rimA043 {4, 1} (Finset.univ \ {4, 1}) := by decide

/-- Residue of letter 1 (file sign): the 4-rim 0-4-6-1; `N1 > 0`, `N0, N2, N5 < 0`, and only DISTINCTNESS of the
heights of 4, 6, 1 (no height inequalities). -/
def Res043 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 1, footVec (x 0) (x 4) (x 3)⟫ ∧ ⟪F.N 0, footVec (x 0) (x 4) (x 3)⟫ < 0 ∧
  ⟪F.N 2, footVec (x 0) (x 4) (x 3)⟫ < 0 ∧ ⟪F.N 5, footVec (x 0) (x 4) (x 3)⟫ < 0 ∧
  ⟪x 4, footVec (x 0) (x 4) (x 3)⟫ ≠ ⟪x 6, footVec (x 0) (x 4) (x 3)⟫ ∧
  ⟪x 4, footVec (x 0) (x 4) (x 3)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 3)⟫ ∧
  ⟪x 6, footVec (x 0) (x 4) (x 3)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 3)⟫

/-- **Closer for letter 1** `f3(0,4,3)`: `0 < lam < 1`, the quad decomposition with `t > 0`, and `Res043`. -/
theorem lcRows_f3_043 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 0) (x 4) (x 3)) (h1 : footLam (x 0) (x 4) (x 3) < 1)
    (h : Res043 F) : LCRows F 3 0 4 3 := by
  obtain ⟨n1, n0, n2, n5, d1, d2, d3⟩ := h
  obtain ⟨-, n4, n6, n7, n8⟩ := facings043 F h0 h1
  refine lcRows_of_cyc_q F (g := 4) (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by norm_num) injA043 cycA043 (by decide) (by decide)
    ?_ ?_ ?_ ?_ ?_
  · have key : ∀ i : ZMod 4, i ≠ 0 → i ≠ 1 → rimA043 i ∉ s0x_S24 3 := by decide
    exact key
  · intro q hq' hqd hq0 hq4
    have key : ∀ q : Fin 7, q ∈ s0x_S24 3 → q ≠ 3 → q ≠ 0 → q ≠ 4 → q = 5 := by decide
    have hq5 : q = 5 := key q hq' hqd (fun h => hq0 (by rw [h])) (fun h => hq4 (by rw [h]))
    subst hq5
    refine ⟨1 / t, by positivity, ?_⟩
    have e : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hq
    rw [e, det3_quad]; field_simp
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact inner_foot_pos F (by decide) (by decide) (by decide)
    · exact n1
  · intro u hu hu3
    have key : ∀ t : Fin 9, t ∉ ({4, 1} : Finset (Fin 9)) → t ≠ 3 →
        t = 0 ∨ t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by decide
    have hu' : u ∉ ({4, 1} : Finset (Fin 9)) := by simpa using hu
    rcases key u hu' hu3 with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact uni3 _ d1 d2 d3

theorem rupert_f3_043 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 0) (x 4) (x 3)) (h1 : footLam (x 0) (x 4) (x 3) < 1)
    (h : Res043 F) : IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_f3_043 F ht hq h0 h1 h)

/-! ### Letter 2: facet 4 = {0,4,6}, chord 0-4, apex 6 -/

/-- Automatic signs (file sign, `0 < lam < 1`): `N4 = 0`, `N3 > 0`, `N1, N5, N7, N8 < 0`. -/
theorem facings046 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1) :
    ⟪F.N 4, footVec (x 0) (x 4) (x 6)⟫ = 0 ∧ 0 < ⟪F.N 3, footVec (x 0) (x 4) (x 6)⟫ ∧
    ⟪F.N 1, footVec (x 0) (x 4) (x 6)⟫ < 0 ∧ ⟪F.N 5, footVec (x 0) (x 4) (x 6)⟫ < 0 ∧
    ⟪F.N 7, footVec (x 0) (x 4) (x 6)⟫ < 0 ∧ ⟪F.N 8, footVec (x 0) (x 4) (x 6)⟫ < 0 :=
  ⟨footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide)),
   inner_foot_pos F (by decide) (by decide) (by decide),
   inner_foot_neg F h0 h1 (by decide) (Or.inr (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide))⟩

/-- Ties and the quad decomposition: `z4 = z0` and `z3 - z0 = t (z5 - z0)` at the view `footVec x0 x4 x6`. -/
theorem z3_sub_z0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (c : Fin 7) :
    ⟪x 3, footVec (x 0) (x 4) (x c)⟫ - ⟪x 0, footVec (x 0) (x 4) (x c)⟫ =
      t * (⟪x 5, footVec (x 0) (x 4) (x c)⟫ - ⟪x 0, footVec (x 0) (x 4) (x c)⟫) := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have tie := footVec_tie (C := x c) (hinj.ne (show (0 : Fin 7) ≠ 4 by decide))
  have := congrArg (fun v => ⟪v, footVec (x 0) (x 4) (x c)⟫) hq
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this
  rw [← tie] at this
  linarith

def rimA046 : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 1]
theorem injA046 : Function.Injective rimA046 := by decide
theorem cycA046 : S0xCycUD s0x_S24 rimA046 ({3} ∪ {0, 2, 6}) (Finset.univ \ ({3} ∪ {0, 2, 6})) := by decide

/-- **Closer for letter 2** `f4(0,4,6)` (file sign; Carbon's `N0,N2,N6 < 0` and `z5 < z0 < z1`, `z2 < z1` are
`N0,N2,N6 > 0` and `z1 < z0 < z5`, `z1 < z2` here).  Extra, not in A430: heights of 2 distinct from those of 3
and 0 (= 4). -/
theorem lcRows_f4_046 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1)
    (n0 : 0 < ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) (n2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (n6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (z10 : ⟪x 1, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (z05 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 5, footVec (x 0) (x 4) (x 6)⟫)
    (z12 : ⟪x 1, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (d20 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d23 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫) :
    LCRows F 4 0 4 6 := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have tie := footVec_tie (C := x 6) (hinj.ne (show (0 : Fin 7) ≠ 4 by decide))
  have z30 := z3_sub_z0 F hq 6
  have z03 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ := by
    nlinarith
  set m := footVec (x 0) (x 4) (x 6) with hm
  have hu : IsCyclicUnimodal (skipAt (fun i => ⟪x (rimA046 i), m⟫) 0) := by
    refine uni4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show ⟪x 4, m⟫ ≠ ⟪x 3, m⟫; rw [← tie]; exact z03.ne
    · show ⟪x 4, m⟫ ≠ ⟪x 2, m⟫; rw [← tie]; exact d20.symm
    · show ⟪x 4, m⟫ ≠ ⟪x 1, m⟫; rw [← tie]; exact z10.ne'
    · show ⟪x 3, m⟫ ≠ ⟪x 2, m⟫; exact d23.symm
    · show ⟪x 3, m⟫ ≠ ⟪x 1, m⟫; exact (z10.trans z03).ne'
    · show ⟪x 2, m⟫ ≠ ⟪x 1, m⟫; exact z12.ne'
    · left; show ⟪x 4, m⟫ < ⟪x 3, m⟫; rw [← tie]; exact z03
    · right; left; show ⟪x 1, m⟫ < ⟪x 4, m⟫; rw [← tie]; exact z10
  have key : CaseRes F 0 4 6 {3} {0, 2, 6} (N := 4) rimA046 := by
    refine ⟨{0, 2, 6}, by decide, cycA046, ?_, ?_, hu⟩
    · intro u hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with rfl | rfl | rfl <;> assumption
    · intro u hu' hn; exact absurd hu' hn
  exact lcRows_of_caseRes F (f := 4) (g := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    (AP := {3}) (AN := {1, 5, 7, 8}) (Fr := {0, 2, 6}) (by decide) (by decide) (by decide) h0 h1
    (by norm_num) injA046 (by decide) (by decide) (by decide) key

theorem rupert_f4_046 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1)
    (n0 : 0 < ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) (n2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (n6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (z10 : ⟪x 1, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (z05 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 5, footVec (x 0) (x 4) (x 6)⟫)
    (z12 : ⟪x 1, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (d20 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d23 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide)
    (lcRows_f4_046 F ht hq h0 h1 n0 n2 n6 z10 z05 z12 d20 d23)

/-! ### Wrappers under `CoreRestDomain` -/

theorem rupert_f3_043_of_core {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t)
    (h0 : 0 < footLam (x 0) (x 4) (x 3)) (h1 : footLam (x 0) (x 4) (x 3) < 1)
    (h : Res043 F) : IsRupert (univ.image x) := by
  obtain ⟨-, -, -, -, -, ht, hq, -⟩ := hCR
  exact rupert_f3_043 F ht hq h0 h1 h

end Minimality.Chord04Letters
