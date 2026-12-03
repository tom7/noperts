module

public import Minimality.Type24OffOB1K0TieWrap

/-!
# Type24OffOB1K0G1FC5

K0 G1 g = 1, P01 = 0 residue: the facet-5 (126) face chord FC5 on the view (x5 - x4) + e (x1 - x6), small e of sign -sign(A p - B q), rims (1, M, 3, R, 0) with six depth-separation cases; k0G1_T1_fc5 closes every point off the tie strata E = 0, c1 = 1, D = 0 with c1 > 1, two hoff polynomials with c1 < 1, and the coincidence z5 = z1.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc

namespace Minimality.T24.K0fc

/-! ### Filter lemmas: small-parameter choice -/

def k0fc5_ok (σ c0 c1 : ℝ) : Prop := 0 < c0 ∨ (c0 = 0 ∧ 0 < σ * c1)

def k0fc5_neok (c0 c1 : ℝ) : Prop := c0 ≠ 0 ∨ (c0 = 0 ∧ c1 ≠ 0)

theorem k0fc5_ok_pos {σ c0 c1 : ℝ} (h : 0 < c0) : k0fc5_ok σ c0 c1 := Or.inl h

theorem k0fc5_ok_zero {σ c0 c1 : ℝ} (h0 : c0 = 0) (h1 : 0 < σ * c1) : k0fc5_ok σ c0 c1 :=
  Or.inr ⟨h0, h1⟩

theorem k0fc5_ev_pos (σ c0 c1 : ℝ) (h : k0fc5_ok σ c0 c1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < c0 + c1 * (σ * t) := by
  obtain ⟨ε, hε, hp⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → 0 < c0 + c1 * (σ * t) := by
    rcases h with h | ⟨h0, h1⟩
    · refine ⟨c0 / (|c1 * σ| + 1), by positivity, fun t ht0 ht => ?_⟩
      have h3 : t * (|c1 * σ| + 1) < c0 := (lt_div_iff₀ (by positivity)).1 ht
      have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (c1 * σ)) ht0.le
      nlinarith [mul_nonneg (abs_nonneg (c1 * σ)) ht0.le]
    · exact ⟨1, one_pos, fun t ht0 _ => by rw [h0]; nlinarith [mul_pos h1 ht0]⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht using hp t ht.1 ht.2

theorem k0fc5_ev_all {ι : Type} [Finite ι] (σ : ℝ) (f0 f1 : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, k0fc5_ok σ (f0 i) (f1 i) → 0 < f0 i + f1 i * (σ * t) := by
  rw [Filter.eventually_all]; intro i
  by_cases h : k0fc5_ok σ (f0 i) (f1 i)
  · filter_upwards [k0fc5_ev_pos σ _ _ h] with t ht _ using ht
  · exact Filter.Eventually.of_forall fun t hh => absurd hh h

theorem k0fc5_ev_ne (σ c0 c1 : ℝ) (hσ : σ ≠ 0) (h : k0fc5_neok c0 c1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), c0 + c1 * (σ * t) ≠ 0 := by
  rcases h with h | ⟨h0, h1⟩
  · rcases lt_or_gt_of_ne h with h | h
    · filter_upwards [k0fc5_ev_pos σ (-c0) (-c1) (Or.inl (by linarith))] with t ht hh
      linarith
    · filter_upwards [k0fc5_ev_pos σ c0 c1 (Or.inl h)] with t ht hh
      linarith
  · have h2 : σ * c1 ≠ 0 := mul_ne_zero hσ h1
    rcases lt_or_gt_of_ne h2 with h | h
    · filter_upwards [k0fc5_ev_pos σ 0 (-c1) (Or.inr ⟨rfl, by linarith⟩)] with t ht hh
      rw [h0] at hh; linarith
    · filter_upwards [k0fc5_ev_pos σ 0 c1 (Or.inr ⟨rfl, h⟩)] with t ht hh
      rw [h0] at hh; linarith

theorem k0fc5_ev_ne_all {ι : Type} [Finite ι] (σ : ℝ) (hσ : σ ≠ 0) (f0 f1 : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, k0fc5_neok (f0 i) (f1 i) → f0 i + f1 i * (σ * t) ≠ 0 := by
  rw [Filter.eventually_all]; intro i
  by_cases h : k0fc5_neok (f0 i) (f1 i)
  · filter_upwards [k0fc5_ev_ne σ _ _ hσ h] with t ht _ using ht
  · exact Filter.Eventually.of_forall fun t hh => absurd hh h

/-! ### Definitions -/

def k0fc5_rim (M R : Fin 7) : ZMod 5 → Fin 7 := ![1, M, 3, R, 0]

theorem k0fc5_rim_inj {M R : Fin 7} (hM : M = 2 ∨ M = 6) (hR : R = 4 ∨ R = 5) :
    Function.Injective (k0fc5_rim M R) := by
  rcases hM with rfl | rfl <;> rcases hR with rfl | rfl <;> decide

def k0fc5_W0 (a1 b1 c1 p q mu : ℝ) (P Q R : Fin 7) : ℝ :=
  k0g1f_W (k0fc_cA a1 (mu * p) p) (k0fc_cB b1 (mu * q) q) (k0fc_cC c1 1) p q 0 P Q R

def k0fc5_W1 (a1 b1 c1 p q mu : ℝ) (P Q R : Fin 7) : ℝ :=
  k0g1f_W (k0fc_cA a1 (mu * p) p) (k0fc_cB b1 (mu * q) q) (k0fc_cC c1 1) a1 b1 (c1 - 1) P Q R

def k0fc5_We (a1 b1 c1 p q mu e : ℝ) (P Q R : Fin 7) : ℝ :=
  k0g1f_W (k0fc_cA a1 (mu * p) p) (k0fc_cB b1 (mu * q) q) (k0fc_cC c1 1)
    (p + e * a1) (q + e * b1) (e * (c1 - 1)) P Q R

theorem k0fc5_We_aff (a1 b1 c1 p q mu e : ℝ) (P Q R : Fin 7) :
    k0fc5_We a1 b1 c1 p q mu e P Q R =
      k0fc5_W0 a1 b1 c1 p q mu P Q R + e * k0fc5_W1 a1 b1 c1 p q mu P Q R := by
  unfold k0fc5_We k0fc5_W0 k0fc5_W1 k0g1f_W; ring

def k0fc5_Z0 (a1 b1 p q mu A B : ℝ) (w : Fin 7) : ℝ :=
  A * k0fc_cA a1 (mu * p) p w * p + B * k0fc_cB b1 (mu * q) q w * q

def k0fc5_Z1 (a1 b1 c1 p q mu A B C : ℝ) (w : Fin 7) : ℝ :=
  A * k0fc_cA a1 (mu * p) p w * a1 + B * k0fc_cB b1 (mu * q) q w * b1 +
    C * k0fc_cC c1 1 w * (c1 - 1)

structure K0fc5Num (a1 b1 c1 p q mu A B C : ℝ) : Prop where
  ha1 : 0 < a1
  hb1 : 0 < b1
  hc1 : 0 < c1
  hp : 0 < p
  hq : 0 < q
  hmu : 1 ≤ mu
  hA : 0 < A
  hB : 0 < B
  hC : 0 < C
  hq1 : 1 < q
  hpq : 1 < p + q
  hK : 0 < a1 * q - b1 * p - c1 * p + p
  hKB : 0 < a1 * q - b1 * p
  hH : 0 < q * (a1 + c1 - 1) - b1 * p
  hP : A * p * (1 - a1) = B * b1 * q
  ha11 : a1 < 1

def k0fc5_ZSep (zz : ZMod 5 → ℝ) (a c : ZMod 5) : Prop :=
  ((∀ s : ℕ, 0 < s → s ≤ (a - c).val → zz c < zz (c + s)) ∧
      ∀ s : ℕ, (a - c).val < s → s < 5 → zz (c + s) < zz c) ∨
    ((∀ s : ℕ, 0 < s → s ≤ (a - c).val → zz (c + s) < zz c) ∧
      ∀ s : ℕ, (a - c).val < s → s < 5 → zz c < zz (c + s))

theorem k0fc5_zs_02R (zz : ZMod 5 → ℝ) (h3 : zz 3 < zz 2) (h4 : zz 4 < zz 2) (h0 : zz 0 < zz 2)
    (h1 : zz 2 < zz 1) : k0fc5_ZSep zz 0 2 := by
  right
  have hv : ((0 : ZMod 5) - 2).val = 3 := by decide
  rw [hv]
  refine ⟨fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · interval_cases s <;> first | exact h3 | exact h4 | exact h0
  · interval_cases s <;> first | exact h1

theorem k0fc5_zs_02L (zz : ZMod 5 → ℝ) (h3 : zz 2 < zz 3) (h4 : zz 2 < zz 4) (h0 : zz 2 < zz 0)
    (h1 : zz 1 < zz 2) : k0fc5_ZSep zz 0 2 := by
  left
  have hv : ((0 : ZMod 5) - 2).val = 3 := by decide
  rw [hv]
  refine ⟨fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · interval_cases s <;> first | exact h3 | exact h4 | exact h0
  · interval_cases s <;> first | exact h1

theorem k0fc5_zs_04R (zz : ZMod 5 → ℝ) (h0 : zz 0 < zz 4) (h1 : zz 4 < zz 1) (h2 : zz 4 < zz 2)
    (h3 : zz 4 < zz 3) : k0fc5_ZSep zz 0 4 := by
  right
  have hv : ((0 : ZMod 5) - 4).val = 1 := by decide
  rw [hv]
  refine ⟨fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · interval_cases s <;> first | exact h0
  · interval_cases s <;> first | exact h1 | exact h2 | exact h3

theorem k0fc5_zs_04L (zz : ZMod 5 → ℝ) (h0 : zz 4 < zz 0) (h1 : zz 1 < zz 4) (h2 : zz 2 < zz 4)
    (h3 : zz 3 < zz 4) : k0fc5_ZSep zz 0 4 := by
  left
  have hv : ((0 : ZMod 5) - 4).val = 1 := by decide
  rw [hv]
  refine ⟨fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · interval_cases s <;> first | exact h0
  · interval_cases s <;> first | exact h1 | exact h2 | exact h3

theorem k0fc5_zs_30L (zz : ZMod 5 → ℝ) (h1 : zz 0 < zz 1) (h2 : zz 0 < zz 2) (h3 : zz 0 < zz 3)
    (h4 : zz 4 < zz 0) : k0fc5_ZSep zz 3 0 := by
  left
  have hv : ((3 : ZMod 5) - 0).val = 3 := by decide
  rw [hv]
  refine ⟨fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · interval_cases s <;> first | exact h1 | exact h2 | exact h3
  · interval_cases s <;> first | exact h4

theorem k0fc5_zs_30R (zz : ZMod 5 → ℝ) (h1 : zz 1 < zz 0) (h2 : zz 2 < zz 0) (h3 : zz 3 < zz 0)
    (h4 : zz 0 < zz 4) : k0fc5_ZSep zz 3 0 := by
  right
  have hv : ((3 : ZMod 5) - 0).val = 3 := by decide
  rw [hv]
  refine ⟨fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · interval_cases s <;> first | exact h1 | exact h2 | exact h3
  · interval_cases s <;> first | exact h4

/-! ### Facet 5 values -/

theorem k0fc5_phi {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {a1 b1 c1 p q mu : ℝ}
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4)) (hmu : 0 < mu) :
    F.f 5 (x 4) < 0 ∧ F.f 5 (x 5) = F.f 5 (x 4) ∧
    q * (c1 - 1) * F.f 5 (x 4) = (a1 * q - b1 * p) * (F.f 5 (x 0) - F.f 5 (x 4)) ∧
    -(p * (c1 - 1)) * F.f 5 (x 4) = (a1 * q - b1 * p) * (F.f 5 (x 3) - F.f 5 (x 4)) := by
  have hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [h2, h5]; module
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [h5]; simp
  have l1 := k0fc_f_lin F 5 1 a1 b1 c1 h1
  have l2 := k0fc_f_lin F 5 2 (mu * p) (mu * q) 1 hx2
  have l5 := k0fc_f_lin F 5 5 p q 0 hx5'
  rw [F.zero 5 1 (by decide), F.zero 5 6 (by decide)] at l1
  rw [F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at l2
  rw [F.zero 5 6 (by decide)] at l5
  have h4 := F.neg 5 4 (by decide)
  have hl2 : p * (F.f 5 (x 0) - F.f 5 (x 4)) + q * (F.f 5 (x 3) - F.f 5 (x 4)) = 0 := by
    have : mu * (p * (F.f 5 (x 0) - F.f 5 (x 4)) + q * (F.f 5 (x 3) - F.f 5 (x 4))) = 0 := by
      linear_combination (-1 : ℝ) * l2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hmu.ne'
    · exact h
  refine ⟨h4, by linear_combination l5 + hl2, ?_, ?_⟩
  · linear_combination q * l1 + b1 * hl2
  · linear_combination (-p) * l1 - a1 * hl2


/-! ### Chord membership and determinant helpers -/

theorem k0fc5_det_sub (E y z u : ℝ³) : det3 E (y - z) u = det3 E y u - det3 E z u := by
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem k0fc5_chord {x : Fin 7 → ℝ³} {mu e : ℝ} {u : ℝ³} (hmu : 0 < mu)
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4)) (hu : u = (x 5 - x 4) + e • (x 1 - x 6))
    {M R : Fin 7} (hM : (M = 2 ∧ 0 < e) ∨ (M = 6 ∧ e < 0 ∧ 0 < 1 + mu * e)) :
    ∀ q' ∈ s0x_S24 5, (∀ j, q' ≠ k0fc5_rim M R j) → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q' = x (k0fc5_rim M R 0) + s • (x (k0fc5_rim M R (0 + 1)) - x (k0fc5_rim M R 0)) + δ • u := by
  have hx2 : x 2 = x 4 + (mu • (x 5 - x 4) + (x 6 - x 4)) := by rw [← h2]; abel
  intro q' hqS hqr
  rcases hM with ⟨rfl, he⟩ | ⟨rfl, he, hme⟩
  · have h6 : q' = 6 := by
      fin_cases q' <;> first
        | rfl
        | exact absurd hqS (by decide)
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
        | exact (hqr 4 rfl).elim
    subst h6
    have hpos : 0 < 1 + mu * e := by nlinarith [mul_pos hmu he]
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (1 + mu * e) := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; positivity
    have hs1 : s * (1 + mu * e) = 1 := by rw [hs]; field_simp
    refine ⟨s, -s * mu, hs0, ?_, ?_, ?_⟩
    · rw [hs, div_lt_one hpos]; nlinarith [mul_pos hmu he]
    · exact mul_ne_zero (neg_ne_zero.2 hs0.ne') hmu.ne'
    · show x 6 = x 1 + s • (x 2 - x 1) + (-s * mu) • u
      calc x 6 = x 1 + (s * (1 + mu * e)) • (x 6 - x 1) := by rw [hs1, one_smul]; abel
        _ = _ := by rw [hx2, hu]; module
  · have h2' : q' = 2 := by
      fin_cases q' <;> first
        | rfl
        | exact absurd hqS (by decide)
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
        | exact (hqr 4 rfl).elim
    subst h2'
    refine ⟨1 + mu * e, mu, hme, by nlinarith [mul_neg_of_pos_of_neg hmu he], hmu.ne', ?_⟩
    show x 2 = x 1 + (1 + mu * e) • (x 6 - x 1) + mu • u
    rw [hx2, hu]; module

def k0fc5_Hf (a1 b1 c1 p q mu A B C : ℝ) (M w : Fin 7) : ℝ :=
  q * (c1 - 1) * B * C * ((k0fc_cB b1 (mu * q) q M - b1) * (k0fc_cC c1 1 w - c1) -
      (k0fc_cC c1 1 M - c1) * (k0fc_cB b1 (mu * q) q w - b1))
  + (-(p * (c1 - 1))) * A * C * ((k0fc_cC c1 1 M - c1) * (k0fc_cA a1 (mu * p) p w - a1) -
      (k0fc_cA a1 (mu * p) p M - a1) * (k0fc_cC c1 1 w - c1))
  + (-(a1 * q - b1 * p)) * A * B * ((k0fc_cA a1 (mu * p) p M - a1) * (k0fc_cB b1 (mu * q) q w - b1) -
      (k0fc_cB b1 (mu * q) q M - b1) * (k0fc_cA a1 (mu * p) p w - a1))

theorem k0fc5_hoff_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    {a1 b1 c1 p q mu A B C : ℝ}
    (hA : ⟪x 0 - x 4, x 0 - x 4⟫ = A) (hB : ⟪x 3 - x 4, x 3 - x 4⟫ = B)
    (hC : ⟪x 6 - x 4, x 6 - x 4⟫ = C)
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4)) (hmu : 0 < mu) (M w : Fin 7) :
    (a1 * q - b1 * p) * (det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) *
        ⟪F.N 5, cross (x M - x 1) (x w - x 1)⟫) =
      F.f 5 (x 4) * k0fc5_Hf a1 b1 c1 p q mu A B C M w := by
  obtain ⟨hφ4, hφ5, f0, f3⟩ := k0fc5_phi F h1 h5 h2 hmu
  have hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [h2, h5]; module
  have hv := k0fc_hv_all (x := x) a1 b1 c1 (mu * p) (mu * q) 1 p q h1 hx2 h5
  obtain ⟨h03, h06, h36⟩ := h3
  have hMv : x M - x 1 = (k0fc_cA a1 (mu * p) p M - a1) • (x 0 - x 4) +
      (k0fc_cB b1 (mu * q) q M - b1) • (x 3 - x 4) + (k0fc_cC c1 1 M - c1) • (x 6 - x 4) := by
    rw [show x M - x 1 = (x M - x 4) - (x 1 - x 4) by abel, hv M, h1]; module
  have hwv : x w - x 1 = (k0fc_cA a1 (mu * p) p w - a1) • (x 0 - x 4) +
      (k0fc_cB b1 (mu * q) q w - b1) • (x 3 - x 4) + (k0fc_cC c1 1 w - c1) • (x 6 - x 4) := by
    rw [show x w - x 1 = (x w - x 4) - (x 1 - x 4) by abel, hv w, h1]; module
  have key := k0g1f_hoff_gen (F.N 5) (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) h03 h06 h36
    (k0fc_cA a1 (mu * p) p M - a1) (k0fc_cB b1 (mu * q) q M - b1) (k0fc_cC c1 1 M - c1)
    (k0fc_cA a1 (mu * p) p w - a1) (k0fc_cB b1 (mu * q) q w - b1) (k0fc_cC c1 1 w - c1)
  rw [← hMv, ← hwv] at key
  have n0 : ⟪F.N 5, x 0 - x 4⟫ = F.f 5 (x 0) - F.f 5 (x 4) := F.inner_sub 5 0 4
  have n3 : ⟪F.N 5, x 3 - x 4⟫ = F.f 5 (x 3) - F.f 5 (x 4) := F.inner_sub 5 3 4
  have n6 : ⟪F.N 5, x 6 - x 4⟫ = 0 - F.f 5 (x 4) := by
    rw [F.inner_sub, F.zero 5 6 (by decide)]
  rw [n0, n3, n6, hA, hB, hC] at key
  rw [key]
  unfold k0fc5_Hf
  linear_combination
    (-(B * C * ((k0fc_cB b1 (mu * q) q M - b1) * (k0fc_cC c1 1 w - c1) -
      (k0fc_cC c1 1 M - c1) * (k0fc_cB b1 (mu * q) q w - b1)))) * f0 +
    (-(A * C * ((k0fc_cC c1 1 M - c1) * (k0fc_cA a1 (mu * p) p w - a1) -
      (k0fc_cA a1 (mu * p) p M - a1) * (k0fc_cC c1 1 w - c1)))) * f3

/-! ### Rim conditions -/

theorem k0fc5_s0 : (0 : ZMod 5) + 1 = 1 := by decide
theorem k0fc5_s1 : (1 : ZMod 5) + 1 = 2 := by decide
theorem k0fc5_s2 : (2 : ZMod 5) + 1 = 3 := by decide
theorem k0fc5_s3 : (3 : ZMod 5) + 1 = 4 := by decide
theorem k0fc5_s4 : (4 : ZMod 5) + 1 = 0 := by decide

set_option hygiene false in
macro "k0fc5_prep" : tactic => `(tactic| (
  have hcq := mul_pos hc1 hq
  have hcp := mul_pos hc1 hp
  have hcpq := mul_pos hc1 (add_pos hp hq)
  have hpq1 : 0 < p + q - 1 := by linarith
  have t1 := mul_pos (sub_pos.2 hc) hp
  have t2 := mul_pos (sub_pos.2 hc) hq
  have t3 := mul_pos (sub_pos.2 hc) hpq1
  have t4 := mul_pos (sub_pos.2 hc) hc1
  have t5 := mul_pos (sub_pos.2 hc) (add_pos hp hq)))

set_option hygiene false in
macro "k0fc5_okt" : tactic => `(tactic| first
  | (apply k0fc5_ok_pos
     simp [k0fc5_W0, k0fc5_W1, k0g1f_W, k0fc5_rim, k0fc5_Z0, k0fc5_Z1, k0fc_cA, k0fc_cB, k0fc_cC,
       k0fc5_s0, k0fc5_s1, k0fc5_s2, k0fc5_s3, k0fc5_s4, -mul_eq_zero] <;>
     first | linarith | nlinarith [hcq, hcp, hcpq, t1, t2, t3, t4, t5, hKB, hH, hK, hp, hq, hpq1])
  | (apply k0fc5_ok_zero <;>
     (simp [k0fc5_W0, k0fc5_W1, k0g1f_W, k0fc5_rim, k0fc5_Z0, k0fc5_Z1, k0fc_cA, k0fc_cB, k0fc_cC,
       k0fc5_s0, k0fc5_s1, k0fc5_s2, k0fc5_s3, k0fc5_s4, -mul_eq_zero] <;>
      first | linarith | nlinarith [hcq, hcp, hcpq, t1, t2, t3, t4, t5, hKB, hH, hK, hp, hq, hpq1])))

set_option maxHeartbeats 2000000 in
theorem k0fc5_rimcond {a1 b1 c1 p q mu A B C σ : ℝ} (N : K0fc5Num a1 b1 c1 p q mu A B C)
    {M R : Fin 7}
    (hMR : (M = 2 ∧ R = 4 ∧ σ = 1 ∧ c1 < 1) ∨ (M = 2 ∧ R = 5 ∧ σ = 1 ∧ 1 < c1) ∨
      (M = 6 ∧ R = 5 ∧ σ = -1 ∧ c1 < 1) ∨ (M = 6 ∧ R = 4 ∧ σ = -1 ∧ 1 < c1)) :
    (∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
      k0fc5_ok σ (-k0fc5_W0 a1 b1 c1 p q mu (k0fc5_rim M R i) (k0fc5_rim M R (i + 1)) (k0fc5_rim M R j))
        (-k0fc5_W1 a1 b1 c1 p q mu (k0fc5_rim M R i) (k0fc5_rim M R (i + 1)) (k0fc5_rim M R j))) ∧
    (∀ q' : Fin 7, q' ∉ s0x_S24 5 → (∀ j, q' ≠ k0fc5_rim M R j) → ∀ i : ZMod 5,
      k0fc5_ok σ (-k0fc5_W0 a1 b1 c1 p q mu (k0fc5_rim M R i) (k0fc5_rim M R (i + 1)) q')
        (-k0fc5_W1 a1 b1 c1 p q mu (k0fc5_rim M R i) (k0fc5_rim M R (i + 1)) q')) := by
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA, hB, hC, hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  rcases hMR with ⟨rfl, rfl, rfl, hc⟩ | ⟨rfl, rfl, rfl, hc⟩ | ⟨rfl, rfl, rfl, hc⟩ | ⟨rfl, rfl, rfl, hc⟩ <;>
  · k0fc5_prep
    refine ⟨fun i j hj1 hj2 => ?_, fun q' hq' hqr i => ?_⟩
    · rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;>
        rcases k0fc_zcases5 j with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hj1
        | exact absurd (by decide) hj2
        | k0fc5_okt
    · have h45 : q' = 4 ∨ q' = 5 := by
        fin_cases q' <;> first
          | (left; rfl)
          | (right; rfl)
          | exact absurd hq' (by decide)
          | exact (hqr 0 rfl).elim
          | exact (hqr 1 rfl).elim
          | exact (hqr 2 rfl).elim
          | exact (hqr 3 rfl).elim
          | exact (hqr 4 rfl).elim
      rcases h45 with rfl | rfl <;>
      first
      | exact (hqr 3 rfl).elim
      | (rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> k0fc5_okt)


/-! ### The face chord from the small-parameter facts -/

set_option maxHeartbeats 2000000 in
theorem k0fc5_mid {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    {a1 b1 c1 p q mu A B C σ : ℝ}
    (hA : ⟪x 0 - x 4, x 0 - x 4⟫ = A) (hB : ⟪x 3 - x 4, x 3 - x 4⟫ = B)
    (hC : ⟪x 6 - x 4, x 6 - x 4⟫ = C)
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4))
    (N : K0fc5Num a1 b1 c1 p q mu A B C) {M R : Fin 7}
    (hMR : (M = 2 ∧ R = 4 ∧ σ = 1 ∧ c1 < 1) ∨ (M = 2 ∧ R = 5 ∧ σ = 1 ∧ 1 < c1) ∨
      (M = 6 ∧ R = 5 ∧ σ = -1 ∧ c1 < 1) ∨ (M = 6 ∧ R = 4 ∧ σ = -1 ∧ 1 < c1))
    (a c wi : ZMod 5) (hac : c ≠ a) (hac1 : c ≠ a + 1) (hwi : wi = 2 ∨ wi = 4)
    (hsd : ∀ j : ZMod 5, j ≠ c → j ≠ a → j ≠ a + 1 →
      k0fc5_ok σ (k0fc5_W0 a1 b1 c1 p q mu (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R j) -
          k0fc5_W0 a1 b1 c1 p q mu (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R c))
        (k0fc5_W1 a1 b1 c1 p q mu (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R j) -
          k0fc5_W1 a1 b1 c1 p q mu (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R c)))
    (ZL : ZMod 5 → ZMod 5 → Prop)
    (hZL : ∀ i k, ZL i k → k0fc5_ok σ
      (k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R k) - k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R i))
      (k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R k) - k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R i)))
    (hZS : ∀ zz : ZMod 5 → ℝ, (∀ i k, ZL i k → zz i < zz k) → k0fc5_ZSep zz a c)
    (hinj : ∀ i k : ZMod 5, i ≠ k → k0fc5_neok
      (k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R k) - k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R i))
      (k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R k) - k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R i)))
    (hfar : ∀ v : Fin 7, v ∉ s0x_S24 5 → v ≠ k0fc5_rim M R wi →
      F.f 5 (x (k0fc5_rim M R wi)) < F.f 5 (x v))
    (hoff : ⟪F.N 5, cross (x M - x 1) (x (k0fc5_rim M R wi) - x 1)⟫ ≠ 0) :
    Gen.AnyFaceChord F := by
  obtain ⟨hr1, hr2⟩ := k0fc5_rimcond N hMR
  have hMor : M = 2 ∨ M = 6 := by
    rcases hMR with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hRor : R = 4 ∨ R = 5 := by
    rcases hMR with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp [h]
  have hσ0 : σ ≠ 0 := by
    rcases hMR with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> rw [h] <;> norm_num
  have hmu0 : 0 < mu := by linarith [N.hmu]
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have h3' := h3
  obtain ⟨h03, h06, h36⟩ := h3
  obtain ⟨hφ4, hφ5, -, -⟩ := k0fc5_phi F h1 h5 h2 hmu0
  have hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [h2, h5]; module
  have hv := k0fc_hv_all (x := x) a1 b1 c1 (mu * p) (mu * q) 1 p q h1 hx2 h5
  have evW := k0fc5_ev_all (ι := Fin 7 × Fin 7 × Fin 7) σ
    (fun t => -k0fc5_W0 a1 b1 c1 p q mu t.1 t.2.1 t.2.2)
    (fun t => -k0fc5_W1 a1 b1 c1 p q mu t.1 t.2.1 t.2.2)
  have evS := k0fc5_ev_all (ι := Fin 7 × Fin 7 × Fin 7 × Fin 7) σ
    (fun t => k0fc5_W0 a1 b1 c1 p q mu t.1 t.2.1 t.2.2.1 - k0fc5_W0 a1 b1 c1 p q mu t.1 t.2.1 t.2.2.2)
    (fun t => k0fc5_W1 a1 b1 c1 p q mu t.1 t.2.1 t.2.2.1 - k0fc5_W1 a1 b1 c1 p q mu t.1 t.2.1 t.2.2.2)
  have evZ := k0fc5_ev_all (ι := ZMod 5 × ZMod 5) σ
    (fun ik => k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R ik.2) -
      k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R ik.1))
    (fun ik => k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R ik.2) -
      k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R ik.1))
  have evN := k0fc5_ev_ne_all (ι := ZMod 5 × ZMod 5) σ hσ0
    (fun ik => k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R ik.2) -
      k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R ik.1))
    (fun ik => k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R ik.2) -
      k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R ik.1))
  have evsm : ∀ᶠ t in 𝓝[>] (0 : ℝ), mu * t < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / mu by positivity)] with t ht
    have := ht.2
    rw [lt_div_iff₀ hmu0] at this; linarith
  have evp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := by
    filter_upwards [self_mem_nhdsWithin] with t ht using ht
  obtain ⟨t, ht0, htm, hW, hS, hZ, hN⟩ :=
    (evp.and (evsm.and (evW.and (evS.and (evZ.and evN))))).exists
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = σ * t := ⟨_, rfl⟩
  have hWe : ∀ P Q R' : Fin 7, k0fc5_ok σ (-k0fc5_W0 a1 b1 c1 p q mu P Q R')
      (-k0fc5_W1 a1 b1 c1 p q mu P Q R') → k0fc5_We a1 b1 c1 p q mu e P Q R' < 0 := by
    intro P Q R' h
    have := hW (P, Q, R') h
    simp only at this
    rw [k0fc5_We_aff, he]; linarith
  have hSe : ∀ P Q j' c' : Fin 7, k0fc5_ok σ
      (k0fc5_W0 a1 b1 c1 p q mu P Q j' - k0fc5_W0 a1 b1 c1 p q mu P Q c')
      (k0fc5_W1 a1 b1 c1 p q mu P Q j' - k0fc5_W1 a1 b1 c1 p q mu P Q c') →
      0 < k0fc5_We a1 b1 c1 p q mu e P Q j' - k0fc5_We a1 b1 c1 p q mu e P Q c' := by
    intro P Q j' c' h
    have := hS (P, Q, j', c') h
    simp only at this
    rw [k0fc5_We_aff, k0fc5_We_aff, he]; linarith
  have hZe : ∀ i k : ZMod 5, k0fc5_ok σ
      (k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R k) - k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R i))
      (k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R k) - k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R i)) →
      k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R i) + e * k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R i) <
        k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R k) + e * k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R k) := by
    intro i k h
    have := hZ (i, k) h
    simp only at this
    rw [he]; linarith
  have hNe : ∀ i k : ZMod 5, k0fc5_neok
      (k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R k) - k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R i))
      (k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R k) - k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R i)) →
      k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R k) + e * k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R k) ≠
        k0fc5_Z0 a1 b1 p q mu A B (k0fc5_rim M R i) + e * k0fc5_Z1 a1 b1 c1 p q mu A B C (k0fc5_rim M R i) := by
    intro i k h hh
    have := hN (i, k) h
    simp only at this
    apply this; rw [he] at hh; linarith
  have hMe : (M = 2 ∧ 0 < e) ∨ (M = 6 ∧ e < 0 ∧ 0 < 1 + mu * e) := by
    rcases hMR with ⟨hM, -, hs, -⟩ | ⟨hM, -, hs, -⟩ | ⟨hM, -, hs, -⟩ | ⟨hM, -, hs, -⟩
    · left; exact ⟨hM, by rw [he, hs]; linarith⟩
    · left; exact ⟨hM, by rw [he, hs]; linarith⟩
    · right; exact ⟨hM, by rw [he, hs]; linarith, by rw [he, hs]; linarith⟩
    · right; exact ⟨hM, by rw [he, hs]; linarith, by rw [he, hs]; linarith⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ³, u = (x 5 - x 4) + e • (x 1 - x 6) := ⟨_, rfl⟩
  have hu' : u = (p + e * a1) • (x 0 - x 4) + (q + e * b1) • (x 3 - x 4) +
      (e * (c1 - 1)) • (x 6 - x 4) := by
    rw [hu, h5, show x 1 - x 6 = (x 1 - x 4) - (x 6 - x 4) by abel, h1]; module
  have hNu : ⟪F.N 5, u⟫ = 0 := by
    rw [hu, inner_add_right, real_inner_smul_right, F.inner_sub 5 5 4, F.inner_sub 5 1 6, hφ5,
      F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
    ring
  have zval : ∀ w : Fin 7, ⟪x w, u⟫ = ⟪x 4, u⟫ +
      (k0fc5_Z0 a1 b1 p q mu A B w + e * k0fc5_Z1 a1 b1 c1 p q mu A B C w) := by
    intro w
    have := k0r4m_depth _ _ _ hv h3' (p + e * a1) (q + e * b1) (e * (c1 - 1)) u hu' w
    rw [hA, hB, hC] at this
    rw [this]; unfold k0fc5_Z0 k0fc5_Z1; ring
  have hdet : ∀ P Q R' : Fin 7, det3 (x Q - x P) (x R' - x P) u =
      det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * k0fc5_We a1 b1 c1 p q mu e P Q R' := by
    intro P Q R'
    have := k0g1f_tri _ _ _ hv (p + e * a1) (q + e * b1) (e * (c1 - 1)) u hu' P Q R'
    apply mul_left_cancel₀ hD
    rw [this]; unfold k0fc5_We; ring
  have hD2 : 0 < det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) :=
    mul_self_pos.2 hD
  refine ⟨5, u, 5, inferInstance, k0fc5_rim M R, 0, wi,
    -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4), hNu, by decide, ?_, ?_, neg_ne_zero.2 hD,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl hoff⟩
  · show (1 : Fin 7) ∈ s0x_S24 5
    decide
  · show M ∈ s0x_S24 5
    rcases hMor with rfl | rfl <;> decide
  · intro i j hj1 hj2
    exact k0g1f_tri_neg (k0fc_cA a1 (mu * p) p) (k0fc_cB b1 (mu * q) q) (k0fc_cC c1 1) hv hD _ _ _ u hu'
      _ _ _ (hWe _ _ _ (hr1 i j hj1 hj2))
  · intro q' hq' hqr i
    exact k0g1f_tri_neg (k0fc_cA a1 (mu * p) p) (k0fc_cB b1 (mu * q) q) (k0fc_cC c1 1) hv hD _ _ _ u hu'
      _ _ _ (hWe _ _ _ (hr2 q' hq' hqr i))
  · exact k0fc5_chord hmu0 h2 hu hMe
  · intro i k hik
    by_contra hne
    have hne' : i ≠ k := fun h => hne (by rw [h])
    have := hNe i k (hinj i k hne')
    apply this
    have h1' := zval (k0fc5_rim M R i)
    have h2' := zval (k0fc5_rim M R k)
    have h3'' : ⟪x (k0fc5_rim M R i), u⟫ = ⟪x (k0fc5_rim M R k), u⟫ := hik
    linarith
  · right
    refine ⟨a, c, ?_, ?_⟩
    · intro j hjc
      have hWc : k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R c) < 0 :=
        hWe _ _ _ (hr1 a c hac hac1)
      have e1 : det3 (x (k0fc5_rim M R (a + 1)) - x (k0fc5_rim M R a))
          (x (k0fc5_rim M R j) - x (k0fc5_rim M R c)) u =
          det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) *
            (k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R j) -
              k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R c)) := by
        rw [show x (k0fc5_rim M R j) - x (k0fc5_rim M R c) =
          (x (k0fc5_rim M R j) - x (k0fc5_rim M R a)) - (x (k0fc5_rim M R c) - x (k0fc5_rim M R a))
          by abel, k0fc5_det_sub, hdet, hdet]; ring
      have hjw : (k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R j) -
          k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R c)) *
          k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R c) < 0 := by
        by_cases hja : j = a
        · rw [hja]
          have z0 : k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim M R a) (k0fc5_rim M R (a + 1))
              (k0fc5_rim M R a) = 0 := by unfold k0fc5_We k0g1f_W; ring
          rw [z0]; nlinarith [mul_pos (neg_pos.2 hWc) (neg_pos.2 hWc)]
        by_cases hja1 : j = a + 1
        · rw [hja1]
          have z0 : k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim M R a) (k0fc5_rim M R (a + 1))
              (k0fc5_rim M R (a + 1)) = 0 := by unfold k0fc5_We k0g1f_W; ring
          rw [z0]; nlinarith [mul_pos (neg_pos.2 hWc) (neg_pos.2 hWc)]
        · exact mul_neg_of_pos_of_neg (hSe _ _ _ _ (hsd j hjc hja hja1)) hWc
      rw [e1, hdet (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R c)]
      calc _ = (det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)) *
            ((k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R j) -
              k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R c)) *
              k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim M R a) (k0fc5_rim M R (a + 1)) (k0fc5_rim M R c)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hD2 hjw
    · exact hZS (fun i => ⟪x (k0fc5_rim M R i), u⟫) (fun i k hik => by
        have := hZe i k (hZL i k hik)
        show ⟪x (k0fc5_rim M R i), u⟫ < ⟪x (k0fc5_rim M R k), u⟫
        rw [zval (k0fc5_rim M R i), zval (k0fc5_rim M R k)]; linarith)
  · rcases hwi with rfl | rfl
    · show (3 : Fin 7) ∉ s0x_S24 5
      decide
    · show (0 : Fin 7) ∉ s0x_S24 5
      decide
  · intro m hmw hm
    exact hfar _ hm (fun h => hmw (k0fc5_rim_inj hMor hRor h))


/-! ### Special coincidences, far-vertex orders, hoff nonvanishing -/

theorem k0fc5_neok_flip {a b c d : ℝ} (h : k0fc5_neok (a - b) (c - d)) : k0fc5_neok (b - a) (d - c) := by
  rcases h with h | ⟨h0, h1⟩
  · left; intro hh; apply h; linarith
  · right; exact ⟨by linarith, fun hh => h1 (by linarith)⟩

theorem k0fc5_ne01 {a1 b1 c1 p q mu A B C : ℝ} (N : K0fc5Num a1 b1 c1 p q mu A B C)
    (hD : A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1) ≠ 0) :
    k0fc5_neok (k0fc5_Z0 a1 b1 p q mu A B 1 - k0fc5_Z0 a1 b1 p q mu A B 0)
      (k0fc5_Z1 a1 b1 c1 p q mu A B C 1 - k0fc5_Z1 a1 b1 c1 p q mu A B C 0) := by
  right
  have hP := N.hP
  refine ⟨?_, fun hh => hD ?_⟩ <;> simp [k0fc5_Z0, k0fc5_Z1, k0fc_cA, k0fc_cB, k0fc_cC] at * <;> nlinarith

theorem k0fc5_ne46 {a1 b1 c1 p q mu A B C : ℝ} (hC : 0 < C) (hc : c1 ≠ 1) :
    k0fc5_neok (k0fc5_Z0 a1 b1 p q mu A B 6 - k0fc5_Z0 a1 b1 p q mu A B 4)
      (k0fc5_Z1 a1 b1 c1 p q mu A B C 6 - k0fc5_Z1 a1 b1 c1 p q mu A B C 4) := by
  right
  refine ⟨by simp [k0fc5_Z0, k0fc_cA, k0fc_cB], ?_⟩
  simp [k0fc5_Z1, k0fc_cA, k0fc_cB, k0fc_cC]
  exact ⟨hC.ne', sub_ne_zero.2 hc⟩

theorem k0fc5_ne52 {a1 b1 c1 p q mu A B C : ℝ} (N : K0fc5Num a1 b1 c1 p q mu A B C) (hc : c1 ≠ 1) :
    k0fc5_neok (k0fc5_Z0 a1 b1 p q mu A B 2 - k0fc5_Z0 a1 b1 p q mu A B 5)
      (k0fc5_Z1 a1 b1 c1 p q mu A B C 2 - k0fc5_Z1 a1 b1 c1 p q mu A B C 5) := by
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA, hB, hC, -⟩ := N
  by_cases h : mu = 1
  · right
    subst h
    refine ⟨by simp [k0fc5_Z0, k0fc_cA, k0fc_cB], ?_⟩
    simp [k0fc5_Z1, k0fc_cA, k0fc_cB, k0fc_cC]
    exact ⟨hC.ne', sub_ne_zero.2 hc⟩
  · left
    simp only [k0fc5_Z0, k0fc_cA, k0fc_cB]
    simp
    have hS : 0 < A * p * p + B * q * q := by positivity
    intro hh
    apply h
    have : (mu - 1) * (A * p * p + B * q * q) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' hS.ne'

theorem k0fc5_ne50 {a1 b1 c1 p q mu A B C : ℝ} (N : K0fc5Num a1 b1 c1 p q mu A B C) (hc : c1 < 1) :
    k0fc5_neok (k0fc5_Z0 a1 b1 p q mu A B 5 - k0fc5_Z0 a1 b1 p q mu A B 0)
      (k0fc5_Z1 a1 b1 c1 p q mu A B C 5 - k0fc5_Z1 a1 b1 c1 p q mu A B C 0) := by
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA, hB, hC, hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  by_cases hf0 : A * p * p + B * q * q - A * p = 0
  · right
    refine ⟨by simp [k0fc5_Z0, k0fc_cA, k0fc_cB]; linarith, fun hf1 => ?_⟩
    simp [k0fc5_Z1, k0fc_cA, k0fc_cB, k0fc_cC] at hf1
    have hpa : p = a1 := by
      have : A * (p - a1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hA.ne'
      · linarith
    subst hpa
    have : B * q * (q - b1) = 0 := by linarith
    have hqb : q = b1 := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_pos hB hq).ne'
      · linarith
    subst hqb
    nlinarith
  · left
    simp [k0fc5_Z0, k0fc_cA, k0fc_cB]
    intro hh; apply hf0; linarith

theorem k0fc5_ne51 {a1 b1 c1 p q mu A B C : ℝ} (N : K0fc5Num a1 b1 c1 p q mu A B C)
    (hT : ¬ (A * p * p + B * q * q = A * p ∧ A * (p - a1) = A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1))) :
    k0fc5_neok (k0fc5_Z0 a1 b1 p q mu A B 5 - k0fc5_Z0 a1 b1 p q mu A B 1)
      (k0fc5_Z1 a1 b1 c1 p q mu A B C 5 - k0fc5_Z1 a1 b1 c1 p q mu A B C 1) := by
  have hP := N.hP
  by_cases hf0 : A * p * p + B * q * q - A * p = 0
  · right
    refine ⟨by simp [k0fc5_Z0, k0fc_cA, k0fc_cB]; linarith, fun hf1 => hT ⟨by linarith, ?_⟩⟩
    simp [k0fc5_Z1, k0fc_cA, k0fc_cB, k0fc_cC] at hf1
    nlinarith
  · left
    simp [k0fc5_Z0, k0fc_cA, k0fc_cB]
    intro hh; apply hf0; linarith

theorem k0fc5_zf {a1 b1 c1 p q mu A B C : ℝ} (N : K0fc5Num a1 b1 c1 p q mu A B C) :
    0 < A * p ∧ 0 < B * q ∧ B * q < A * p * p + B * q * q ∧
      A * p * p + B * q * q ≤ mu * (A * p * p + B * q * q) ∧ 0 < A * p * p + B * q * q := by
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA, hB, hC, hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  have hS : 0 < A * p * p + B * q * q := by positivity
  refine ⟨mul_pos hA hp, mul_pos hB hq, ?_, ?_, hS⟩
  · nlinarith [mul_pos (mul_pos hB hq) (sub_pos.2 hq1), mul_nonneg (mul_nonneg hA.le hp.le) hp.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 hmu) hS.le]

theorem k0fc5_Dlt {a1 b1 c1 p q mu A B C : ℝ} (N : K0fc5Num a1 b1 c1 p q mu A B C) (hc : c1 < 1) :
    A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1) < 0 := by
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA, hB, hC, hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  have key : p * (A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1)) =
      -(B * b1 * (a1 * q - b1 * p)) + p * C * c1 * (c1 - 1) := by linear_combination (-a1) * hP
  have h1 : p * (A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1)) < 0 := by
    rw [key]
    nlinarith [mul_pos (mul_pos hB hb1) hKB, mul_pos (mul_pos (mul_pos hp hC) hc1) (sub_pos.2 hc)]
  by_contra h; push Not at h
  nlinarith [mul_nonneg hp.le h]

theorem k0fc5_far {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {a1 b1 c1 p q mu : ℝ}
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4)) (hmu : 0 < mu)
    (hp : 0 < p) (hq : 0 < q) (hKB : 0 < a1 * q - b1 * p) :
    (c1 < 1 → F.f 5 (x 3) < F.f 5 (x 0) ∧ F.f 5 (x 3) < F.f 5 (x 4) ∧ F.f 5 (x 3) < F.f 5 (x 5)) ∧
    (1 < c1 → F.f 5 (x 0) < F.f 5 (x 3) ∧ F.f 5 (x 0) < F.f 5 (x 4) ∧ F.f 5 (x 0) < F.f 5 (x 5)) := by
  obtain ⟨hφ4, hφ5, f0, f3⟩ := k0fc5_phi F h1 h5 h2 hmu
  constructor
  · intro hc
    have d3 : F.f 5 (x 3) - F.f 5 (x 4) < 0 := by
      by_contra h; push Not at h
      nlinarith [mul_nonneg hKB.le h, mul_pos (mul_pos hp (sub_pos.2 hc)) (neg_pos.2 hφ4)]
    have d30 : F.f 5 (x 3) - F.f 5 (x 0) < 0 := by
      by_contra h; push Not at h
      nlinarith [mul_nonneg hKB.le h, mul_pos (mul_pos (add_pos hp hq) (sub_pos.2 hc)) (neg_pos.2 hφ4)]
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro hc
    have d0 : F.f 5 (x 0) - F.f 5 (x 4) < 0 := by
      by_contra h; push Not at h
      nlinarith [mul_nonneg hKB.le h, mul_pos (mul_pos hq (sub_pos.2 hc)) (neg_pos.2 hφ4)]
    have d03 : F.f 5 (x 0) - F.f 5 (x 3) < 0 := by
      by_contra h; push Not at h
      nlinarith [mul_nonneg hKB.le h, mul_pos (mul_pos (add_pos hp hq) (sub_pos.2 hc)) (neg_pos.2 hφ4)]
    exact ⟨by linarith, by linarith, by linarith⟩

theorem k0fc5_hoff_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    {a1 b1 c1 p q mu A B C : ℝ}
    (hA : ⟪x 0 - x 4, x 0 - x 4⟫ = A) (hB : ⟪x 3 - x 4, x 3 - x 4⟫ = B)
    (hC : ⟪x 6 - x 4, x 6 - x 4⟫ = C)
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4)) (hmu : 0 < mu) (M w : Fin 7)
    (hH : k0fc5_Hf a1 b1 c1 p q mu A B C M w ≠ 0) :
    ⟪F.N 5, cross (x M - x 1) (x w - x 1)⟫ ≠ 0 := by
  intro hX
  have := k0fc5_hoff_eq F h3 hA hB hC h1 h5 h2 hmu M w
  rw [hX, mul_zero, mul_zero] at this
  obtain ⟨hφ4, -⟩ := k0fc5_phi F h1 h5 h2 hmu
  exact hH ((mul_eq_zero.1 this.symm).resolve_left hφ4.ne)

theorem k0fc5_Hf20 {a1 b1 c1 p q mu A B C : ℝ} (N : K0fc5Num a1 b1 c1 p q mu A B C)
    (hE : A * p < B * q)
    (hD : A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1) ≠ 0) :
    k0fc5_Hf a1 b1 c1 p q mu A B C 2 0 ≠ 0 := by
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA, hB, hC, hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  have key : (a1 - 1) * k0fc5_Hf a1 b1 c1 p q mu A B C 2 0 =
      B * q * (mu * (q * (1 - a1) + b1 * p) - b1) * (A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1)) := by
    unfold k0fc5_Hf
    simp [k0fc_cA, k0fc_cB, k0fc_cC]
    linear_combination (-B * a1 * b1 * mu * q + B * b1 ^ 2 * mu * p - B * b1 ^ 2 + B * b1 * mu * q
      - C * a1 * c1 + C * a1 + C * c1 ^ 2 * mu * p - C * c1 ^ 2 - C * c1 * mu * p + 2 * C * c1 - C) * hP
  have hb : b1 < 1 - a1 := by
    have : B * q * b1 < B * q * (1 - a1) := by nlinarith [mul_pos hp (sub_pos.2 ha11), mul_pos hB hb1]
    exact lt_of_mul_lt_mul_left this (mul_pos hB hq).le
  have hbr : 0 < q * (1 - a1) + b1 * p := by nlinarith [mul_pos hq (sub_pos.2 ha11), mul_pos hb1 hp]
  have hM : 0 < mu * (q * (1 - a1) + b1 * p) - b1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hmu) hbr.le, mul_pos hb1 (sub_pos.2 hpq), mul_pos hq (sub_pos.2 hb),
      mul_pos hb1 hq]
  intro h0
  rw [h0, mul_zero] at key
  rcases mul_eq_zero.1 key.symm with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact (mul_pos hB hq).ne' h
    · exact hM.ne' h
  · exact hD h

theorem k0fc5_Hf60 {a1 b1 c1 p q mu A B C : ℝ} (N : K0fc5Num a1 b1 c1 p q mu A B C)
    (hD : A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1) ≠ 0) :
    k0fc5_Hf a1 b1 c1 p q mu A B C 6 0 ≠ 0 := by
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA, hB, hC, hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  have key : (a1 - 1) * k0fc5_Hf a1 b1 c1 p q mu A B C 6 0 =
      -(B * b1 * q) * (A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1)) := by
    unfold k0fc5_Hf
    simp [k0fc_cA, k0fc_cB, k0fc_cC]
    linear_combination (-B * b1 ^ 2 - C * a1 * c1 + C * a1 - C * c1 ^ 2 + 2 * C * c1 - C) * hP
  intro h0
  rw [h0, mul_zero] at key
  rcases mul_eq_zero.1 key.symm with h | h
  · exact (mul_pos (mul_pos hB hb1) hq).ne' (by linarith)
  · exact hD h


/-! ### The six cases -/

set_option hygiene false in
macro "k0fc5_injt" : tactic => `(tactic| (
  intro i k hik
  rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;>
  rcases k0fc_zcases5 k with rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl hik
  | (left; intro h
     simp [k0fc5_Z0, k0fc5_Z1, k0fc5_rim, k0fc_cA, k0fc_cB, k0fc_cC, k0fc5_s0, k0fc5_s1, k0fc5_s2,
       k0fc5_s3, k0fc5_s4, -mul_eq_zero] at h <;> linarith)
  | exact n01 | exact n10 | exact n25 | exact n52 | exact n46 | exact n64 | exact n50 | exact n05
  | exact n51 | exact n15))

set_option hygiene false in
macro "k0fc5_sdt" : tactic => `(tactic| (
  intro j hjc hja hja1
  rcases k0fc_zcases5 j with rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hjc | exact absurd rfl hja | exact absurd (by decide) hja1 | k0fc5_okt))

section Cases

variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
  {a1 b1 c1 p q mu A B C : ℝ}
  (hA : ⟪x 0 - x 4, x 0 - x 4⟫ = A) (hB : ⟪x 3 - x 4, x 3 - x 4⟫ = B)
  (hC : ⟪x 6 - x 4, x 6 - x 4⟫ = C)
  (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
  (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
  (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4)) (N : K0fc5Num a1 b1 c1 p q mu A B C)
include h3 hA hB hC h1 h5 h2 N

set_option maxHeartbeats 4000000 in
theorem k0fc5_C1 (hc : c1 < 1) (hE : A * p < B * q)
    (hH12 : k0fc5_Hf a1 b1 c1 p q mu A B C 2 3 ≠ 0) : Gen.AnyFaceChord F := by
  have N0 := N
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA', hB', hC', hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  obtain ⟨zf1, zf2, zf3, zf4, zf5⟩ := k0fc5_zf N0
  have hmu0 : 0 < mu := by linarith
  have hDl := k0fc5_Dlt N0 hc
  have n01 := k0fc5_ne01 N0 hDl.ne
  have n10 := k0fc5_neok_flip n01
  have far := (k0fc5_far F h1 h5 h2 hmu0 hp hq hKB).1 hc
  k0fc5_prep
  refine k0fc5_mid F h3 hA hB hC h1 h5 h2 N0 (M := 2) (R := 4) (σ := 1) (Or.inl ⟨rfl, rfl, rfl, hc⟩)
    0 2 2 (by decide) (by decide) (Or.inl rfl) ?_
    (fun i k => (i = 3 ∧ k = 2) ∨ (i = 4 ∧ k = 2) ∨ (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 1)) ?_ ?_ ?_ ?_ ?_
  · k0fc5_sdt
  · intro i k h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> k0fc5_okt
  · intro zz h
    exact k0fc5_zs_02R zz (h 3 2 (Or.inl ⟨rfl, rfl⟩)) (h 4 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (h 0 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (h 2 1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · k0fc5_injt
  · intro v hv hvw
    have hv' : v = 0 ∨ v = 4 ∨ v = 5 := by
      fin_cases v <;> first
        | (left; rfl) | (right; left; rfl) | (right; right; rfl)
        | exact absurd hv (by decide) | exact absurd rfl hvw
    rcases hv' with rfl | rfl | rfl
    · exact far.1
    · exact far.2.1
    · exact far.2.2
  · exact k0fc5_hoff_of F h3 hA hB hC h1 h5 h2 hmu0 2 3 hH12

set_option maxHeartbeats 4000000 in
theorem k0fc5_C2 (hc : 1 < c1) (hE : A * p < B * q)
    (hD : A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1) < 0) : Gen.AnyFaceChord F := by
  have N0 := N
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA', hB', hC', hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  obtain ⟨zf1, zf2, zf3, zf4, zf5⟩ := k0fc5_zf N0
  have hmu0 : 0 < mu := by linarith
  have n01 := k0fc5_ne01 N0 hD.ne
  have n10 := k0fc5_neok_flip n01
  have n52 := k0fc5_ne52 N0 hc.ne'
  have n25 := k0fc5_neok_flip n52
  have far := (k0fc5_far F h1 h5 h2 hmu0 hp hq hKB).2 hc
  k0fc5_prep
  refine k0fc5_mid F h3 hA hB hC h1 h5 h2 N0 (M := 2) (R := 5) (σ := 1)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc⟩))
    0 4 4 (by decide) (by decide) (Or.inr rfl) ?_
    (fun i k => (i = 0 ∧ k = 4) ∨ (i = 4 ∧ k = 1) ∨ (i = 4 ∧ k = 2) ∨ (i = 4 ∧ k = 3)) ?_ ?_ ?_ ?_ ?_
  · k0fc5_sdt
  · intro i k h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> k0fc5_okt
  · intro zz h
    exact k0fc5_zs_04R zz (h 0 4 (Or.inl ⟨rfl, rfl⟩)) (h 4 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (h 4 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (h 4 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · k0fc5_injt
  · intro v hv hvw
    have hv' : v = 3 ∨ v = 4 ∨ v = 5 := by
      fin_cases v <;> first
        | (left; rfl) | (right; left; rfl) | (right; right; rfl)
        | exact absurd hv (by decide) | exact absurd rfl hvw
    rcases hv' with rfl | rfl | rfl
    · exact far.1
    · exact far.2.1
    · exact far.2.2
  · exact k0fc5_hoff_of F h3 hA hB hC h1 h5 h2 hmu0 2 0 (k0fc5_Hf20 N0 hE hD.ne)

set_option maxHeartbeats 4000000 in
theorem k0fc5_C3 (hc : 1 < c1) (hE : A * p < B * q)
    (hD : 0 < A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1)) : Gen.AnyFaceChord F := by
  have N0 := N
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA', hB', hC', hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  obtain ⟨zf1, zf2, zf3, zf4, zf5⟩ := k0fc5_zf N0
  have hmu0 : 0 < mu := by linarith
  have n01 := k0fc5_ne01 N0 hD.ne'
  have n10 := k0fc5_neok_flip n01
  have n52 := k0fc5_ne52 N0 hc.ne'
  have n25 := k0fc5_neok_flip n52
  have far := (k0fc5_far F h1 h5 h2 hmu0 hp hq hKB).2 hc
  k0fc5_prep
  refine k0fc5_mid F h3 hA hB hC h1 h5 h2 N0 (M := 2) (R := 5) (σ := 1)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc⟩))
    3 0 4 (by decide) (by decide) (Or.inr rfl) ?_
    (fun i k => (i = 0 ∧ k = 1) ∨ (i = 0 ∧ k = 2) ∨ (i = 0 ∧ k = 3) ∨ (i = 4 ∧ k = 0)) ?_ ?_ ?_ ?_ ?_
  · k0fc5_sdt
  · intro i k h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> k0fc5_okt
  · intro zz h
    exact k0fc5_zs_30L zz (h 0 1 (Or.inl ⟨rfl, rfl⟩)) (h 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (h 0 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (h 4 0 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · k0fc5_injt
  · intro v hv hvw
    have hv' : v = 3 ∨ v = 4 ∨ v = 5 := by
      fin_cases v <;> first
        | (left; rfl) | (right; left; rfl) | (right; right; rfl)
        | exact absurd hv (by decide) | exact absurd rfl hvw
    rcases hv' with rfl | rfl | rfl
    · exact far.1
    · exact far.2.1
    · exact far.2.2
  · exact k0fc5_hoff_of F h3 hA hB hC h1 h5 h2 hmu0 2 0 (k0fc5_Hf20 N0 hE hD.ne')

set_option maxHeartbeats 4000000 in
theorem k0fc5_C4 (hc : c1 < 1) (hE : B * q < A * p)
    (hH16 : k0fc5_Hf a1 b1 c1 p q mu A B C 6 3 ≠ 0)
    (hT : ¬ (A * p * p + B * q * q = A * p ∧
      A * (p - a1) = A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1))) : Gen.AnyFaceChord F := by
  have N0 := N
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA', hB', hC', hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  obtain ⟨zf1, zf2, zf3, zf4, zf5⟩ := k0fc5_zf N0
  have hmu0 : 0 < mu := by linarith
  have hDl := k0fc5_Dlt N0 hc
  have n01 := k0fc5_ne01 N0 hDl.ne
  have n10 := k0fc5_neok_flip n01
  have n50 := k0fc5_ne50 N0 hc
  have n05 := k0fc5_neok_flip n50
  have n51 := k0fc5_ne51 N0 hT
  have n15 := k0fc5_neok_flip n51
  have far := (k0fc5_far F h1 h5 h2 hmu0 hp hq hKB).1 hc
  k0fc5_prep
  refine k0fc5_mid F h3 hA hB hC h1 h5 h2 N0 (M := 6) (R := 5) (σ := -1)
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc⟩)))
    0 2 2 (by decide) (by decide) (Or.inl rfl) ?_
    (fun i k => (i = 2 ∧ k = 3) ∨ (i = 2 ∧ k = 4) ∨ (i = 2 ∧ k = 0) ∨ (i = 1 ∧ k = 2)) ?_ ?_ ?_ ?_ ?_
  · k0fc5_sdt
  · intro i k h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> k0fc5_okt
  · intro zz h
    exact k0fc5_zs_02L zz (h 2 3 (Or.inl ⟨rfl, rfl⟩)) (h 2 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (h 2 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (h 1 2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · k0fc5_injt
  · intro v hv hvw
    have hv' : v = 0 ∨ v = 4 ∨ v = 5 := by
      fin_cases v <;> first
        | (left; rfl) | (right; left; rfl) | (right; right; rfl)
        | exact absurd hv (by decide) | exact absurd rfl hvw
    rcases hv' with rfl | rfl | rfl
    · exact far.1
    · exact far.2.1
    · exact far.2.2
  · exact k0fc5_hoff_of F h3 hA hB hC h1 h5 h2 hmu0 6 3 hH16

set_option maxHeartbeats 4000000 in
theorem k0fc5_C5 (hc : 1 < c1) (hE : B * q < A * p)
    (hD : A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1) < 0) : Gen.AnyFaceChord F := by
  have N0 := N
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA', hB', hC', hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  obtain ⟨zf1, zf2, zf3, zf4, zf5⟩ := k0fc5_zf N0
  have hmu0 : 0 < mu := by linarith
  have n01 := k0fc5_ne01 N0 hD.ne
  have n10 := k0fc5_neok_flip n01
  have n46 := k0fc5_ne46 (a1 := a1) (b1 := b1) (p := p) (q := q) (mu := mu) (A := A) (B := B) hC' hc.ne'
  have n64 := k0fc5_neok_flip n46
  have far := (k0fc5_far F h1 h5 h2 hmu0 hp hq hKB).2 hc
  k0fc5_prep
  refine k0fc5_mid F h3 hA hB hC h1 h5 h2 N0 (M := 6) (R := 4) (σ := -1)
    (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hc⟩)))
    0 4 4 (by decide) (by decide) (Or.inr rfl) ?_
    (fun i k => (i = 4 ∧ k = 0) ∨ (i = 1 ∧ k = 4) ∨ (i = 2 ∧ k = 4) ∨ (i = 3 ∧ k = 4)) ?_ ?_ ?_ ?_ ?_
  · k0fc5_sdt
  · intro i k h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> k0fc5_okt
  · intro zz h
    exact k0fc5_zs_04L zz (h 4 0 (Or.inl ⟨rfl, rfl⟩)) (h 1 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (h 2 4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (h 3 4 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · k0fc5_injt
  · intro v hv hvw
    have hv' : v = 3 ∨ v = 4 ∨ v = 5 := by
      fin_cases v <;> first
        | (left; rfl) | (right; left; rfl) | (right; right; rfl)
        | exact absurd hv (by decide) | exact absurd rfl hvw
    rcases hv' with rfl | rfl | rfl
    · exact far.1
    · exact far.2.1
    · exact far.2.2
  · exact k0fc5_hoff_of F h3 hA hB hC h1 h5 h2 hmu0 6 0 (k0fc5_Hf60 N0 hD.ne)

set_option maxHeartbeats 4000000 in
theorem k0fc5_C6 (hc : 1 < c1) (hE : B * q < A * p)
    (hD : 0 < A * a1 * (a1 - 1) + B * b1 ^ 2 + C * c1 * (c1 - 1)) : Gen.AnyFaceChord F := by
  have N0 := N
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA', hB', hC', hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  obtain ⟨zf1, zf2, zf3, zf4, zf5⟩ := k0fc5_zf N0
  have hmu0 : 0 < mu := by linarith
  have n01 := k0fc5_ne01 N0 hD.ne'
  have n10 := k0fc5_neok_flip n01
  have n46 := k0fc5_ne46 (a1 := a1) (b1 := b1) (p := p) (q := q) (mu := mu) (A := A) (B := B) hC' hc.ne'
  have n64 := k0fc5_neok_flip n46
  have far := (k0fc5_far F h1 h5 h2 hmu0 hp hq hKB).2 hc
  k0fc5_prep
  refine k0fc5_mid F h3 hA hB hC h1 h5 h2 N0 (M := 6) (R := 4) (σ := -1)
    (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hc⟩)))
    3 0 4 (by decide) (by decide) (Or.inr rfl) ?_
    (fun i k => (i = 1 ∧ k = 0) ∨ (i = 2 ∧ k = 0) ∨ (i = 3 ∧ k = 0) ∨ (i = 0 ∧ k = 4)) ?_ ?_ ?_ ?_ ?_
  · k0fc5_sdt
  · intro i k h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> k0fc5_okt
  · intro zz h
    exact k0fc5_zs_30R zz (h 1 0 (Or.inl ⟨rfl, rfl⟩)) (h 2 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (h 3 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (h 0 4 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · k0fc5_injt
  · intro v hv hvw
    have hv' : v = 3 ∨ v = 4 ∨ v = 5 := by
      fin_cases v <;> first
        | (left; rfl) | (right; left; rfl) | (right; right; rfl)
        | exact absurd hv (by decide) | exact absurd rfl hvw
    rcases hv' with rfl | rfl | rfl
    · exact far.1
    · exact far.2.1
    · exact far.2.2
  · exact k0fc5_hoff_of F h3 hA hB hC h1 h5 h2 hmu0 6 0 (k0fc5_Hf60 N0 hD.ne')

end Cases

/-! ### The assembly -/

set_option maxHeartbeats 4000000 in
/-- **FC5.**  The facet-5 (`126`) face chord on the view `(x5 - x4) + e (x1 - x6)` closes every point of
the `g = 1`, `P01 = 0` stratum of the K0 G1 tie, off the tie strata listed in the first disjunct
(`E = A p - B q`, `D = A a1 (a1 - 1) + B b1^2 + C c1 (c1 - 1)`, `A B C = vmA x, vmB x, vmC x`;
the two `hoff` polynomials are the facet-5 chord conditions of the chords `1-2` and `1-6` at the vertex 3;
the last literal is the coincidence `z5 = z1` of the depths at `S = A p`). -/
theorem k0G1_T1_fc5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hg : vmGa x = 1)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hP : vmA x * p * (1 - a1) - vmB x * b1 * q = 0) :
    (vmA x * p - vmB x * q = 0 ∨ c1 = 1 ∨
      (vmA x * a1 * (a1 - 1) + vmB x * b1 ^ 2 + vmC x * c1 * (c1 - 1) = 0 ∧ 1 < c1) ∨
      (c1 < 1 ∧
        (-(vmA x * vmB x * a1 ^ 2 * b2 * q) + vmA x * vmB x * a1 ^ 2 * q +
            2 * (vmA x * vmB x * a1 * b1 * a2 * q) - vmA x * vmB x * a1 * b1 * p -
            vmA x * vmB x * a1 * a2 * q - vmA x * vmB x * b1 ^ 2 * a2 * p +
            vmA x * vmB x * b1 * a2 * p + vmA x * vmC x * a1 * c1 * p - vmA x * vmC x * a1 * p -
            vmA x * vmC x * c1 ^ 2 * a2 * p + vmA x * vmC x * c1 * a2 * p +
            vmB x * vmC x * b1 * c1 * q - vmB x * vmC x * b1 * q - vmB x * vmC x * c1 ^ 2 * b2 * q +
            vmB x * vmC x * c1 ^ 2 * q + vmB x * vmC x * c1 * b2 * q - 2 * (vmB x * vmC x * c1 * q) +
            vmB x * vmC x * q = 0 ∨
          vmA x * vmB x * a1 ^ 2 * q - vmA x * vmB x * a1 * b1 * p + vmA x * vmC x * a1 * c1 * p -
            vmA x * vmC x * a1 * p + vmB x * vmC x * b1 * c1 * q - vmB x * vmC x * b1 * q +
            vmB x * vmC x * c1 ^ 2 * q - 2 * (vmB x * vmC x * c1 * q) + vmB x * vmC x * q = 0)) ∨
      (c1 < 1 ∧ vmB x * q < vmA x * p ∧ vmA x * p ^ 2 + vmB x * q ^ 2 = vmA x * p ∧
        vmA x * (p - a1) = vmA x * a1 * (a1 - 1) + vmB x * b1 ^ 2 + vmC x * c1 * (c1 - 1))) ∨
    Gen.AnyFaceChord F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨hAp, hBp, hCp⟩ := vm_ABC_pos F
  obtain ⟨hq1, hp1, hpq⟩ := k0ws_pq h3 hα hβ hx5 hdec hs ht ht1 hs1
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hg1 : g = 1 := by rw [← hGa]; exact hg
  have h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2, hg1]; module
  have hmu' : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2]; module
  have hDKe := k0_mu_DK F hmu'
  have hmu1 : 1 ≤ mu := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) hB3]
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, -, hK, hKB, hH, -⟩ := k0g1f_facts F hx1 hx5 h2
  have hPe : vmA x * p * (1 - a1) = vmB x * b1 * q := by linarith
  have ha11 : a1 < 1 := by
    by_contra h; push Not at h
    simp only [vmA, vmB] at hPe hAp hBp
    nlinarith [mul_nonneg (mul_pos hAp hp).le (sub_nonneg.2 h), mul_pos (mul_pos hBp pb1) hq]
  have N : K0fc5Num a1 b1 c1 p q mu (vmA x) (vmB x) (vmC x) :=
    ⟨ha1, hb1, hc1, hp, hq, hmu1, hAp, hBp, hCp, hq1, hpq, hK, hKB, hH, hPe, ha11⟩
  subst ha2 hb2
  have hHf23 : k0fc5_Hf a1 b1 c1 p q mu (vmA x) (vmB x) (vmC x) 2 3 =
      -(vmA x * vmB x * a1 ^ 2 * (mu * q) * q) + vmA x * vmB x * a1 ^ 2 * q +
            2 * (vmA x * vmB x * a1 * b1 * (mu * p) * q) - vmA x * vmB x * a1 * b1 * p -
            vmA x * vmB x * a1 * (mu * p) * q - vmA x * vmB x * b1 ^ 2 * (mu * p) * p +
            vmA x * vmB x * b1 * (mu * p) * p + vmA x * vmC x * a1 * c1 * p - vmA x * vmC x * a1 * p -
            vmA x * vmC x * c1 ^ 2 * (mu * p) * p + vmA x * vmC x * c1 * (mu * p) * p +
            vmB x * vmC x * b1 * c1 * q - vmB x * vmC x * b1 * q - vmB x * vmC x * c1 ^ 2 * (mu * q) * q +
            vmB x * vmC x * c1 ^ 2 * q + vmB x * vmC x * c1 * (mu * q) * q - 2 * (vmB x * vmC x * c1 * q) +
            vmB x * vmC x * q := by
    simp [k0fc5_Hf, k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have hHf63 : k0fc5_Hf a1 b1 c1 p q mu (vmA x) (vmB x) (vmC x) 6 3 =
      vmA x * vmB x * a1 ^ 2 * q - vmA x * vmB x * a1 * b1 * p + vmA x * vmC x * a1 * c1 * p -
            vmA x * vmC x * a1 * p + vmB x * vmC x * b1 * c1 * q - vmB x * vmC x * b1 * q +
            vmB x * vmC x * c1 ^ 2 * q - 2 * (vmB x * vmC x * c1 * q) + vmB x * vmC x * q := by
    simp [k0fc5_Hf, k0fc_cA, k0fc_cB, k0fc_cC]; ring
  by_cases hE0 : vmA x * p - vmB x * q = 0
  · exact Or.inl (Or.inl hE0)
  by_cases hc10 : c1 = 1
  · exact Or.inl (Or.inr (Or.inl hc10))
  rcases lt_or_gt_of_ne hE0 with hE | hE
  · rcases lt_or_gt_of_ne hc10 with hc' | hc'
    · by_cases hH0 : k0fc5_Hf a1 b1 c1 p q mu (vmA x) (vmB x) (vmC x) 2 3 = 0
      · refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc', Or.inl ?_⟩))))
        rw [hHf23] at hH0; exact hH0
      · exact Or.inr (k0fc5_C1 F h3 (A := vmA x) (B := vmB x) (C := vmC x) rfl rfl rfl hx1 hx5 h2 N hc' (by linarith) hH0)
    · by_cases hD0 : vmA x * a1 * (a1 - 1) + vmB x * b1 ^ 2 + vmC x * c1 * (c1 - 1) = 0
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hD0, hc'⟩)))
      · rcases lt_or_gt_of_ne hD0 with hD1 | hD1
        · exact Or.inr (k0fc5_C2 F h3 (A := vmA x) (B := vmB x) (C := vmC x) rfl rfl rfl hx1 hx5 h2 N hc' (by linarith) hD1)
        · exact Or.inr (k0fc5_C3 F h3 (A := vmA x) (B := vmB x) (C := vmC x) rfl rfl rfl hx1 hx5 h2 N hc' (by linarith) hD1)
  · rcases lt_or_gt_of_ne hc10 with hc' | hc'
    · by_cases hH0 : k0fc5_Hf a1 b1 c1 p q mu (vmA x) (vmB x) (vmC x) 6 3 = 0
      · refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc', Or.inr ?_⟩))))
        rw [hHf63] at hH0; exact hH0
      · by_cases hT : vmA x * p ^ 2 + vmB x * q ^ 2 = vmA x * p ∧
          vmA x * (p - a1) = vmA x * a1 * (a1 - 1) + vmB x * b1 ^ 2 + vmC x * c1 * (c1 - 1)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc', by linarith, hT.1, hT.2⟩))))
        · exact Or.inr (k0fc5_C4 F h3 (A := vmA x) (B := vmB x) (C := vmC x) rfl rfl rfl hx1 hx5 h2 N hc' (by linarith) hH0
            (fun hh => hT ⟨by linarith [hh.1], hh.2⟩))
    · by_cases hD0 : vmA x * a1 * (a1 - 1) + vmB x * b1 ^ 2 + vmC x * c1 * (c1 - 1) = 0
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hD0, hc'⟩)))
      · rcases lt_or_gt_of_ne hD0 with hD1 | hD1
        · exact Or.inr (k0fc5_C5 F h3 (A := vmA x) (B := vmB x) (C := vmC x) rfl rfl rfl hx1 hx5 h2 N hc' (by linarith) hD1)
        · exact Or.inr (k0fc5_C6 F h3 (A := vmA x) (B := vmB x) (C := vmC x) rfl rfl rfl hx1 hx5 h2 N hc' (by linarith) hD1)

end Minimality.T24.K0fc
