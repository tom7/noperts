module

public import Minimality.Type24OffOB1K0G1FC5

/-!
# Type24OffOB1K0G1FC5a

K0 G1 g = 1, P01 = 0 FC5 tie closers. k0g1_fc5a (finite-e facet-5 chord, rim 1 6 3 5 0, on E = 0 with c1 < 1 and Psi > 0, via k0fa_fin), lexAny_of_L36tA / A0 / tB (edge-36 letters L36' with levels x3 - x6, x5 - x1, x0 - x3, F0g < 0, = 0, > 0), k0g1_T5_K / k0g1_T5_absurd / k0g1_K_of_Z (T5 needs K = B q^2 - A p (1 - p) = 0; K > 0 from Z = mu K - B q >= 0).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc
namespace Minimality.T24.K0fc

theorem k0g1_T5_K {A B p q : ℝ} (h : A * p ^ 2 + B * q ^ 2 = A * p) : B * q ^ 2 - A * p * (1 - p) = 0 := by
  linear_combination h

theorem k0g1_T5_absurd {A B p q : ℝ} (hK : 0 < B * q ^ 2 - A * p * (1 - p))
    (h : A * p ^ 2 + B * q ^ 2 = A * p) : False := by
  have := k0g1_T5_K h; linarith

/-- Z = mu K - B q -/
theorem k0g1_K_of_Z {A B p q mu Z : ℝ} (hmu : 0 < mu) (hB : 0 < B) (hq : 0 < q)
    (hZ : Z = mu * (B * q ^ 2 - A * p * (1 - p)) - B * q) (h0 : 0 ≤ Z) :
    0 < B * q ^ 2 - A * p * (1 - p) := by
  by_contra h; push Not at h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hmu.le h, mul_pos hB hq]

def k0fa_L : Fin 3 → Lev := ![.pair 3 6, .pair 5 1, .pair 0 3]
def k0fa_cA : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def k0fa_cB : ZMod 5 → Fin 7 := ![0, 1, 2, 6, 4]

theorem k0fa_okA : viewOK k0fa_L k0fa_cA {2, 3, 6, 7, 8} {0, 1, 4, 5}
    [(0, 0, .neg), (2, 0, .pos), (7, 1, .pos), (8, 1, .pos)]
    [[(2, 0, 0, .neg)], [(6, 2, 0, .neg)], [(4, 6, 0, .pos)], [(0, 4, 0, .zero)], [(0, 4, 1, .neg)]] [] [] = true := by decide
theorem k0fa_okA0 : viewOK k0fa_L k0fa_cA {2, 3, 6, 7, 8} {0, 1, 4, 5}
    [(0, 0, .zero), (0, 1, .neg), (2, 0, .pos), (7, 1, .pos), (8, 1, .pos)]
    [[(2, 0, 0, .neg)], [(6, 2, 0, .neg)], [(4, 6, 0, .pos)], [(0, 4, 0, .zero)], [(0, 4, 1, .neg)]] [] [] = true := by decide
theorem k0fa_okB : viewOK k0fa_L k0fa_cB {0, 2, 3, 6, 7, 8} {1, 4, 5}
    [(0, 0, .pos), (2, 0, .pos), (7, 1, .pos), (8, 1, .pos)]
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(6, 2, 0, .neg)], [(4, 6, 0, .pos)], [(0, 4, 0, .zero)], [(0, 4, 1, .neg)]] [] [] = true := by decide

variable {x : Fin 7 → ℝ³}

/-- L36' (levels x3 - x6, x5 - x1, x0 - x3), F0g < 0, cycle 0 2 6 4. -/
theorem lexAny_of_L36tA (F : S0xFac 9 s0x_S24 x) (h0 : ⟪F.N 0, x 3 - x 6⟫ < 0)
    (h2 : 0 < ⟪F.N 2, x 3 - x 6⟫) (h7 : 0 < ⟪F.N 7, x 5 - x 1⟫) (h8 : 0 < ⟪F.N 8, x 5 - x 1⟫)
    (r20 : ⟪x 2 - x 0, x 3 - x 6⟫ < 0) (r62 : ⟪x 6 - x 2, x 3 - x 6⟫ < 0)
    (r46 : 0 < ⟪x 4 - x 6, x 3 - x 6⟫) (r04 : ⟪x 0 - x 4, x 3 - x 6⟫ = 0)
    (r04' : ⟪x 0 - x 4, x 5 - x 1⟫ < 0) : Gen.LexAny F :=
  lexAny_of_view F k0fa_L ![0, 0, 0] k0fa_cA {2, 3, 6, 7, 8} {0, 1, 4, 5}
    [(0, 0, .neg), (2, 0, .pos), (7, 1, .pos), (8, 1, .pos)] ⟨h0, h2, h7, h8⟩
    [[(2, 0, 0, .neg)], [(6, 2, 0, .neg)], [(4, 6, 0, .pos)], [(0, 4, 0, .zero)], [(0, 4, 1, .neg)]]
    ⟨k0e36_negl _ _ _ r20, k0e36_negl _ _ _ r62, k0r4z_pos _ _ _ r46, k0r4z_zero _ _ _ r04,
      k0e36_negl _ _ _ r04'⟩ [] trivial [] trivial k0fa_okA

/-- L36', F0g = 0 (facet 0 vanishes at level 0, negative at level 1), cycle 0 2 6 4. -/
theorem lexAny_of_L36tA0 (F : S0xFac 9 s0x_S24 x) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0)
    (h0' : ⟪F.N 0, x 5 - x 1⟫ < 0)
    (h2 : 0 < ⟪F.N 2, x 3 - x 6⟫) (h7 : 0 < ⟪F.N 7, x 5 - x 1⟫) (h8 : 0 < ⟪F.N 8, x 5 - x 1⟫)
    (r20 : ⟪x 2 - x 0, x 3 - x 6⟫ < 0) (r62 : ⟪x 6 - x 2, x 3 - x 6⟫ < 0)
    (r46 : 0 < ⟪x 4 - x 6, x 3 - x 6⟫) (r04 : ⟪x 0 - x 4, x 3 - x 6⟫ = 0)
    (r04' : ⟪x 0 - x 4, x 5 - x 1⟫ < 0) : Gen.LexAny F :=
  lexAny_of_view F k0fa_L ![0, 0, 0] k0fa_cA {2, 3, 6, 7, 8} {0, 1, 4, 5}
    [(0, 0, .zero), (0, 1, .neg), (2, 0, .pos), (7, 1, .pos), (8, 1, .pos)] ⟨h0, h0', h2, h7, h8⟩
    [[(2, 0, 0, .neg)], [(6, 2, 0, .neg)], [(4, 6, 0, .pos)], [(0, 4, 0, .zero)], [(0, 4, 1, .neg)]]
    ⟨k0e36_negl _ _ _ r20, k0e36_negl _ _ _ r62, k0r4z_pos _ _ _ r46, k0r4z_zero _ _ _ r04,
      k0e36_negl _ _ _ r04'⟩ [] trivial [] trivial k0fa_okA0

/-- L36', F0g > 0, cycle 0 1 2 6 4. -/
theorem lexAny_of_L36tB (F : S0xFac 9 s0x_S24 x) (h0 : 0 < ⟪F.N 0, x 3 - x 6⟫)
    (h2 : 0 < ⟪F.N 2, x 3 - x 6⟫) (h7 : 0 < ⟪F.N 7, x 5 - x 1⟫) (h8 : 0 < ⟪F.N 8, x 5 - x 1⟫)
    (r10 : ⟪x 1 - x 0, x 3 - x 6⟫ < 0) (r21 : ⟪x 2 - x 1, x 3 - x 6⟫ < 0)
    (r62 : ⟪x 6 - x 2, x 3 - x 6⟫ < 0)
    (r46 : 0 < ⟪x 4 - x 6, x 3 - x 6⟫) (r04 : ⟪x 0 - x 4, x 3 - x 6⟫ = 0)
    (r04' : ⟪x 0 - x 4, x 5 - x 1⟫ < 0) : Gen.LexAny F :=
  lexAny_of_view F k0fa_L ![0, 0, 0] k0fa_cB {0, 2, 3, 6, 7, 8} {1, 4, 5}
    [(0, 0, .pos), (2, 0, .pos), (7, 1, .pos), (8, 1, .pos)] ⟨h0, h2, h7, h8⟩
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(6, 2, 0, .neg)], [(4, 6, 0, .pos)], [(0, 4, 0, .zero)],
      [(0, 4, 1, .neg)]]
    ⟨k0e36_negl _ _ _ r10, k0e36_negl _ _ _ r21, k0e36_negl _ _ _ r62, k0r4z_pos _ _ _ r46,
      k0r4z_zero _ _ _ r04, k0e36_negl _ _ _ r04'⟩ [] trivial [] trivial k0fa_okB


/-! ### FC5a: finite-e facet-5 chord on the tie E = 0, rim (1, 6, 3, 5, 0) -/

theorem k0fa_zs31 (zz : ZMod 5 → ℝ) (h12 : zz 1 < zz 2) (h13 : zz 1 < zz 3) (h41 : zz 4 < zz 1)
    (h01 : zz 0 < zz 1) : k0fc5_ZSep zz 3 1 := by
  left
  have hv : ((3 : ZMod 5) - 1).val = 2 := by decide
  rw [hv]
  refine ⟨fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · interval_cases s <;> first | exact h12 | exact h13
  · interval_cases s <;> first | exact h41 | exact h01

def k0fa_z (a1 b1 c1 p q mu A B C e : ℝ) (w : Fin 7) : ℝ :=
  k0fc5_Z0 a1 b1 p q mu A B w + e * k0fc5_Z1 a1 b1 c1 p q mu A B C w

set_option maxHeartbeats 4000000 in
theorem k0fa_fin {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    {a1 b1 c1 p q mu A B C e : ℝ}
    (hA : ⟪x 0 - x 4, x 0 - x 4⟫ = A) (hB : ⟪x 3 - x 4, x 3 - x 4⟫ = B)
    (hC : ⟪x 6 - x 4, x 6 - x 4⟫ = C)
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4)) (hmu0 : 0 < mu)
    (he : e < 0) (hme : 0 < 1 + mu * e)
    (hr1 : ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
      k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 i) (k0fc5_rim 6 5 (i + 1)) (k0fc5_rim 6 5 j) < 0)
    (hr2 : ∀ q' : Fin 7, q' ∉ s0x_S24 5 → (∀ j, q' ≠ k0fc5_rim 6 5 j) → ∀ i : ZMod 5,
      k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 i) (k0fc5_rim 6 5 (i + 1)) q' < 0)
    (hsd : ∀ j : ZMod 5, j ≠ 1 → j ≠ 3 → j ≠ 3 + 1 →
      0 < k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 j) -
        k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 1))
    (hZL : ∀ i k : ZMod 5, ((i = 1 ∧ k = 2) ∨ (i = 1 ∧ k = 3) ∨ (i = 4 ∧ k = 1) ∨ (i = 0 ∧ k = 1)) →
      k0fa_z a1 b1 c1 p q mu A B C e (k0fc5_rim 6 5 i) < k0fa_z a1 b1 c1 p q mu A B C e (k0fc5_rim 6 5 k))
    (hNe : ∀ i k : ZMod 5, i ≠ k →
      k0fa_z a1 b1 c1 p q mu A B C e (k0fc5_rim 6 5 k) ≠ k0fa_z a1 b1 c1 p q mu A B C e (k0fc5_rim 6 5 i))
    (hfar : ∀ v : Fin 7, v ∉ s0x_S24 5 → v ≠ k0fc5_rim 6 5 2 →
      F.f 5 (x (k0fc5_rim 6 5 2)) < F.f 5 (x v))
    (hoff : ⟪F.N 5, cross (x 6 - x 1) (x (k0fc5_rim 6 5 2) - x 1)⟫ ≠ 0) :
    Gen.AnyFaceChord F := by
  have hMor : (6 : Fin 7) = 2 ∨ (6 : Fin 7) = 6 := Or.inr rfl
  have hRor : (5 : Fin 7) = 4 ∨ (5 : Fin 7) = 5 := Or.inr rfl
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have h3' := h3
  obtain ⟨h03, h06, h36⟩ := h3
  obtain ⟨hφ4, hφ5, -, -⟩ := k0fc5_phi F h1 h5 h2 hmu0
  have hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [h2, h5]; module
  have hv := k0fc_hv_all (x := x) a1 b1 c1 (mu * p) (mu * q) 1 p q h1 hx2 h5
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
  refine ⟨5, u, 5, inferInstance, k0fc5_rim 6 5, 0, 2,
    -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4), hNu, by decide, ?_, ?_, neg_ne_zero.2 hD,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl hoff⟩
  · show (1 : Fin 7) ∈ s0x_S24 5
    decide
  · show (6 : Fin 7) ∈ s0x_S24 5
    decide
  · intro i j hj1 hj2
    exact k0g1f_tri_neg (k0fc_cA a1 (mu * p) p) (k0fc_cB b1 (mu * q) q) (k0fc_cC c1 1) hv hD _ _ _ u hu'
      _ _ _ (hr1 i j hj1 hj2)
  · intro q' hq' hqr i
    exact k0g1f_tri_neg (k0fc_cA a1 (mu * p) p) (k0fc_cB b1 (mu * q) q) (k0fc_cC c1 1) hv hD _ _ _ u hu'
      _ _ _ (hr2 q' hq' hqr i)
  · exact k0fc5_chord hmu0 h2 hu (Or.inr ⟨rfl, he, hme⟩)
  · intro i k hik
    by_contra hne
    have hne' : i ≠ k := fun h => hne (by rw [h])
    apply hNe i k hne'
    unfold k0fa_z
    have h1' := zval (k0fc5_rim 6 5 i)
    have h2' := zval (k0fc5_rim 6 5 k)
    have h3'' : ⟪x (k0fc5_rim 6 5 i), u⟫ = ⟪x (k0fc5_rim 6 5 k), u⟫ := hik
    linarith
  · right
    refine ⟨3, 1, ?_, ?_⟩
    · intro j hjc
      have hWc : k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 1) < 0 :=
        hr1 3 1 (by decide) (by decide)
      have e1 : det3 (x (k0fc5_rim 6 5 (3 + 1)) - x (k0fc5_rim 6 5 3))
          (x (k0fc5_rim 6 5 j) - x (k0fc5_rim 6 5 1)) u =
          det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) *
            (k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 j) -
              k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 1)) := by
        rw [show x (k0fc5_rim 6 5 j) - x (k0fc5_rim 6 5 1) =
          (x (k0fc5_rim 6 5 j) - x (k0fc5_rim 6 5 3)) - (x (k0fc5_rim 6 5 1) - x (k0fc5_rim 6 5 3))
          by abel, k0fc5_det_sub, hdet, hdet]; ring
      have hjw : (k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 j) -
          k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 1)) *
          k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 1) < 0 := by
        by_cases hja : j = 3
        · rw [hja]
          have z0 : k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1))
              (k0fc5_rim 6 5 3) = 0 := by unfold k0fc5_We k0g1f_W; ring
          rw [z0]; nlinarith [mul_pos (neg_pos.2 hWc) (neg_pos.2 hWc)]
        by_cases hja1 : j = 3 + 1
        · rw [hja1]
          have z0 : k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1))
              (k0fc5_rim 6 5 (3 + 1)) = 0 := by unfold k0fc5_We k0g1f_W; ring
          rw [z0]; nlinarith [mul_pos (neg_pos.2 hWc) (neg_pos.2 hWc)]
        · exact mul_neg_of_pos_of_neg (hsd j hjc hja hja1) hWc
      rw [e1, hdet (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 1)]
      calc _ = (det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)) *
            ((k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 j) -
              k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 1)) *
              k0fc5_We a1 b1 c1 p q mu e (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 1)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hD2 hjw
    · have hl : ∀ i k : ZMod 5, ((i = 1 ∧ k = 2) ∨ (i = 1 ∧ k = 3) ∨ (i = 4 ∧ k = 1) ∨ (i = 0 ∧ k = 1)) →
          ⟪x (k0fc5_rim 6 5 i), u⟫ < ⟪x (k0fc5_rim 6 5 k), u⟫ := fun i k h => by
        have := hZL i k h
        unfold k0fa_z at this
        rw [zval (k0fc5_rim 6 5 i), zval (k0fc5_rim 6 5 k)]; linarith
      exact k0fa_zs31 (fun i => ⟪x (k0fc5_rim 6 5 i), u⟫) (hl 1 2 (Or.inl ⟨rfl, rfl⟩))
        (hl 1 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (hl 4 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        (hl 0 1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · show (3 : Fin 7) ∉ s0x_S24 5
    decide
  · intro m hmw hm
    exact hfar _ hm (fun h => hmw (k0fc5_rim_inj hMor hRor h))



structure K0faH (a1 c1 p q t : ℝ) : Prop where
  ha1 : 0 < a1
  ha11 : a1 < 1
  hc1 : 0 < c1
  hc : c1 < 1
  hp : 0 < p
  hq : 0 < q
  ht0 : 0 < t
  ht1 : t < 1
  hq1 : 1 < q
  hpq : 1 < p + q
  hpt : 0 < p - t * a1
  hH : 0 < q * (a1 + c1 - 1) - (1 - a1) * p
  hKB : 0 < a1 * q - (1 - a1) * p
  hK : 0 < a1 * q - (1 - a1) * p - c1 * p + p

theorem k0fa_mfacts {a1 c1 p q t : ℝ} (H : K0faH a1 c1 p q t) :
    0 < t * (1 - c1) * (p + q - 1) ∧ 0 < t * p * (1 - c1) ∧ 0 < t * q * (1 - c1) ∧
    0 < c1 * (p + q - t) ∧ 0 < c1 * q * (1 - t) + t * (1 - a1) * (p + q - 1) ∧
    0 < c1 * p * (1 - t) + t * a1 * (p + q - 1) ∧ 0 < p * (1 - t * c1) + t * a1 * (p + q - 1) ∧
    0 < c1 * q - t * (1 - a1) ∧ 0 < q * (1 - t * c1) + t * (1 - a1) * (p + q - 1) := by
  obtain ⟨ha1, ha11, hc1, hc, hp, hq, ht0, ht1, hq1, hpq, hpt, hH, hKB, hK⟩ := H
  have hb1 : 0 < 1 - a1 := by linarith
  have e1 : 0 < 1 - t := by linarith
  refine ⟨mul_pos (mul_pos ht0 (sub_pos.2 hc)) (by linarith), mul_pos (mul_pos ht0 hp) (sub_pos.2 hc),
    mul_pos (mul_pos ht0 hq) (sub_pos.2 hc), mul_pos hc1 (by linarith),
    add_pos (mul_pos (mul_pos hc1 hq) e1) (mul_pos (mul_pos ht0 hb1) (by linarith)),
    add_pos (mul_pos (mul_pos hc1 hp) e1) (mul_pos (mul_pos ht0 ha1) (by linarith)),
    add_pos (mul_pos hp (by nlinarith)) (mul_pos (mul_pos ht0 ha1) (by linarith)), by nlinarith,
    add_pos (mul_pos hq (by nlinarith)) (mul_pos (mul_pos ht0 hb1) (by linarith))⟩

set_option maxHeartbeats 4000000 in
theorem k0fa_hr1 {a1 c1 p q mu t : ℝ} (H : K0faH a1 c1 p q t) :
    ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
      k0fc5_We a1 (1 - a1) c1 p q mu (-t) (k0fc5_rim 6 5 i) (k0fc5_rim 6 5 (i + 1)) (k0fc5_rim 6 5 j) < 0 := by
  obtain ⟨m1, m2, m3, m5, m6, m7, m8, m9, m11⟩ := k0fa_mfacts H
  obtain ⟨ha1, ha11, hc1, hc, hp, hq, ht0, ht1, hq1, hpq, hpt, hH, hKB, hK⟩ := H
  intro i j hj1 hj2
  rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;>
    rcases k0fc_zcases5 j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hj1
    | exact absurd (by decide) hj2
    | (simp [k0fc5_We, k0g1f_W, k0fc5_rim, k0fc_cA, k0fc_cB, k0fc_cC, k0fc5_s0, k0fc5_s1, k0fc5_s2,
        k0fc5_s3, k0fc5_s4, -mul_eq_zero]
       first
       | linarith [m1, m2, m3, hpt, m5, m6, m7, m8, m9, m11, hH, hKB, hK, mul_pos hc1 hq]
       | nlinarith [m1, m2, m3, hpt, m5, m6, m7, m8, m9, m11, hH, hKB, hK, mul_pos hc1 hq])

set_option maxHeartbeats 4000000 in
theorem k0fa_hr2 {a1 c1 p q mu t : ℝ} (H : K0faH a1 c1 p q t) :
    ∀ q' : Fin 7, q' ∉ s0x_S24 5 → (∀ j, q' ≠ k0fc5_rim 6 5 j) → ∀ i : ZMod 5,
      k0fc5_We a1 (1 - a1) c1 p q mu (-t) (k0fc5_rim 6 5 i) (k0fc5_rim 6 5 (i + 1)) q' < 0 := by
  obtain ⟨m1, m2, m3, m5, m6, m7, m8, m9, m11⟩ := k0fa_mfacts H
  obtain ⟨ha1, ha11, hc1, hc, hp, hq, ht0, ht1, hq1, hpq, hpt, hH, hKB, hK⟩ := H
  intro q' hq' hqr i
  have h4 : q' = 4 := by
    fin_cases q' <;> first
      | rfl
      | exact absurd hq' (by decide)
      | exact (hqr 0 rfl).elim
      | exact (hqr 1 rfl).elim
      | exact (hqr 2 rfl).elim
      | exact (hqr 3 rfl).elim
      | exact (hqr 4 rfl).elim
  subst h4
  rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;>
    (simp [k0fc5_We, k0g1f_W, k0fc5_rim, k0fc_cA, k0fc_cB, k0fc_cC, k0fc5_s0, k0fc5_s1, k0fc5_s2,
        k0fc5_s3, k0fc5_s4, -mul_eq_zero]
     first
     | linarith [m1, m2, m3, hpt, m5, m6, m7, m8, m9, m11, hH, hKB, hK, mul_pos hc1 hq]
     | nlinarith [m1, m2, m3, hpt, m5, m6, m7, m8, m9, m11, hH, hKB, hK, mul_pos hc1 hq])

set_option maxHeartbeats 4000000 in
theorem k0fa_hsd {a1 c1 p q mu t : ℝ} (H : K0faH a1 c1 p q t) (hp1 : p ≤ 1) :
    ∀ j : ZMod 5, j ≠ 1 → j ≠ 3 → j ≠ 3 + 1 →
      0 < k0fc5_We a1 (1 - a1) c1 p q mu (-t) (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 j) -
        k0fc5_We a1 (1 - a1) c1 p q mu (-t) (k0fc5_rim 6 5 3) (k0fc5_rim 6 5 (3 + 1)) (k0fc5_rim 6 5 1) := by
  obtain ⟨m1, m2, m3, m5, m6, m7, m8, m9, m11⟩ := k0fa_mfacts H
  obtain ⟨ha1, ha11, hc1, hc, hp, hq, ht0, ht1, hq1, hpq, hpt, hH, hKB, hK⟩ := H
  have hpq' : 0 < p + q - 1 := by linarith
  intro j hj1 hj2 hj3
  rcases k0fc_zcases5 j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hj1
    | exact absurd rfl hj2
    | exact absurd (by decide) hj3
    | (simp [k0fc5_We, k0g1f_W, k0fc5_rim, k0fc_cA, k0fc_cB, k0fc_cC, k0fc5_s0, k0fc5_s1, k0fc5_s2,
        k0fc5_s3, k0fc5_s4, -mul_eq_zero]
       first
       | linarith [m1, m2, m3, hpt, m5, m6, m7, m8, m9, m11, hH, hKB, hK, mul_pos hc1 hq,
           mul_pos hq (sub_pos.2 hc), mul_pos hq (sub_pos.2 ht1),
           mul_pos ht0 (mul_pos hpq' (sub_pos.2 ha11)),
           mul_nonneg (mul_nonneg ht0.le (sub_nonneg.2 hp1)) (sub_nonneg.2 hc.le)]
       | nlinarith [m1, m2, m3, hpt, m5, m6, m7, m8, m9, m11, hH, hKB, hK, mul_pos hc1 hq,
           mul_pos hq (sub_pos.2 hc)])

set_option maxHeartbeats 4000000 in
theorem k0fa_chain {a1 c1 p q mu t A B C : ℝ} (hA' : 0 < A) (hB' : 0 < B)
    (H : K0faH a1 c1 p q t)
    (hP : A * p * (1 - a1) = B * (1 - a1) * q)
    (hDl : A * a1 * (a1 - 1) + B * (1 - a1) ^ 2 + C * c1 * (c1 - 1) < 0)
    (htn : A * p < t * (A * a1 ^ 2 + B * (1 - a1) ^ 2 + C * (1 - c1) ^ 2))
    (hY : t * (B * (1 - a1) + C * (1 - c1)) < B * q) :
    k0fa_z a1 (1 - a1) c1 p q mu A B C (-t) 0 < k0fa_z a1 (1 - a1) c1 p q mu A B C (-t) 1 ∧
    k0fa_z a1 (1 - a1) c1 p q mu A B C (-t) 1 < k0fa_z a1 (1 - a1) c1 p q mu A B C (-t) 6 ∧
    k0fa_z a1 (1 - a1) c1 p q mu A B C (-t) 6 < k0fa_z a1 (1 - a1) c1 p q mu A B C (-t) 3 ∧
    k0fa_z a1 (1 - a1) c1 p q mu A B C (-t) 3 < k0fa_z a1 (1 - a1) c1 p q mu A B C (-t) 5 := by
  obtain ⟨ha1, ha11, hc1, hc, hp, hq, ht0, ht1, hq1, hpq, hpt, hH, hKB, hK⟩ := H
  have hqt : 0 < q - t * (1 - a1) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [k0fa_z, k0fc5_Z0, k0fc5_Z1, k0fc_cA, k0fc_cB, k0fc_cC] <;> simp
  · nlinarith [mul_pos ht0 (neg_pos.2 hDl), hP]
  · nlinarith [hP, htn]
  · nlinarith [hY]
  · nlinarith [mul_pos (mul_pos hA' hp) hpt, mul_pos (mul_pos hB' (sub_pos.2 hq1)) hqt]

set_option maxHeartbeats 4000000 in
theorem k0g1_fc5a {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    {a1 b1 c1 p q mu A B C : ℝ}
    (hA : ⟪x 0 - x 4, x 0 - x 4⟫ = A) (hB : ⟪x 3 - x 4, x 3 - x 4⟫ = B)
    (hC : ⟪x 6 - x 4, x 6 - x 4⟫ = C)
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4))
    (N : K0fc5Num a1 b1 c1 p q mu A B C) (hE : A * p = B * q) (hc : c1 < 1) (hp1 : p ≤ 1)
    (ha : mu * p ≤ a1) (hW : C * (1 - a1) ≤ B * b1)
    (hPsi : A * a1 * b1 < B * b1 ^ 2 + C * (1 - c1) ^ 2)
    (hH16 : k0fc5_Hf a1 b1 c1 p q mu A B C 6 3 ≠ 0) : Gen.AnyFaceChord F := by
  have N0 := N
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hA', hB', hC', hq1, hpq, hK, hKB, hH, hP, ha11⟩ := N
  have hmu0 : 0 < mu := by linarith
  have hDl := k0fc5_Dlt N0 hc
  have far := (k0fc5_far F h1 h5 h2 hmu0 hp hq hKB).1 hc
  have hoff := k0fc5_hoff_of F h3 hA hB hC h1 h5 h2 hmu0 6 3 hH16
  have hb : b1 = 1 - a1 := by
    have h0 : B * q * (b1 - (1 - a1)) = 0 := by linear_combination (1 - a1) * hE - hP
    have := (mul_eq_zero.1 h0).resolve_left (mul_pos hB' (by linarith)).ne'
    linarith
  subst hb
  have hpa : p ≤ a1 := by nlinarith
  have hn16 : 0 < A * a1 ^ 2 + B * (1 - a1) ^ 2 + C * (1 - c1) ^ 2 := by
    have := mul_pos hA' (pow_pos ha1 2); have := mul_pos hC' (pow_pos (sub_pos.2 hc) 2); positivity
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, A * p / (A * a1 ^ 2 + B * (1 - a1) ^ 2 + C * (1 - c1) ^ 2) < t ∧ t < p / a1 := by
    apply _root_.exists_between
    rw [div_lt_div_iff₀ hn16 ha1]
    nlinarith [mul_pos hp (sub_pos.2 hPsi), mul_pos hp hA']
  have ht0 : 0 < t := lt_trans (by positivity) ht1
  have htn : A * p < t * (A * a1 ^ 2 + B * (1 - a1) ^ 2 + C * (1 - c1) ^ 2) := by
    rwa [div_lt_iff₀ hn16] at ht1
  have hta : t * a1 < p := by rwa [lt_div_iff₀ ha1] at ht2
  have ht1' : t < 1 := by nlinarith
  have hmt : mu * t < 1 := by
    have : a1 * (mu * t) < a1 * 1 := by nlinarith [mul_lt_mul_of_pos_left hta hmu0]
    exact lt_of_mul_lt_mul_left this ha1.le
  have hCB : C ≤ B := le_of_mul_le_mul_right hW hb1
  have hqp : 0 < q - p := by linarith
  have hq' : 0 < q - (1 - a1) * (p + q) := by nlinarith
  have hH' : 0 < q * c1 - (1 - a1) * (p + q) := by nlinarith
  have hX0 : p * ((1 - a1) + (1 - c1)) < q * a1 := by
    have : q * (p * ((1 - a1) + (1 - c1))) < q * (q * a1) := by
      nlinarith [mul_pos hqp hq', mul_pos hp hH']
    exact lt_of_mul_lt_mul_left this hq.le
  have hS : 0 < B * (1 - a1) + C * (1 - c1) := by
    have := mul_pos hC' (sub_pos.2 hc); have := mul_pos hB' hb1; linarith
  have hX : p * (B * (1 - a1) + C * (1 - c1)) < B * q * a1 := by
    nlinarith [mul_nonneg (mul_nonneg hp.le (sub_nonneg.2 hCB)) (sub_nonneg.2 hc.le), mul_pos hB' (sub_pos.2 hX0)]
  have hY : t * (B * (1 - a1) + C * (1 - c1)) < B * q := by
    have : a1 * (t * (B * (1 - a1) + C * (1 - c1))) < a1 * (B * q) := by
      nlinarith [mul_lt_mul_of_pos_right hta hS]
    exact lt_of_mul_lt_mul_left this ha1.le
  have H : K0faH a1 c1 p q t :=
    ⟨ha1, ha11, hc1, hc, hp, hq, ht0, ht1', hq1, hpq, by linarith, hH, hKB, hK⟩
  obtain ⟨c01, c16, c63, c35⟩ := k0fa_chain (mu := mu) hA' hB' H hP hDl htn hY
  refine k0fa_fin F h3 hA hB hC h1 h5 h2 hmu0 (by linarith) (by linarith) (k0fa_hr1 H) (k0fa_hr2 H)
    (k0fa_hsd H hp1) ?_ ?_ ?_ hoff
  · intro i k h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact c63
    · exact lt_trans c63 c35
    · show k0fa_z _ _ _ _ _ _ _ _ _ _ 0 < k0fa_z _ _ _ _ _ _ _ _ _ _ 6
      exact lt_trans c01 c16
    · show k0fa_z _ _ _ _ _ _ _ _ _ _ 1 < k0fa_z _ _ _ _ _ _ _ _ _ _ 6
      exact c16
  · intro i k hik
    rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases k0fc_zcases5 k with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hik
      | (intro h; simp [k0fc5_rim] at h; linarith [c01, c16, c63, c35])
  · intro v hv hvw
    have hv' : v = 0 ∨ v = 4 ∨ v = 5 := by
      fin_cases v <;> first
        | (left; rfl) | (right; left; rfl) | (right; right; rfl)
        | exact absurd hv (by decide) | exact absurd rfl hvw
    rcases hv' with rfl | rfl | rfl
    · exact far.1
    · exact far.2.1
    · exact far.2.2

end Minimality.T24.K0fc
