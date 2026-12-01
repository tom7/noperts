module

public import Minimality.Type24OffOB1B1TClassB
public import Minimality.Type24OffOB1GLc
public import Minimality.Type24MerC2C5

/-!
# Type 24 off-`OB1`: the view `1F` on facet `1 = 016` (job B1TX2-A115, Carbon A115 (2026-12-01))

nopert229 notes/B1TX2-SPEC.md section 16 (grade LEAN).  View: Carbon A115 (2026-12-01), Step 1.3.

* `b1tx2a115_faceChordView_1F`: facet `1` seen edge-on at `u = (x1 - x0) - mu (x6 - x0)` (rim `0 6 2`, chord `0 -> 6`
  with middle `1`, far vertex `2`) is a `FaceChordView` whenever `h1 : <N1, (x6 - x0) x (x2 - x0)> /= 0` and
  `f7 x1 <= f7 x0`; only facet signs are used (no corner hypotheses);
* `b1tx2a115_h1_ne`: on the B1T `S3` tie locus `hfn : <N5, (x1 - x6) x (x3 - x6)> = 0` forces `h1`
  (spec 16.3: `<N1,N5> > 0` from `hfn`, against `<N5,N1> < 0` from `h1 = 0` and `z6 > 0`);
* `b1tx2a115_dispatch`: the two combined.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

theorem a115_N_ne (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i j : Fin 7) (hi : i ∈ s0x_S24 t)
    (hj : j ∉ s0x_S24 t) : F.N t ≠ 0 := by
  intro h
  have h1 := F.neg t j hj
  have h2 := F.inner_sub t i j
  rw [h, inner_zero_left, F.zero t i hi] at h2
  linarith

/-- `⟪cross a b, y⟫ = ⟪a, cross b y⟫`. -/
theorem a115_cross_cyc (a b y : ℝ³) : ⟪cross a b, y⟫ = ⟪a, cross b y⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

theorem a115_w_self (e u : ℝ³) (he : e ≠ 0) (hu : u ≠ 0) (heu : ⟪e, u⟫ = 0) :
    cross e u ≠ 0 ∧ ⟪e, cross e u⟫ = 0 ∧ ⟪u, cross e u⟫ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := inner_cross_self_eq e u
    rw [h, inner_zero_left, heu] at this
    have h1 : 0 < ⟪e, e⟫ := real_inner_self_pos.2 he
    have h2 : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
    nlinarith
  · rw [real_inner_comm]; exact inner_cross_left e u
  · rw [real_inner_comm]; exact inner_cross_right e u

theorem a115_N1N5_pos (F : S0xFac 9 s0x_S24 x)
    (hfn : ⟪F.N 5, cross (x 1 - x 6) (x 3 - x 6)⟫ = 0) : 0 < ⟪F.N 1, F.N 5⟫ := by
  have n5 : F.N 5 ≠ 0 := a115_N_ne F 5 1 0 (by decide) (by decide)
  have d0 : x 1 - x 6 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have e5d : ⟪F.N 5, x 1 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]; ring
  obtain ⟨hw, hw1, hw2⟩ := a115_w_self _ _ n5 d0 e5d
  obtain ⟨α, l, m, hy⟩ := glc_orth3 (F.N 5) (x 1 - x 6) (cross (F.N 5) (x 1 - x 6)) (x 3 - x 6)
    n5 d0 hw e5d hw1 hw2
  have hww : 0 < ⟪cross (F.N 5) (x 1 - x 6), cross (F.N 5) (x 1 - x 6)⟫ := real_inner_self_pos.2 hw
  have hm : m = 0 := by
    have h1 : ⟪cross (F.N 5) (x 1 - x 6), x 3 - x 6⟫ = 0 := by
      rw [a115_cross_cyc]; exact hfn
    rw [hy] at h1
    simp only [inner_add_right, real_inner_smul_right] at h1
    have e1 : ⟪cross (F.N 5) (x 1 - x 6), F.N 5⟫ = 0 := by rw [real_inner_comm]; exact hw1
    have e2 : ⟪cross (F.N 5) (x 1 - x 6), x 1 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hw2
    simp only [e1, e2] at h1
    have : m * ⟪cross (F.N 5) (x 1 - x 6), cross (F.N 5) (x 1 - x 6)⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  subst hm
  have n55 : 0 < ⟪F.N 5, F.N 5⟫ := real_inner_self_pos.2 n5
  have hα : α * ⟪F.N 5, F.N 5⟫ = F.f 5 (x 3) := by
    have h1 : ⟪F.N 5, x 3 - x 6⟫ = F.f 5 (x 3) := by
      rw [F.inner_sub, F.zero 5 6 (by decide)]; ring
    rw [hy] at h1
    simp only [inner_add_right, real_inner_smul_right, zero_smul, inner_zero_right] at h1
    rw [e5d] at h1
    linarith
  have f3n : F.f 5 (x 3) < 0 := F.neg 5 3 (by decide)
  have hαn : α < 0 := by nlinarith
  have h1 : ⟪F.N 1, x 3 - x 6⟫ = F.f 1 (x 3) := by
    rw [F.inner_sub, F.zero 1 6 (by decide)]; ring
  have e1d : ⟪F.N 1, x 1 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring
  rw [hy] at h1
  simp only [inner_add_right, real_inner_smul_right, zero_smul, inner_zero_right, e1d] at h1
  have f1n : F.f 1 (x 3) < 0 := F.neg 1 3 (by decide)
  nlinarith

theorem b1tx2a115_h1_ne (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6))
    (hfn : ⟪F.N 5, cross (x 1 - x 6) (x 3 - x 6)⟫ = 0) :
    ⟪F.N 1, cross (x 6 - x 0) (x 2 - x 0)⟫ ≠ 0 := by
  intro h1
  have z6 := b1tx2cb_z60 F hnH hT hS3
  have P := a115_N1N5_pos F hfn
  have n1 : F.N 1 ≠ 0 := a115_N_ne F 1 0 2 (by decide) (by decide)
  have b0 : x 6 - x 0 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have e1B : ⟪F.N 1, x 6 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 6 (by decide), F.zero 1 0 (by decide)]; ring
  obtain ⟨hw, hw1, hw2⟩ := a115_w_self _ _ n1 b0 e1B
  obtain ⟨g, th, r, hy⟩ := glc_orth3 (F.N 1) (x 6 - x 0) (cross (F.N 1) (x 6 - x 0)) (x 2 - x 0)
    n1 b0 hw e1B hw1 hw2
  have hww : 0 < ⟪cross (F.N 1) (x 6 - x 0), cross (F.N 1) (x 6 - x 0)⟫ := real_inner_self_pos.2 hw
  have e1 : ⟪cross (F.N 1) (x 6 - x 0), F.N 1⟫ = 0 := by rw [real_inner_comm]; exact hw1
  have e2 : ⟪cross (F.N 1) (x 6 - x 0), x 6 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hw2
  have hr : r = 0 := by
    have h2 : ⟪cross (F.N 1) (x 6 - x 0), x 2 - x 0⟫ = 0 := by
      rw [a115_cross_cyc]; exact h1
    rw [hy] at h2
    simp only [inner_add_right, real_inner_smul_right, e1, e2] at h2
    have : r * ⟪cross (F.N 1) (x 6 - x 0), cross (F.N 1) (x 6 - x 0)⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  subst hr
  have n11 : 0 < ⟪F.N 1, F.N 1⟫ := real_inner_self_pos.2 n1
  have b00 : 0 < ⟪x 6 - x 0, x 6 - x 0⟫ := real_inner_self_pos.2 b0
  have f1x2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have hg : g * ⟪F.N 1, F.N 1⟫ = F.f 1 (x 2) := by
    have h1 : ⟪F.N 1, x 2 - x 0⟫ = F.f 1 (x 2) := by
      rw [F.inner_sub, F.zero 1 0 (by decide)]; ring
    rw [hy] at h1
    simp only [inner_add_right, real_inner_smul_right, zero_smul, inner_zero_right, e1B] at h1
    linarith
  have hgn : g < 0 := by nlinarith
  have hBC : ⟪x 6 - x 0, x 2 - x 0⟫ = th * ⟪x 6 - x 0, x 6 - x 0⟫ := by
    conv_lhs => rw [hy]
    simp only [inner_add_right, real_inner_smul_right, zero_smul, inner_zero_right]
    have e1B' : ⟪x 6 - x 0, F.N 1⟫ = 0 := by rw [real_inner_comm]; exact e1B
    rw [e1B']; ring
  have z6' : ⟪x 6 - x 0, x 6 - x 0⟫ - ⟪x 6 - x 0, x 2 - x 0⟫ > 0 := by
    have : x 6 - x 2 = (x 6 - x 0) - (x 2 - x 0) := by abel
    rw [this, inner_sub_right] at z6; linarith
  have hth : th < 1 := by nlinarith
  have f5x0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have N5B : ⟪F.N 5, x 6 - x 0⟫ = - F.f 5 (x 0) := by
    rw [F.inner_sub, F.zero 5 6 (by decide)]; ring
  have N5u : ⟪F.N 5, x 6 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 6 (by decide), F.zero 5 2 (by decide)]; ring
  have hs : x 6 - x 2 = (x 6 - x 0) - (x 2 - x 0) := by abel
  rw [hs, inner_sub_right] at N5u
  have hN5C : ⟪F.N 5, x 2 - x 0⟫ = g * ⟪F.N 5, F.N 1⟫ + th * ⟪F.N 5, x 6 - x 0⟫ := by
    conv_lhs => rw [hy]
    simp only [inner_add_right, real_inner_smul_right, zero_smul, inner_zero_right]
    ring
  rw [real_inner_comm (F.N 5) (F.N 1)] at P
  rw [hN5C, N5B] at N5u
  nlinarith [mul_pos (sub_pos.2 hth) (neg_pos.2 f5x0), mul_pos (neg_pos.2 hgn) P]


/-! ### The view 1F -/

/-- The view `u_1F(mu) = (x1 - x0) - mu (x6 - x0)` on the face circle of facet `1 = 016`. -/
noncomputable def a115U (x : Fin 7 → ℝ³) (μ : ℝ) : ℝ³ := (x 1 - x 0) - μ • (x 6 - x 0)

def a115Rim : ZMod 3 → Fin 7 := ![0, 6, 2]
def a115Tn : ZMod 3 → Fin 9 := ![4, 7, 2]
def a115Tp : ZMod 3 → Fin 9 := ![1, 5, 0]
def a115Sp : ZMod 3 → Fin 9 := ![0, 1, 5]

set_option synthInstance.maxSize 1024 in
theorem a115_cert : Minimality.T24.Mer.RimCert 1 a115Rim 0 a115Tn a115Tp a115Sp := by decide

theorem a115_inner (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (μ : ℝ) :
    ⟪F.N t, a115U x μ⟫ = (F.f t (x 1) - F.f t (x 0)) - μ * (F.f t (x 6) - F.f t (x 0)) := by
  unfold a115U
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem a115_ev_ne {c0 c1 : ℝ} (h : c0 ≠ 0 ∨ c1 ≠ 0) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), c0 + μ * c1 ≠ 0 := by
  by_cases h0 : c0 = 0
  · have hc : c1 ≠ 0 := h.resolve_left (by simpa using h0)
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    rw [h0, zero_add]
    exact mul_ne_zero (ne_of_gt hμ) hc
  · rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [b1tx2_ev_neg (B := c1) h] with μ hμ using hμ.ne
    · filter_upwards [b1tx2_ev_pos (B := c1) h] with μ hμ using hμ.ne'

theorem a115_su3 {z : ZMod 3 → ℝ} (h : Function.Injective z) : StrictUnimodal z := by
  have c3 : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have n01 : z 0 ≠ z 1 := fun e => absurd (h e) (by decide)
  have n12 : z 1 ≠ z 2 := fun e => absurd (h e) (by decide)
  have n02 : z 0 ≠ z 2 := fun e => absurd (h e) (by decide)
  refine ⟨?_, ?_⟩
  · intro i
    rcases c3 i with rfl | rfl | rfl
    · exact n01
    · exact n12
    · exact fun e => n02 e.symm
  · have m0 : (0 : ZMod 3) - 1 = 2 := by decide
    have m1 : (1 : ZMod 3) - 1 = 0 := by decide
    have m2 : (2 : ZMod 3) - 1 = 1 := by decide
    have p0 : (0 : ZMod 3) + 1 = 1 := by decide
    have p1 : (1 : ZMod 3) + 1 = 2 := by decide
    have p2 : (2 : ZMod 3) + 1 = 0 := by decide
    have key : ∀ m : ZMod 3, (∀ i : ZMod 3, i ≠ m → z i < z m) →
        (univ.filter fun i : ZMod 3 => z (i - 1) < z i ∧ z (i + 1) < z i).card = 1 := by
      intro m hm
      rw [Finset.card_eq_one]
      refine ⟨m, ?_⟩
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro ⟨h1, h2⟩
        by_contra hne
        have := hm i hne
        have hmi : ∀ j : ZMod 3, j ≠ i → z j < z i := by
          intro j hj
          rcases c3 i with rfl | rfl | rfl <;> rcases c3 j with rfl | rfl | rfl <;>
            first | exact absurd rfl hj | (simp only [m0, m1, m2, p0, p1, p2] at h1 h2; assumption)
        have := hmi m (Ne.symm hne)
        linarith [hm i hne]
      · rintro rfl
        have a1 : ∀ j, j ≠ i → z j < z i := hm
        constructor
        · exact a1 _ (by rcases c3 i with rfl | rfl | rfl <;> decide)
        · exact a1 _ (by rcases c3 i with rfl | rfl | rfl <;> decide)
    by_cases a0 : z 1 < z 0 ∧ z 2 < z 0
    · exact key 0 (fun i hi => by rcases c3 i with rfl | rfl | rfl <;> first | exact absurd rfl hi | tauto)
    · by_cases a1 : z 0 < z 1 ∧ z 2 < z 1
      · exact key 1 (fun i hi => by rcases c3 i with rfl | rfl | rfl <;> first | exact absurd rfl hi | tauto)
      · have a2 : z 0 < z 2 ∧ z 1 < z 2 := by
          rcases lt_or_gt_of_ne n01 with h01 | h01 <;> rcases lt_or_gt_of_ne n12 with h12 | h12 <;>
            rcases lt_or_gt_of_ne n02 with h02 | h02 <;>
            first | exact ⟨by linarith, by linarith⟩ | (exfalso; apply a0; exact ⟨by linarith, by linarith⟩) | (exfalso; apply a1; exact ⟨by linarith, by linarith⟩)
        exact key 2 (fun i hi => by rcases c3 i with rfl | rfl | rfl <;> first | exact absurd rfl hi | tauto)


/-- Step 1.3 of A115: a vector orthogonal to `x1 - x0` and `x6 - x0` is orthogonal to `N1 x (x6 - x0)`. -/
theorem a115_perp (F : S0xFac 9 s0x_S24 x) (V : ℝ³) (hCA : ⟪V, x 1 - x 0⟫ = 0)
    (hCB : ⟪V, x 6 - x 0⟫ = 0) : ⟪cross (F.N 1) (x 6 - x 0), V⟫ = 0 := by
  have n1 : F.N 1 ≠ 0 := a115_N_ne F 1 0 2 (by decide) (by decide)
  have a0 : x 1 - x 0 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have e1A : ⟪F.N 1, x 1 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 1 (by decide), F.zero 1 0 (by decide)]; ring
  have e1B : ⟪F.N 1, x 6 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 6 (by decide), F.zero 1 0 (by decide)]; ring
  obtain ⟨hw, hw1, hw2⟩ := a115_w_self _ _ n1 a0 e1A
  have hww : 0 < ⟪cross (F.N 1) (x 1 - x 0), cross (F.N 1) (x 1 - x 0)⟫ := real_inner_self_pos.2 hw
  have e1 : ⟪cross (F.N 1) (x 1 - x 0), F.N 1⟫ = 0 := by rw [real_inner_comm]; exact hw1
  have e2 : ⟪cross (F.N 1) (x 1 - x 0), x 1 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hw2
  have e1A' : ⟪x 1 - x 0, F.N 1⟫ = 0 := by rw [real_inner_comm]; exact e1A
  have n11 : 0 < ⟪F.N 1, F.N 1⟫ := real_inner_self_pos.2 n1
  have a00 : 0 < ⟪x 1 - x 0, x 1 - x 0⟫ := real_inner_self_pos.2 a0
  obtain ⟨pB, qB, rB, hB⟩ := glc_orth3 (F.N 1) (x 1 - x 0) (cross (F.N 1) (x 1 - x 0)) (x 6 - x 0)
    n1 a0 hw e1A hw1 hw2
  obtain ⟨pC, qC, rC, hC⟩ := glc_orth3 (F.N 1) (x 1 - x 0) (cross (F.N 1) (x 1 - x 0)) V
    n1 a0 hw e1A hw1 hw2
  have hpB : pB = 0 := by
    have h := e1B
    rw [hB] at h
    simp only [inner_add_right, real_inner_smul_right, e1A, hw1] at h
    have : pB * ⟪F.N 1, F.N 1⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have hqC : qC = 0 := by
    have h := hCA
    rw [hC] at h
    simp only [inner_add_left, real_inner_smul_left, e1A, e2] at h
    have : qC * ⟪x 1 - x 0, x 1 - x 0⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  subst hpB hqC
  by_cases hrB : rB = 0
  · subst hrB
    have hN0B : ⟪F.N 0, x 6 - x 0⟫ = F.f 0 (x 6) := by
      rw [F.inner_sub, F.zero 0 0 (by decide)]; ring
    have hN0A : ⟪F.N 0, x 1 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 0 1 (by decide), F.zero 0 0 (by decide)]; ring
    have h6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    rw [hB] at hN0B
    simp only [zero_smul, zero_add, add_zero, inner_smul_right, hN0A] at hN0B
    linarith
  · have hrC : rC = 0 := by
      have h := hCB
      rw [hC, hB] at h
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e1A,
        e1A', e1, hw1, e2, hw2] at h
      have : rC * rB * ⟪cross (F.N 1) (x 1 - x 0), cross (F.N 1) (x 1 - x 0)⟫ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h hrB
      · linarith
    subst hrC
    rw [hC]
    simp only [zero_smul, add_zero, inner_smul_right]
    rw [inner_cross_left, mul_zero]

theorem a115_not_both (F : S0xFac 9 s0x_S24 x) (h1 : ⟪F.N 1, cross (x 6 - x 0) (x 2 - x 0)⟫ ≠ 0) :
    ⟪x 2 - x 0, x 1 - x 0⟫ ≠ 0 ∨ ⟪x 2 - x 0, x 6 - x 0⟫ ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h1
  rw [← a115_cross_cyc]
  exact a115_perp F _ hc.1 hc.2

theorem a115_not_both' (F : S0xFac 9 s0x_S24 x) (h1 : ⟪F.N 1, cross (x 6 - x 0) (x 2 - x 0)⟫ ≠ 0) :
    ⟪x 6 - x 2, x 1 - x 0⟫ ≠ 0 ∨ ⟪x 6 - x 2, x 6 - x 0⟫ ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h1
  rw [← a115_cross_cyc]
  have := a115_perp F _ hc.1 hc.2
  have hs : x 6 - x 2 = (x 6 - x 0) - (x 2 - x 0) := by abel
  rw [hs, inner_sub_right, inner_cross_right, zero_sub, neg_eq_zero] at this
  exact this

theorem b1tx2a115_faceChordView_1F (F : S0xFac 9 s0x_S24 x)
    (h1 : ⟪F.N 1, cross (x 6 - x 0) (x 2 - x 0)⟫ ≠ 0) (h7 : F.f 7 (x 1) ≤ F.f 7 (x 0)) :
    FaceChordView F 1 := by
  have nb := a115_not_both F h1
  have hB0 : ⟪x 6 - x 0, x 6 - x 0⟫ ≠ 0 :=
    (real_inner_self_pos.2 (ViewGen.sub_ne_zero_of_ne F (by decide : (6 : Fin 7) ≠ 0))).ne'
  have f7x0 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have f5x0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have f2x1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have f0x6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have f4x1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  -- depth coefficients
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), FaceChordView F 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ),
      b1tx2_ev_neg (A := F.f 2 (x 1)) (B := -F.f 2 (x 6)) f2x1,
      a115_ev_ne (c0 := ⟪x 6 - x 0, x 1 - x 0⟫) (c1 := -⟪x 6 - x 0, x 6 - x 0⟫) (Or.inr (by simpa using hB0)),
      a115_ev_ne (c0 := ⟪x 2 - x 0, x 1 - x 0⟫) (c1 := -⟪x 2 - x 0, x 6 - x 0⟫) (by
        rcases nb with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa using h)),
      a115_ev_ne (c0 := ⟪x 6 - x 2, x 1 - x 0⟫) (c1 := -⟪x 6 - x 2, x 6 - x 0⟫) (by
        rcases a115_not_both' F h1 with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa using h))] with μ hμ hN2 d60 d20 d62
    obtain ⟨hμ0, hμ1⟩ := hμ
    set u := a115U x μ with hu
    have c3 : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have r0 : a115Rim 0 = 0 := rfl
    have r1 : a115Rim 1 = 6 := rfl
    have r2 : a115Rim 2 = 2 := rfl
    have a01 : (0 : ZMod 3) + 1 = 1 := rfl
    have dep : ∀ a b : Fin 7, ⟪x a, u⟫ - ⟪x b, u⟫ =
        ⟪x a - x b, x 1 - x 0⟫ + μ * -⟪x a - x b, x 6 - x 0⟫ := by
      intro a b
      rw [← inner_sub_left, hu]; unfold a115U
      rw [inner_sub_right, real_inner_smul_right]; ring
    have n60 : ⟪x 6, u⟫ ≠ ⟪x 0, u⟫ := fun h => d60 (by rw [← dep]; linarith)
    have n20 : ⟪x 2, u⟫ ≠ ⟪x 0, u⟫ := fun h => d20 (by rw [← dep]; linarith)
    have n62 : ⟪x 6, u⟫ ≠ ⟪x 2, u⟫ := fun h => d62 (by rw [← dep]; linarith)
    have hinj : Function.Injective fun i : ZMod 3 => ⟪x (a115Rim i), u⟫ := by
      intro i j hij
      simp only at hij
      rcases c3 i with rfl | rfl | rfl <;> rcases c3 j with rfl | rfl | rfl
      all_goals simp only [r0, r1, r2] at hij
      all_goals first | rfl | exact absurd hij n60 | exact absurd hij.symm n60 |
        exact absurd hij n20 | exact absurd hij.symm n20 | exact absurd hij n62 |
        exact absurd hij.symm n62
    have hN1 : ⟪F.N 1, u⟫ = 0 := by
      rw [hu, a115_inner, F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)]; ring
    have hN7 : ⟪F.N 7, u⟫ < 0 := by
      rw [hu, a115_inner, F.zero 7 6 (by decide)]; nlinarith
    have hN5 : 0 < ⟪F.N 5, u⟫ := by
      rw [hu, a115_inner, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]; nlinarith
    have hN2' : ⟪F.N 2, u⟫ < 0 := by
      rw [hu, a115_inner, F.zero 2 0 (by decide)]; linarith
    have hN0 : 0 < ⟪F.N 0, u⟫ := by
      rw [hu, a115_inner, F.zero 0 1 (by decide), F.zero 0 0 (by decide)]; nlinarith
    have hN4 : ⟪F.N 4, u⟫ ≠ 0 := by
      rw [hu, a115_inner, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
      intro h; linarith
    refine faceChordView_of_rimCert (k := 3) (by norm_num) F 1 u a115Rim 0 a115Tn a115Tp a115Sp
      a115_cert hN1 ?_ hN4 ?_ hinj (Or.inl (a115_su3 hinj)) ?_
    · intro i hi
      rcases c3 i with rfl | rfl | rfl
      · exact absurd rfl hi
      · exact ⟨hN7, hN5⟩
      · exact ⟨hN2', hN0⟩
    · intro q hq hqr
      rw [a01, r0, r1]
      fin_cases q <;> first
        | exact absurd hq (by decide)
        | exact absurd rfl (hqr 0)
        | exact absurd rfl (hqr 1)
        | exact ⟨μ, 1, hμ0, hμ1, by norm_num, by
          rw [hu]; unfold a115U
          show x 1 = x 0 + μ • (x 6 - x 0) + (1 : ℝ) • ((x 1 - x 0) - μ • (x 6 - x 0))
          module⟩
    · refine ⟨2, by rw [r2]; decide, fun m hm hmS => ?_, ?_⟩
      · fin_cases m <;> first | exact absurd hmS (by decide) | exact absurd rfl hm
      · left
        rw [a01, r0, r1, r2]; exact h1
  obtain ⟨_, hfin⟩ := hev.exists
  exact hfin

/-- **Combined dispatch** (A115 Steps 1.1 / 1.3 with the derivation 16.3 of the spec): on the B1T `S3` tie locus
with `hfn`, `f7 x1 ≤ f7 x0` gives the face-chord view `1F`. -/
theorem b1tx2a115_dispatch (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hfn : ⟪F.N 5, cross (x 1 - x 6) (x 3 - x 6)⟫ = 0)
    (h7 : F.f 7 (x 1) ≤ F.f 7 (x 0)) : FaceChordView F 1 :=
  b1tx2a115_faceChordView_1F F (b1tx2a115_h1_ne F hnH hT hS3 hfn) h7

end Minimality.T24.OSpec
