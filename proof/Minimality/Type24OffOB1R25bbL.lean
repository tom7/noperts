module

public import Minimality.Type24OffOB1BBM
public import Minimality.Type24OffOB1All11
public import Minimality.CSLCorner

/-!
# Type 24 off-`OB1`: the R25bb leftover corner letter set `R25bbLet` (job R25BBL)

nopert229 notes/R25BBL-SPEC.md, sections 4-5.  On the sector `u = N_T × ((x4 - x3) - mu (x5 - x0))`, `mu > 0`:
* `r25bbl_signs(_u)`, `r25bbl_alg`: the R25bb equations force facet 046 / 235 down, 346 with the sign of `Q`, 025 with the
  sign of `-Q`, depths `4 < 3` and `5 < 0`, and `Q ≠ 0` (the rectangle `0 4 3 5` has no same-sign sector);
* `R25bbLet_A5` (facet 126, rim 2 6 4 3) and `R25bbLet_A7` (facet 236, rim 0 6 2 5), cells `r25bbl_fcv_A5` / `r25bbl_fcv_A7`
  via `faceChordView_of_rimCert`; `r25bbl_A5_of_R25bb` / `r25bbl_A7_of_R25bb` reduce them to the letters still only
  sampled (spec section 0).
-/

@[expose] public section


/-!
# R25bbL: the corner letter set of R25bb and its two face-chord cells (job R25BBL-LEAN)
nopert229 notes/R25BBL-SPEC.md sections 4 and 5.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec

open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

theorem r25bbl_su4 {z : ZMod 4 → ℝ} (hinj : Function.Injective z)
    (hp : ∃ p : ZMod 4, z (p - 1) < z p ∧ z (p + 1) < z p ∧
      (z (p + 2) < z (p + 1) ∨ z (p + 2) < z (p + 3))) :
    StrictUnimodal z := by
  refine ⟨fun i => fun heq => ?_, ?_⟩
  · have := hinj heq
    have h1 : (1 : ZMod 4) ≠ 0 := by decide
    exact h1 (by linear_combination -this)
  · obtain ⟨p, hp1, hp2, hp3⟩ := hp
    have hfilt : (univ.filter fun i : ZMod 4 => z (i - 1) < z i ∧ z (i + 1) < z i) = {p} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hi1, hi2⟩
        have hdiff : i - p = 0 ∨ i - p = 1 ∨ i - p = 2 ∨ i - p = 3 := by
          generalize i - p = d
          fin_cases d
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        rcases hdiff with hd | hd | hd | hd
        · exact sub_eq_zero.mp hd
        · exfalso
          have hip : i = p + 1 := eq_add_of_sub_eq' hd
          rw [hip, add_sub_cancel_right] at hi1
          linarith
        · exfalso
          have hip : i = p + 2 := eq_add_of_sub_eq' hd
          rw [hip] at hi1 hi2
          rw [add_sub_assoc, show (2 - 1 : ZMod 4) = 1 by decide] at hi1
          rw [add_assoc, show (2 + 1 : ZMod 4) = 3 by decide] at hi2
          rcases hp3 with hlt | hlt <;> linarith
        · exfalso
          have hip : i = p + 3 := eq_add_of_sub_eq' hd
          rw [hip, add_assoc, show (3 + 1 : ZMod 4) = 0 by decide, add_zero] at hi2
          rw [sub_eq_add_neg, show (-1 : ZMod 4) = 3 by decide] at hp1
          linarith
      · rintro rfl
        exact ⟨hp1, hp2⟩
    rw [hfilt, card_singleton]

/-- The view of the corner family: `u = s * (N_T x ((x4 - x3) - mu (x5 - x0)))`. -/
noncomputable def r25bbl_u (F : S0xFac 9 s0x_S24 x) (T : Fin 9) (s mu : ℝ) : ℝ³ :=
  s • cross (F.N T) ((x 4 - x 3) - mu • (x 5 - x 0))

theorem r25bbl_u_perp (F : S0xFac 9 s0x_S24 x) (T : Fin 9) (s mu : ℝ) :
    ⟪F.N T, r25bbl_u F T s mu⟫ = 0 := by
  unfold r25bbl_u
  rw [real_inner_smul_right, real_inner_comm, inner_cross_left, mul_zero]

/-- `hoff A B W`: the far vertex `W` is off the line `A B` (Lemma H, three-way form). -/
def r25bbl_hoff (F : S0xFac 9 s0x_S24 x) (T : Fin 9) (A B W : Fin 7) : Prop :=
  ⟪F.N T, cross (x B - x A) (x W - x A)⟫ ≠ 0 ∨ ⟪x W - x A, x B - x A⟫ < 0 ∨
    ⟪x W - x B, x A - x B⟫ < 0

/-- A5 letters at a view `u` (T = 126). -/
def R25bbLetAt_A5 (F : S0xFac 9 s0x_S24 x) (u : ℝ³) : Prop :=
  ⟪F.N 4, u⟫ < 0 ∧ ⟪F.N 6, u⟫ < 0 ∧ 0 < ⟪F.N 8, u⟫ ∧ ⟪F.N 3, u⟫ < 0 ∧ 0 < ⟪F.N 7, u⟫ ∧
  ⟪F.N 0, u⟫ < 0 ∧ ⟪F.N 1, u⟫ < 0 ∧
  ⟪x 4, u⟫ < ⟪x 3, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 6, u⟫ ∧ ⟪x 2, u⟫ ≠ ⟪x 6, u⟫ ∧
  F.f 5 (x 3) < F.f 5 (x 4) ∧ r25bbl_hoff F 5 2 6 3

/-- A7 letters at a view `u` (T = 236). -/
def R25bbLetAt_A7 (F : S0xFac 9 s0x_S24 x) (u : ℝ³) : Prop :=
  ⟪F.N 4, u⟫ < 0 ∧ ⟪F.N 6, u⟫ < 0 ∧ ⟪F.N 8, u⟫ < 0 ∧ 0 < ⟪F.N 2, u⟫ ∧ ⟪F.N 3, u⟫ < 0 ∧
  0 < ⟪F.N 1, u⟫ ∧ ⟪F.N 5, u⟫ ≠ 0 ∧
  ⟪x 5, u⟫ < ⟪x 0, u⟫ ∧ ⟪x 0, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 0, u⟫ < ⟪x 6, u⟫ ∧ ⟪x 2, u⟫ ≠ ⟪x 6, u⟫ ∧
  F.f 7 (x 0) < F.f 7 (x 5) ∧ r25bbl_hoff F 7 6 2 0

/-- The corner letter set `R25bbL`. -/
def R25bbLet_A5 (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s mu : ℝ, 0 < mu ∧ R25bbLetAt_A5 F (r25bbl_u F 5 s mu)

def R25bbLet_A7 (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s mu : ℝ, 0 < mu ∧ R25bbLetAt_A7 F (r25bbl_u F 7 s mu)

def R25bbLet (F : S0xFac 9 s0x_S24 x) : Prop := R25bbLet_A5 F ∨ R25bbLet_A7 F

/-! ### Cell A5: facet 126, rim 2 6 4 3, chord 2 6 -/

def rimA5 : ZMod 4 → Fin 7 := ![2, 6, 4, 3]
def tnA5 : ZMod 4 → Fin 9 := ![7, 4, 3, 6]
def tpA5 : ZMod 4 → Fin 9 := ![7, 8, 8, 7]
def spA5 : ZMod 4 → Fin 9 := ![0, 5, 4, 8]

set_option synthInstance.maxSize 1024 in
theorem cert_A5 : Minimality.T24.Mer.RimCert 5 rimA5 0 tnA5 tpA5 spA5 := by decide

def rimA7 : ZMod 4 → Fin 7 := ![0, 6, 2, 5]
def tnA7 : ZMod 4 → Fin 9 := ![4, 5, 6, 3]
def tpA7 : ZMod 4 → Fin 9 := ![1, 5, 2, 2]
def spA7 : ZMod 4 → Fin 9 := ![0, 1, 0, 6]

set_option synthInstance.maxSize 1024 in
theorem cert_A7 : Minimality.T24.Mer.RimCert 7 rimA7 1 tnA7 tpA7 spA7 := by decide

theorem r25bbl_fcv_A5_at (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hnu : ⟪F.N 5, u⟫ = 0)
    (hL : R25bbLetAt_A5 F u) : FaceChordView F 5 := by
  obtain ⟨h4, h6, h8, h3, h7, h0, h1, d43, d32, d36, d26, hf, hoff⟩ := hL
  have dp : 0 < ⟪F.N 0, u⟫ * ⟪F.N 1, u⟫ := mul_pos_of_neg_of_neg h0 h1
  have hmid := (chord_middle_iff_facet_signs F u 5 0 1 2 6 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hnu).2 dp
  have e0 : rimA5 0 = 2 := rfl
  have e1 : rimA5 1 = 6 := rfl
  have e2 : rimA5 2 = 4 := rfl
  have e3 : rimA5 3 = 3 := rfl
  have hinj : Function.Injective fun i : ZMod 4 => ⟪x (rimA5 i), u⟫ := by
    intro i j hij
    simp only at hij
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp only [e0, e1, e2, e3] at hij; first | linarith | exact d26 hij | exact d26 hij.symm)
  refine faceChordView_of_rimCert (k := 4) (by norm_num) F 5 u rimA5 0 tnA5 tpA5 spA5 cert_A5 hnu ?_
    h7.ne' ?_ hinj (Or.inl ?_) ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨h4, h8⟩
    · exact ⟨h3, h8⟩
    · exact ⟨h6, h7⟩
  · intro q hq hqr
    have hq1 : q = 1 := by
      fin_cases q <;> first | rfl | exact absurd hq (by decide) | exact (hqr 0 rfl).elim | exact (hqr 1 rfl).elim
    subst hq1
    exact hmid
  · by_cases hlt : ⟪x 2, u⟫ < ⟪x 6, u⟫
    · refine r25bbl_su4 hinj ⟨1, ?_, ?_, Or.inr ?_⟩
      · show ⟪x 2, u⟫ < ⟪x 6, u⟫
        exact hlt
      · show ⟪x 4, u⟫ < ⟪x 6, u⟫
        linarith
      · show ⟪x 3, u⟫ < ⟪x 2, u⟫
        exact d32
    · have hlt' : ⟪x 6, u⟫ < ⟪x 2, u⟫ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm d26)
      refine r25bbl_su4 hinj ⟨0, ?_, ?_, Or.inl ?_⟩
      · show ⟪x 3, u⟫ < ⟪x 2, u⟫
        exact d32
      · show ⟪x 6, u⟫ < ⟪x 2, u⟫
        exact hlt'
      · show ⟪x 4, u⟫ < ⟪x 6, u⟫
        linarith
  · refine ⟨3, by decide, fun m hm hmr => ?_, hoff⟩
    fin_cases m <;> first | exact absurd rfl hm | exact absurd hmr (by decide) | exact hf

theorem r25bbl_fcv_A7_at (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hnu : ⟪F.N 7, u⟫ = 0)
    (hL : R25bbLetAt_A7 F u) : FaceChordView F 7 := by
  obtain ⟨h4, h6, h8, h2, h3, h1, h5, d50, d02, d06, d26, hf, hoff⟩ := hL
  have dp : 0 < ⟪F.N 8, u⟫ * ⟪F.N 6, u⟫ := mul_pos_of_neg_of_neg h8 h6
  have hmid := (chord_middle_iff_facet_signs F u 7 8 6 6 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hnu).2 dp
  have e0 : rimA7 0 = 0 := rfl
  have e1 : rimA7 1 = 6 := rfl
  have e2 : rimA7 2 = 2 := rfl
  have e3 : rimA7 3 = 5 := rfl
  have hinj : Function.Injective fun i : ZMod 4 => ⟪x (rimA7 i), u⟫ := by
    intro i j hij
    simp only at hij
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp only [e0, e1, e2, e3] at hij; first | linarith | exact d26 hij | exact d26 hij.symm)
  refine faceChordView_of_rimCert (k := 4) (by norm_num) F 7 u rimA7 1 tnA7 tpA7 spA7 cert_A7 hnu ?_
    h5 ?_ hinj (Or.inl ?_) ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨h4, h1⟩
    · exact absurd rfl hi
    · exact ⟨h6, h2⟩
    · exact ⟨h3, h2⟩
  · intro q hq hqr
    have hq1 : q = 3 := by
      fin_cases q <;> first | rfl | exact absurd hq (by decide) | exact (hqr 0 rfl).elim | exact (hqr 1 rfl).elim | exact (hqr 2 rfl).elim | exact (hqr 3 rfl).elim
    subst hq1
    exact hmid
  · by_cases hlt : ⟪x 2, u⟫ < ⟪x 6, u⟫
    · refine r25bbl_su4 hinj ⟨1, ?_, ?_, Or.inr ?_⟩
      · show ⟪x 0, u⟫ < ⟪x 6, u⟫
        exact d06
      · show ⟪x 2, u⟫ < ⟪x 6, u⟫
        exact hlt
      · show ⟪x 5, u⟫ < ⟪x 0, u⟫
        exact d50
    · have hlt' : ⟪x 6, u⟫ < ⟪x 2, u⟫ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm d26)
      refine r25bbl_su4 hinj ⟨2, ?_, ?_, Or.inr ?_⟩
      · show ⟪x 6, u⟫ < ⟪x 2, u⟫
        exact hlt'
      · show ⟪x 5, u⟫ < ⟪x 2, u⟫
        linarith
      · show ⟪x 0, u⟫ < ⟪x 6, u⟫
        exact d06
  · refine ⟨0, by decide, fun m hm hmr => ?_, hoff⟩
    fin_cases m <;> first | exact absurd rfl hm | exact absurd hmr (by decide) | exact hf

/-- **Cell A5.** -/
theorem r25bbl_fcv_A5 (F : S0xFac 9 s0x_S24 x) (h : R25bbLet_A5 F) : FaceChordView F 5 := by
  obtain ⟨s, mu, -, hL⟩ := h
  exact r25bbl_fcv_A5_at F _ (r25bbl_u_perp F 5 s mu) hL

/-- **Cell A7.** -/
theorem r25bbl_fcv_A7 (F : S0xFac 9 s0x_S24 x) (h : R25bbLet_A7 F) : FaceChordView F 7 := by
  obtain ⟨s, mu, -, hL⟩ := h
  exact r25bbl_fcv_A7_at F _ (r25bbl_u_perp F 7 s mu) hL


/-! ### Derived sub-lemmas (section 4): the Q split of the facet signs -/

theorem r25bbl_inner_comb (n a b : ℝ³) (al be p q : ℝ) :
    ⟪p • a + q • b, cross n (al • a + be • b)⟫ = (p * be - q * al) * ⟪a, cross n b⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem r25bbl_inner_comb2 (a b : ℝ³) (a1 b1 a2 b2 : ℝ) :
    ⟪a1 • a + b1 • b, a2 • a + b2 • b⟫ =
      a1 * a2 * ⟪a, a⟫ + (a1 * b2 + b1 * a2) * ⟪a, b⟫ + b1 * b2 * ⟪b, b⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a b]; ring

/-- Facet normal parallel to an edge: from the product form `par_id`. -/
theorem r25bbl_par_pos {d N : ℝ³} (hn : ⟪d, N⟫ < 0) (hd : 0 < ⟪d, d⟫)
    (h : ∀ y : ℝ³, ⟪y, d⟫ * ⟪d, N⟫ = ⟪d, d⟫ * ⟪y, N⟫) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ³, ⟪N, y⟫ = -c * ⟪y, d⟫ := by
  refine ⟨-⟪d, N⟫ / ⟪d, d⟫, div_pos (by linarith) hd, fun y => ?_⟩
  have := h y
  rw [real_inner_comm y N]
  field_simp
  linarith

theorem r25bbl_alg {s t mu L c4 A Q : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hmu : 0 < mu)
    (hA : 0 < A) (hQt : t * Q = (1 - s) * A * (1 - s - t))
    (hc4 : 0 < c4)
    (hN4 : c4 * (-(mu * ((1 - s) * L))) < 0) :
    0 < (1 - s) * L ∧ Q ≠ 0 ∧
      (0 < Q → 0 < -(t + mu) * L ∧ (s * mu + s + t - 1) * L < 0) ∧
      (Q < 0 → -(t + mu) * L < 0 ∧ 0 < (s * mu + s + t - 1) * L) := by
  have hneg : 1 - s - t < 0 := by linarith
  have hM : 0 < (1 - s) * L := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hc4 hmu).le hcon]
  have hpos2 : 0 < s * mu + s + t - 1 := by nlinarith [mul_pos hs hmu]
  rcases lt_trichotomy s 1 with h | h | h
  · have h1 : 0 < 1 - s := by linarith
    have hL : 0 < L := by
      by_contra hc; push_neg at hc; nlinarith [mul_nonpos_of_nonneg_of_nonpos h1.le hc]
    have hQ : Q < 0 := by
      have : t * Q < 0 := by rw [hQt]; exact mul_neg_of_pos_of_neg (mul_pos h1 hA) hneg
      by_contra hc; push_neg at hc; nlinarith [mul_nonneg ht.le hc]
    refine ⟨hM, hQ.ne, fun hq => absurd hq (not_lt.mpr hQ.le), fun _ => ⟨?_, mul_pos hpos2 hL⟩⟩
    nlinarith [mul_pos (add_pos ht hmu) hL]
  · rw [h] at hM; simp at hM
  · have h1 : 0 < s - 1 := by linarith
    have hL : L < 0 := by
      by_contra hc; push_neg at hc; nlinarith [mul_nonneg h1.le hc]
    have hQ : 0 < Q := by
      have : 0 < t * Q := by
        rw [hQt]; nlinarith [mul_pos (mul_pos h1 hA) (neg_pos.mpr hneg)]
      by_contra hc; push_neg at hc; nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hc]
    refine ⟨hM, hQ.ne', fun _ => ⟨?_, mul_neg_of_pos_of_neg hpos2 hL⟩, fun hq => absurd hq (not_lt.mpr hQ.le)⟩
    nlinarith [mul_pos (add_pos ht hmu) (neg_pos.mpr hL)]

set_option maxHeartbeats 1600000 in
/-- On `R25bb` (the piece with the two right angles and the vertical `x6 - x4`): the four vertical facets
are parallel to the quad edges with positive factors, so their signs at any `u = s0 N x k`,
`k = (x4 - x3) - mu (x5 - x0)`, are determined by the Q split.  Normalised by `<N4,u> < 0`. -/
theorem r25bbl_signs (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (n u : ℝ³) (s0 mu : ℝ) (hmu : 0 < mu) (hu : u = s0 • cross n ((x 4 - x 3) - mu • (x 5 - x 0)))
    (hN4 : ⟪F.N 4, u⟫ < 0) :
    ⟪F.N 6, u⟫ < 0 ∧ ⟪x 4 - x 3, u⟫ < 0 ∧ ⟪x 5 - x 0, u⟫ < 0 ∧
      (0 < ⟪x 3 - x 4, x 3 - x 5⟫ → 0 < ⟪F.N 8, u⟫ ∧ ⟪F.N 2, u⟫ < 0) ∧
      (⟪x 3 - x 4, x 3 - x 5⟫ < 0 → ⟪F.N 8, u⟫ < 0 ∧ 0 < ⟪F.N 2, u⟫) ∧
      ⟪x 3 - x 4, x 3 - x 5⟫ ≠ 0 := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have ne := fun {a b : Fin 7} (h : a ≠ b) => ViewGen.sub_ne_zero_of_ne F h
  obtain ⟨v1, v2⟩ := offbb_vert F h4 h5
  obtain ⟨r, hr⟩ := Minimality.T24.OSpec.offv_bb_par F h4 h5 hra hb he
  have e25 : x 2 - x 5 = (1 + r) • (x 6 - x 4) := by
    rw [add_smul, one_smul, ← hr]; abel
  -- orthogonality at the corners 4 and 5
  have o4_30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hra
  have o4_06 : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, real_inner_comm, h4, neg_zero]
  have o4_03 : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hra
  have o4_36 : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := v1
  have o4_06' : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := o4_06
  have o4_63 : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := v1
  have o5_32 : ⟪x 3 - x 5, x 2 - x 5⟫ = 0 := by rw [e25, real_inner_smul_right, v2, mul_zero]
  have o5_02 : ⟪x 0 - x 5, x 2 - x 5⟫ = 0 := by
    rw [e25, real_inner_smul_right, show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left,
      real_inner_comm, h5, neg_zero, mul_zero]
  have o5_03 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0 := hr5
  have o5_30 : ⟪x 3 - x 5, x 0 - x 5⟫ = 0 := by rw [real_inner_comm]; exact hr5
  -- the four facets
  obtain ⟨n4, p4⟩ := Minimality.CSLCorner.edge_par F hx 4 3 0 6 4 (by decide) (by decide) o4_36 o4_30 o4_06
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n8, p8⟩ := Minimality.CSLCorner.edge_par F hx 4 0 3 6 8 (by decide) (by decide) o4_06 o4_03 o4_36
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n6, p6⟩ := Minimality.CSLCorner.edge_par F hx 5 0 3 2 6 (by decide) (by decide) o5_02 o5_03 o5_32
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n2, p2⟩ := Minimality.CSLCorner.edge_par F hx 5 3 0 2 2 (by decide) (by decide) o5_32 o5_30 o5_02
    (by decide) (by decide) (by decide) (by decide)
  have pos : ∀ a b : Fin 7, a ≠ b → 0 < ⟪x a - x b, x a - x b⟫ := fun a b h =>
    real_inner_self_pos.mpr (ne h)
  obtain ⟨c4, hc4, q4⟩ := r25bbl_par_pos n4 (pos 3 4 (by decide)) p4
  obtain ⟨c8, hc8, q8⟩ := r25bbl_par_pos n8 (pos 0 4 (by decide)) p8
  obtain ⟨c6, hc6, q6⟩ := r25bbl_par_pos n6 (pos 0 5 (by decide)) p6
  obtain ⟨c2, hc2, q2⟩ := r25bbl_par_pos n2 (pos 3 5 (by decide)) p2
  -- coordinates in g8 = x4 - x0, g6 = x5 - x0
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  set g8 := x 4 - x 0 with hg8
  set g6 := x 5 - x 0 with hg6
  have v43 : x 4 - x 3 = (1 - s) • g8 + (-t) • g6 := by
    rw [show x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) by abel, hdec]; module
  have v53 : x 5 - x 3 = (-s) • g8 + (1 - t) • g6 := by
    rw [show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, hdec]; module
  have hk : (x 4 - x 3) - mu • (x 5 - x 0) = (1 - s) • g8 + (-(t + mu)) • g6 := by
    rw [v43]; module
  set L := s0 * ⟪g8, cross n g6⟫ with hL
  have ip : ∀ p q : ℝ, ⟪p • g8 + q • g6, u⟫ = (p * (-(t + mu)) - q * (1 - s)) * L := by
    intro p q
    rw [hu, hk, real_inner_smul_right, r25bbl_inner_comb]; ring
  -- inner products with the edge directions
  have i43 : ⟪u, x 3 - x 4⟫ = -⟪x 4 - x 3, u⟫ := by
    rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, real_inner_comm]
  have eN4 : ⟪F.N 4, u⟫ = c4 * ⟪x 4 - x 3, u⟫ := by
    rw [q4 u, i43]; ring
  have eN8 : ⟪F.N 8, u⟫ = c8 * ⟪g8, u⟫ := by
    rw [q8 u, show x 0 - x 4 = -g8 by rw [hg8]; abel, inner_neg_right, real_inner_comm]; ring
  have eN6 : ⟪F.N 6, u⟫ = c6 * ⟪g6, u⟫ := by
    rw [q6 u, show x 0 - x 5 = -g6 by rw [hg6]; abel, inner_neg_right, real_inner_comm]; ring
  have eN2 : ⟪F.N 2, u⟫ = c2 * ⟪x 5 - x 3, u⟫ := by
    rw [q2 u, show x 3 - x 5 = -(x 5 - x 3) by abel, inner_neg_right, real_inner_comm]; ring
  have g4u : ⟪x 4 - x 3, u⟫ = -(mu * ((1 - s) * L)) := by
    rw [v43, ip]; ring
  have g8u : ⟪g8, u⟫ = -(t + mu) * L := by
    have := ip 1 0
    simp only [one_smul, zero_smul, add_zero] at this
    rw [this]; ring
  have g6u : ⟪g6, u⟫ = -((1 - s) * L) := by
    have := ip 0 1
    simp only [one_smul, zero_smul, zero_add] at this
    rw [this]; ring
  have g2u : ⟪x 5 - x 3, u⟫ = (s * mu + s + t - 1) * L := by
    rw [v53, ip]; ring
  -- Q
  have hA : 0 < ⟪g8, g8⟫ := real_inner_self_pos.mpr (ne (by decide : (4 : Fin 7) ≠ 0))
  have E1 : (1 - s) * ⟪g8, g8⟫ - t * ⟪g8, g6⟫ = 0 := by
    have : ⟪x 0 - x 4, x 3 - x 4⟫ = ⟪(-1 : ℝ) • g8 + (0 : ℝ) • g6, (-(1 - s)) • g8 + t • g6⟫ := by
      congr 1
      · rw [hg8]; module
      · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, v43]; module
    rw [this, r25bbl_inner_comb2] at hra
    linarith
  have E2 : (1 - t) * ⟪g6, g6⟫ - s * ⟪g8, g6⟫ = 0 := by
    have : ⟪x 0 - x 5, x 3 - x 5⟫ = ⟪(0 : ℝ) • g8 + (-1 : ℝ) • g6, s • g8 + (-(1 - t)) • g6⟫ := by
      congr 1
      · rw [hg6]; module
      · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, v53]; module
    rw [this, r25bbl_inner_comb2] at hr5
    linarith
  have hQ : ⟪x 3 - x 4, x 3 - x 5⟫ = ⟪(-(1 - s)) • g8 + t • g6, s • g8 + (-(1 - t)) • g6⟫ := by
    congr 1
    · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, v43]; module
    · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, v53]; module
  have hQt : t * ⟪x 3 - x 4, x 3 - x 5⟫ = (1 - s) * ⟪g8, g8⟫ * (1 - s - t) := by
    rw [hQ, r25bbl_inner_comb2]
    linear_combination (s + t - s * t - 1) * E1 - t ^ 2 * E2
  have key := r25bbl_alg hs ht hst hmu hA hQt hc4 (by rw [eN4, g4u] at hN4; exact hN4)
  obtain ⟨hM, hQne, hpos, hneg⟩ := key
  refine ⟨?_, ?_, ?_, ?_, ?_, hQne⟩
  · rw [eN6, g6u]; exact mul_neg_of_pos_of_neg hc6 (by linarith)
  · rw [g4u]; nlinarith [mul_pos hmu hM]
  · rw [g6u]; linarith
  · intro hq
    obtain ⟨a1, a2⟩ := hpos hq
    rw [eN8, g8u, eN2, g2u]
    exact ⟨mul_pos hc8 (by linarith), mul_neg_of_pos_of_neg hc2 (by linarith)⟩
  · intro hq
    obtain ⟨a1, a2⟩ := hneg hq
    rw [eN8, g8u, eN2, g2u]
    exact ⟨mul_neg_of_pos_of_neg hc8 (by linarith), mul_pos hc2 (by linarith)⟩


/-- Same, at `u = r25bbl_u F T s mu` (any facet `T`), with the two depth identities of section 4. -/
theorem r25bbl_signs_u (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (T : Fin 9) (s mu : ℝ) (hmu : 0 < mu) (hN4 : ⟪F.N 4, r25bbl_u F T s mu⟫ < 0) :
    ⟪F.N 6, r25bbl_u F T s mu⟫ < 0 ∧ ⟪x 4, r25bbl_u F T s mu⟫ < ⟪x 3, r25bbl_u F T s mu⟫ ∧
      ⟪x 5, r25bbl_u F T s mu⟫ < ⟪x 0, r25bbl_u F T s mu⟫ ∧
      (0 < ⟪x 3 - x 4, x 3 - x 5⟫ →
        0 < ⟪F.N 8, r25bbl_u F T s mu⟫ ∧ ⟪F.N 2, r25bbl_u F T s mu⟫ < 0) ∧
      (⟪x 3 - x 4, x 3 - x 5⟫ < 0 →
        ⟪F.N 8, r25bbl_u F T s mu⟫ < 0 ∧ 0 < ⟪F.N 2, r25bbl_u F T s mu⟫) ∧
      ⟪x 3 - x 4, x 3 - x 5⟫ ≠ 0 := by
  obtain ⟨a, b, c, d, e, f⟩ := r25bbl_signs F h4 h5 hra hb he hr5 (F.N T) (r25bbl_u F T s mu) s mu hmu rfl hN4
  refine ⟨a, ?_, ?_, d, e, f⟩
  · rw [inner_sub_left] at b; linarith
  · rw [inner_sub_left] at c; linarith

/-- **A5 from the sampled letters.**  On `R25bb` with `Q = <x3 - x4, x3 - x5> > 0`, the letters of `R25bbLet_A5`
that are not forced by the piece are: `<N4,u> < 0` (normalisation), `0345` down, `236` up, `012`, `016` down,
the depth letters `3 < 2`, `3 < 6`, `2 != 6` along `u`, `f_126(x3) < f_126(x4)` and `hoff`. -/
theorem r25bbl_A5_of_R25bb (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : 0 < ⟪x 3 - x 4, x 3 - x 5⟫) (s mu : ℝ) (hmu : 0 < mu)
    (hN4 : ⟪F.N 4, r25bbl_u F 5 s mu⟫ < 0) (hN3 : ⟪F.N 3, r25bbl_u F 5 s mu⟫ < 0)
    (hN7 : 0 < ⟪F.N 7, r25bbl_u F 5 s mu⟫) (hN0 : ⟪F.N 0, r25bbl_u F 5 s mu⟫ < 0)
    (hN1 : ⟪F.N 1, r25bbl_u F 5 s mu⟫ < 0)
    (d32 : ⟪x 3, r25bbl_u F 5 s mu⟫ < ⟪x 2, r25bbl_u F 5 s mu⟫)
    (d36 : ⟪x 3, r25bbl_u F 5 s mu⟫ < ⟪x 6, r25bbl_u F 5 s mu⟫)
    (d26 : ⟪x 2, r25bbl_u F 5 s mu⟫ ≠ ⟪x 6, r25bbl_u F 5 s mu⟫)
    (hf : F.f 5 (x 3) < F.f 5 (x 4)) (hoff : r25bbl_hoff F 5 2 6 3) : R25bbLet_A5 F := by
  obtain ⟨a, b, -, d, -, -⟩ := r25bbl_signs_u F h4 h5 hra hb he hr5 5 s mu hmu hN4
  exact ⟨s, mu, hmu, hN4, a, (d hQ).1, hN3, hN7, hN0, hN1, b, d32, d36, d26, hf, hoff⟩

/-- **A7 from the sampled letters** (`Q < 0`): `0345` down, `016` up, `126` nonzero, `0 < 2`, `0 < 6`, `2 != 6`
along `u`, `f_236(x0) < f_236(x5)`, `hoff`. -/
theorem r25bbl_A7_of_R25bb (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ < 0) (s mu : ℝ) (hmu : 0 < mu)
    (hN4 : ⟪F.N 4, r25bbl_u F 7 s mu⟫ < 0) (hN3 : ⟪F.N 3, r25bbl_u F 7 s mu⟫ < 0)
    (hN1 : 0 < ⟪F.N 1, r25bbl_u F 7 s mu⟫) (hN5 : ⟪F.N 5, r25bbl_u F 7 s mu⟫ ≠ 0)
    (d02 : ⟪x 0, r25bbl_u F 7 s mu⟫ < ⟪x 2, r25bbl_u F 7 s mu⟫)
    (d06 : ⟪x 0, r25bbl_u F 7 s mu⟫ < ⟪x 6, r25bbl_u F 7 s mu⟫)
    (d26 : ⟪x 2, r25bbl_u F 7 s mu⟫ ≠ ⟪x 6, r25bbl_u F 7 s mu⟫)
    (hf : F.f 7 (x 0) < F.f 7 (x 5)) (hoff : r25bbl_hoff F 7 6 2 0) : R25bbLet_A7 F := by
  obtain ⟨a, -, c, -, e, -⟩ := r25bbl_signs_u F h4 h5 hra hb he hr5 7 s mu hmu hN4
  obtain ⟨e1, e2⟩ := e hQ
  exact ⟨s, mu, hmu, hN4, a, e1, e2, hN3, hN1, hN5, c, d02, d06, d26, hf, hoff⟩

end Minimality.T24.OSpec
