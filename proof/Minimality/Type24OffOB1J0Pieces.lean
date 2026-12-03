module

public import Minimality.Type24OffOB1J0II2Slab
public import Minimality.Type24OffOB1J0II2GL
public import Minimality.Type24OffOB1J0II2Strata
public import Minimality.Type24OffOB1J0AsmIII

/-!
# Type24OffOB1J0Pieces

J0 pieces on chord 64 (slab method, RISK-OFFOB1-1201 J0 REGIMES I III IV SLAB METHOD): j0r_far (J0FarOff from gamma > 1, Delta != 0, any regime), regime III piece is the metric-free slab (j0r3_ga: not J0DSOK -> gamma <= 1; j0r3_tilt: not J0TiltOK -> s <= 1, m < al t), J64GL strata on the pieces (j0r_gl for Delta < 0, j0r1_gl for Delta > 0; identities jr_X, jr_Y, jr_q).  TODO lint: unused hypotheses kept for call sites (j0r_far hs hst, j0r3_ga hs1, j0r3_tilt hs, j0r_gl hst htb, j0r1_gl hst).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### j0r_far -/

theorem j0r_far (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : (s + t - 1) * vmBe x ≠ vmAl x) (hga : 1 < vmGa x) : J0FarOff F := by
  obtain ⟨hab, hac, hbc⟩ := jc_orth hRA hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have h5 := jc_x5 ht0 hd
  have h2 := jc_x2 F hRA hd
  refine Or.inr (Or.inl ⟨?_, ?_⟩)
  · rw [jc_f2 F hRA hd]; nlinarith
  · refine jc_chi (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) (F.N 3) (x 5 - x 4) (x 2 - x 4) hab hac hbc
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (F.f 3 (x 6) / vmC x) (vmAl x) (vmBe x) (vmGa x) ((s + t - 1) / t) (1 / t)
      (jc_N3 F hRA hd) h5 h2 (div_ne_zero hf6.ne hC.ne') ?_
    have : (s + t - 1) / t * vmBe x - 1 / t * vmAl x = ((s + t - 1) * vmBe x - vmAl x) / t := by
      ring
    rw [this]; exact div_ne_zero (sub_ne_zero.2 hD) ht0.ne'

/-! ### j0r3_ga: depth-separation core at the base `-a`, any direction -/

open Filter Topology in
theorem jr_ds_gen (z : ZMod 4 → ℝ³) (B D : ℝ³)
    (p0 : det3 (z 0 - z 3) (z 0 - z 2) B * det3 (z 0 - z 3) (z 2 - z 3) B < 0)
    (p1 : det3 (z 0 - z 3) (z 1 - z 2) B * det3 (z 0 - z 3) (z 2 - z 3) B < 0)
    (p3 : det3 (z 0 - z 3) (z 3 - z 2) B * det3 (z 0 - z 3) (z 2 - z 3) B < 0)
    (i3 : ⟪z 3, B⟫ < ⟪z 2, B⟫) (i0 : ⟪z 2, B⟫ < ⟪z 0, B⟫) (i1 : ⟪z 2, B⟫ < ⟪z 1, B⟫) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), DepthSepAt z (B + ε • D) 3 2 := by
  have hcu : Continuous (fun ε : ℝ => B + ε • D) := by fun_prop
  have hcd : ∀ e v : ℝ³, Continuous (fun ε : ℝ => det3 e v (B + ε • D)) := fun e v => by
    unfold det3; exact continuous_const.inner hcu
  have hci : ∀ p q : ℝ³, ⟪p, B⟫ < ⟪q, B⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪p, B + ε • D⟫ < ⟪q, B + ε • D⟫ := by
    intro p q h
    have h1 : Continuous (fun ε : ℝ => ⟪p, B + ε • D⟫) := continuous_const.inner hcu
    have h2 : Continuous (fun ε : ℝ => ⟪q, B + ε • D⟫) := continuous_const.inner hcu
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (h1.continuousAt.eventually_lt h2.continuousAt (by simpa using h))
  have q0 := jc_ev_lt (f := fun ε => det3 (z 0 - z 3) (z 0 - z 2) (B + ε • D) *
    det3 (z 0 - z 3) (z 2 - z 3) (B + ε • D)) ((hcd _ _).mul (hcd _ _))
    (by simp only [zero_smul, add_zero]; exact p0)
  have q1 := jc_ev_lt (f := fun ε => det3 (z 0 - z 3) (z 1 - z 2) (B + ε • D) *
    det3 (z 0 - z 3) (z 2 - z 3) (B + ε • D)) ((hcd _ _).mul (hcd _ _))
    (by simp only [zero_smul, add_zero]; exact p1)
  have q3 := jc_ev_lt (f := fun ε => det3 (z 0 - z 3) (z 3 - z 2) (B + ε • D) *
    det3 (z 0 - z 3) (z 2 - z 3) (B + ε • D)) ((hcd _ _).mul (hcd _ _))
    (by simp only [zero_smul, add_zero]; exact p3)
  filter_upwards [q0, q1, q3, hci _ _ i3, hci _ _ i0, hci _ _ i1] with ε hq0 hq1 hq3 hi3 hi0 hi1
  have h31 : (3 : ZMod 4) + 1 = 0 := by decide
  have hv : ((3 : ZMod 4) - 2).val = 1 := by decide
  refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · intro j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 3 := by revert j; decide
    rw [h31]
    rcases hj' with rfl | rfl | rfl
    · exact hq0
    · exact hq1
    · exact hq3
  · intro s hs hs1
    rw [hv] at hs1
    have : s = 1 := by omega
    subst this
    have e : (2 : ZMod 4) + ((1 : ℕ) : ZMod 4) = 3 := by decide
    rw [e]; exact hi3
  · intro s hs1 hs4
    rw [hv] at hs1
    interval_cases s
    · have e : (2 : ZMod 4) + ((2 : ℕ) : ZMod 4) = 0 := by decide
      rw [e]; exact hi0
    · have e : (2 : ZMod 4) + ((3 : ℕ) : ZMod 4) = 1 := by decide
      rw [e]; exact hi1

set_option maxHeartbeats 2000000 in
open Filter Topology in
theorem jr_ds_c (z : ZMod 4 → ℝ³) (o a b c D : ℝ³) (al be ga q r : ℝ)
    (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (ha : 0 < ⟪a, a⟫) (hb : 0 < ⟪b, b⟫) (hc : 0 < ⟪c, c⟫)
    (hz0 : z 0 = o + c) (hz1 : z 1 = o) (hz2 : z 2 = o + q • a + r • b)
    (hz3 : z 3 = o + al • a + be • b + ga • c)
    (hga : 1 < ga) (hq : 0 < q) (hr : 0 < r) (hal : q < al) (hrb : r < be) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), DepthSepAt z (-a + ε • D) 3 2 := by
  have hδ := jc_delta hab hac hbc ha hb hc
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hca : ⟪c, a⟫ = 0 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪c, b⟫ = 0 := by rw [real_inner_comm]; exact hbc
  have hgr : 0 < r * (ga - 1) := mul_pos hr (sub_pos.2 hga)
  have hbe : 0 < be := by linarith
  have e0 : z 0 - z 3 = (-al) • a + (-be) • b + (1 - ga) • c := by rw [hz0, hz3]; module
  have v0 : z 0 - z 2 = (-q) • a + (-r) • b + (1 : ℝ) • c := by rw [hz0, hz2]; module
  have v1 : z 1 - z 2 = (-q) • a + (-r) • b + (0 : ℝ) • c := by rw [hz1, hz2]; module
  have v3 : z 3 - z 2 = (al - q) • a + (be - r) • b + ga • c := by rw [hz3, hz2]; module
  have v32 : z 2 - z 3 = (q - al) • a + (r - be) • b + (-ga) • c := by rw [hz3, hz2]; module
  have hB : -a = (-1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c := by module
  have d0 := jc_det3_comb a b c (-al) (-be) (1 - ga) (-q) (-r) 1 (-1) 0 0
  have d1 := jc_det3_comb a b c (-al) (-be) (1 - ga) (-q) (-r) 0 (-1) 0 0
  have d3 := jc_det3_comb a b c (-al) (-be) (1 - ga) (al - q) (be - r) ga (-1) 0 0
  have d5 := jc_det3_comb a b c (-al) (-be) (1 - ga) (q - al) (r - be) (-ga) (-1) 0 0
  rw [← e0, ← v0, ← hB] at d0
  rw [← e0, ← v1, ← hB] at d1
  rw [← e0, ← v3, ← hB] at d3
  rw [← e0, ← v32, ← hB] at d5
  have key : ∀ M N : ℝ, 0 < M → N < 0 → (M * det3 a b c) * (N * det3 a b c) < 0 := by
    intro M N hM hN
    have := mul_self_pos.2 hδ
    nlinarith [mul_pos hM (neg_pos.2 hN)]
  refine jr_ds_gen z (-a) D ?_ ?_ ?_ ?_ ?_ ?_
  · rw [d0, d5]; exact key _ _ (by nlinarith) (by nlinarith)
  · rw [d1, d5]; exact key _ _ (by nlinarith) (by nlinarith)
  · rw [d3, d5]; exact key _ _ (by nlinarith) (by nlinarith)
  · rw [hz2, hz3]
    simp only [inner_neg_right, inner_add_left, real_inner_smul_left, hba, hca]
    nlinarith [mul_pos ha (sub_pos.2 hal)]
  · rw [hz0, hz2]
    simp only [inner_neg_right, inner_add_left, real_inner_smul_left, hba, hca]
    nlinarith [mul_pos ha hq]
  · rw [hz1, hz2]
    simp only [inner_neg_right, inner_add_left, real_inner_smul_left, hba, hca]
    nlinarith [mul_pos ha hq]

theorem j0r3_ga (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : vmAl x < (s + t - 1) * vmBe x) (hs1 : s ≤ 1) (hm : s + t - 1 < vmAl x * t)
    (hDS : ¬ J0DSOK F (x 4 - x 0) (x 5 - x 0)) : vmGa x ≤ 1 := by
  by_contra hn
  have hga : 1 < vmGa x := not_le.1 hn
  apply hDS
  obtain ⟨hab, hac, hbc⟩ := jc_orth hRA hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hmp : 0 < s + t - 1 := by linarith
  have h5 := jc_x5 ht0 hd
  have h2 := jc_x2 F hRA hd
  have h1 : 0 < (s + t - 1) * (t * vmBe x - 1) := by
    nlinarith [mul_pos ht0 (sub_pos.2 hD)]
  have h1' : 0 < t * vmBe x - 1 := (mul_pos_iff_of_pos_left hmp).1 h1
  have hbe : 1 / t < vmBe x := by rw [div_lt_iff₀ ht0]; linarith
  have hbpos : 0 < 1 / t := by positivity
  have hal : (s + t - 1) / t < vmAl x := by rw [div_lt_iff₀ ht0]; linarith
  refine ⟨⟨3, 2, ?_⟩, j0r_far F hRA hd hs ht0 hst hD.ne' hga⟩
  have hD' : x 4 - x 0 = -(x 0 - x 4) := (neg_sub _ _).symm
  rw [hD']
  exact jr_ds_c (fun i => x (quad 6 4 5 2 i)) (x 4) (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) (x 5 - x 0)
    (vmAl x) (vmBe x) (vmGa x) ((s + t - 1) / t) (1 / t) hab hac hbc
    (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
    (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
    (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
    (by show x 6 = _; module) (by show x 4 = _; module)
    (by show x 5 = _; rw [sub_eq_iff_eq_add'.1 h5]; module)
    (by show x 2 = _; rw [sub_eq_iff_eq_add'.1 h2]; module)
    hga (div_pos hmp ht0) hbpos hal hbe

/-! ### j0r3_tilt -/

theorem jr_rank5b (z : ZMod 5 → ℝ × ℝ × ℝ)
    (L23 : LexLt3 (z 2) (z 3)) (L24 : LexLt3 (z 2) (z 4)) (L20 : LexLt3 (z 2) (z 0))
    (L21 : LexLt3 (z 2) (z 1)) (L34 : LexLt3 (z 3) (z 4)) (L30 : LexLt3 (z 3) (z 0))
    (L31 : LexLt3 (z 3) (z 1)) (L40 : LexLt3 (z 4) (z 0)) (L41 : LexLt3 (z 4) (z 1))
    (L01 : LexLt3 (z 0) (z 1)) : RobUniLex z := by
  let r : ZMod 5 → ℕ := fun i => [4, 5, 1, 2, 3].getD i.val 0
  have key : ∀ B : ZMod 5, ∀ b c d : ℕ, 0 < b → b < c → c < d → d < 5 →
      (r B < r (B + b) ∨ r (B + c) < r (B + b) ∨ r B < r (B + d) ∨ r (B + c) < r (B + d)) := by
    intro B b c d hb hbc hcd hd
    interval_cases d <;> interval_cases c <;> interval_cases b <;> revert B <;> decide
  have hr : ∀ i j, r i < r j → LexLt3 (z i) (z j) := by
    have hi : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    intro i j h
    rcases hi i with rfl | rfl | rfl | rfl | rfl <;> rcases hi j with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd h (by decide) | assumption
  intro B b c d hb hbc hcd hd
  rcases key B b c d hb hbc hcd hd with h | h | h | h
  · exact Or.inl (hr _ _ h)
  · exact Or.inr (Or.inl (hr _ _ h))
  · exact Or.inr (Or.inr (Or.inl (hr _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (hr _ _ h)))

theorem jr_coord2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (μ ρ : ℝ)
    (hx : x 5 - x 0 = (μ - 1) • (x 0 - x 4) + ρ • (x 3 - x 4)) (y : ℝ³) (α β γ : ℝ)
    (hy : y = α • (x 0 - x 4) + β • (x 3 - x 4) + γ • (x 6 - x 4)) :
    ⟪y, x 4 - x 0⟫ = -(α * vmA x) ∧ ⟪y, x 5 - x 0⟫ = α * (μ - 1) * vmA x + β * ρ * vmB x ∧
      ⟪y, F.N 3⟫ = γ * F.f 3 (x 6) := by
  obtain ⟨-, h1, h3⟩ := jc_coord F hRA hd y α β γ hy
  obtain ⟨hab, hac, hbc⟩ := jc_orth hRA hd
  refine ⟨h1, ?_, ?_⟩
  · have e : x 5 - x 0 = (μ - 1) • (x 0 - x 4) + ρ • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
      rw [hx]; module
    rw [hy, e, jg_ip _ _ _ hab hac hbc]
    unfold vmA vmB; ring
  · rw [inner_neg_right] at h3; linarith

theorem jr_lt2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (μ ρ : ℝ)
    (hx : x 5 - x 0 = (μ - 1) • (x 0 - x 4) + ρ • (x 3 - x 4)) (v w : Fin 7)
    (α β γ α' β' γ' : ℝ)
    (hv : x v - x 4 = α • (x 0 - x 4) + β • (x 3 - x 4) + γ • (x 6 - x 4))
    (hw : x w - x 4 = α' • (x 0 - x 4) + β' • (x 3 - x 4) + γ' • (x 6 - x 4))
    (h : LexPos3 (-(α' * vmA x) - -(α * vmA x))
      ((α' * (μ - 1) * vmA x + β' * ρ * vmB x) - (α * (μ - 1) * vmA x + β * ρ * vmB x))
      (γ' * F.f 3 (x 6) - γ * F.f 3 (x 6))) :
    LexLt3 (⟪x v, x 4 - x 0⟫, ⟪x v, x 5 - x 0⟫, ⟪x v, F.N 3⟫)
      (⟪x w, x 4 - x 0⟫, ⟪x w, x 5 - x 0⟫, ⟪x w, F.N 3⟫) := by
  have e : ∀ y : ℝ³, ⟪x w, y⟫ - ⟪x v, y⟫ = ⟪x w - x 4, y⟫ - ⟪x v - x 4, y⟫ := by
    intro y; rw [inner_sub_left, inner_sub_left]; ring
  obtain ⟨v1, v2, v3⟩ := jr_coord2 F hRA hd μ ρ hx _ α β γ hv
  obtain ⟨w1, w2, w3⟩ := jr_coord2 F hRA hd μ ρ hx _ α' β' γ' hw
  unfold LexLt3
  simp only [e, v1, v2, v3, w1, w2, w3]
  exact h

set_option maxHeartbeats 2000000 in
theorem j0r3_tilt (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : vmAl x < (s + t - 1) * vmBe x) (hs1 : s ≤ 1) (hm : s + t - 1 ≤ vmAl x * t)
    (hT : ¬ J0TiltOK F (x 4 - x 0) (x 5 - x 0)) : s + t - 1 < vmAl x * t := by
  by_contra hn
  have heq : s + t - 1 = vmAl x * t := le_antisymm hm (not_lt.1 hn)
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hmp : 0 < s + t - 1 := by linarith
  have hf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have h5 := jc_x5 ht0 hd
  have h2 := jc_x2 F hRA hd
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (s + t - 1) / t := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / t := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hμ0 : 0 < μ := by rw [hμ]; exact div_pos hmp ht0
  have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one ht0]; linarith
  have hal : vmAl x = μ := by rw [hμ, eq_div_iff ht0.ne']; linarith
  have h1 : 0 < (s + t - 1) * (t * vmBe x - 1) := by
    linarith [mul_pos ht0 (sub_pos.2 hD)]
  have h1' : 0 < t * vmBe x - 1 := (mul_pos_iff_of_pos_left hmp).1 h1
  have hbe : ρ < vmBe x := by rw [hρ, div_lt_iff₀ ht0]; linarith
  have hbe0 : 0 < vmBe x := hρ0.trans hbe
  have hx : x 5 - x 0 = (μ - 1) • (x 0 - x 4) + ρ • (x 3 - x 4) := by
    rw [show x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) by abel, h5, hμ, hρ]; module
  have h5' : x 5 - x 4 = μ • (x 0 - x 4) + ρ • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [h5, hμ, hρ]; module
  have h0 : x 0 - x 4 = (1 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    module
  have h6 : x 6 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    module
  have h4 : x 4 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    module
  have hμA : 0 < μ * vmA x := mul_pos hμ0 hA
  refine hT (Or.inl (jr_rank5b _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  · refine jr_lt2 F hRA hd μ ρ hx 0 5 1 0 0 μ ρ 0 h0 h5' ?_
    rcases hμ1.lt_or_eq with h | h
    · exact jc_lp1 (by linarith [mul_pos hA (sub_pos.2 h)])
    · exact jc_lp2 (by rw [h]; ring) (by rw [h]; linarith [mul_pos (mul_pos hρ0 hρ0) hB])
  · refine jr_lt2 F hRA hd μ ρ hx 0 2 1 0 0 (vmAl x) (vmBe x) (vmGa x) h0 h2 ?_
    rcases hμ1.lt_or_eq with h | h
    · exact jc_lp1 (by rw [hal]; linarith [mul_pos hA (sub_pos.2 h)])
    · exact jc_lp2 (by rw [hal, h]; ring)
        (by rw [hal, h]; linarith [mul_pos (mul_pos hbe0 hρ0) hB])
  · exact jr_lt2 F hRA hd μ ρ hx 0 6 1 0 0 0 0 1 h0 h6 (jc_lp1 (by linarith))
  · exact jr_lt2 F hRA hd μ ρ hx 0 4 1 0 0 0 0 0 h0 h4 (jc_lp1 (by linarith))
  · exact jr_lt2 F hRA hd μ ρ hx 5 2 μ ρ 0 (vmAl x) (vmBe x) (vmGa x) h5' h2
      (jc_lp2 (by rw [hal]; ring)
        (by rw [hal]; linarith [mul_pos (mul_pos (sub_pos.2 hbe) hρ0) hB]))
  · exact jr_lt2 F hRA hd μ ρ hx 5 6 μ ρ 0 0 0 1 h5' h6 (jc_lp1 (by linarith))
  · exact jr_lt2 F hRA hd μ ρ hx 5 4 μ ρ 0 0 0 0 h5' h4 (jc_lp1 (by linarith))
  · exact jr_lt2 F hRA hd μ ρ hx 2 6 (vmAl x) (vmBe x) (vmGa x) 0 0 1 h2 h6
      (jc_lp1 (by rw [hal]; linarith))
  · exact jr_lt2 F hRA hd μ ρ hx 2 4 (vmAl x) (vmBe x) (vmGa x) 0 0 0 h2 h4
      (jc_lp1 (by rw [hal]; linarith))
  · exact jr_lt2 F hRA hd μ ρ hx 6 4 0 0 1 0 0 0 h6 h4
      (jc_lp3 (by ring) (by ring) (by linarith))

/-! ### GL strata -/

theorem jr_X (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    ⟪x 5 - x 4, w25 x⟫ = -(s * (vmAl x - (s + t - 1) * vmBe x) * vmA x * vmB x / t ^ 2) := by
  obtain ⟨cP, cQ, cV3, cX1, cX2, cY1, cY2, cY3⟩ := jg_coords F hRA hd ht0
  rw [j64g_iw25, cX1, cX2, cP, cQ, jg_X ht0 rfl rfl]

theorem jr_Y (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    ⟪x 5 - x 4, w24 x⟫ = -(vmA x * vmB x * (vmAl x - (s + t - 1) * vmBe x) / t) := by
  obtain ⟨cP, cQ, cV3, cX1, cX2, cY1, cY2, cY3⟩ := jg_coords F hRA hd ht0
  rw [j64g_iw24, cY3, cY2, cY1, cX2]
  have ht : t ≠ 0 := ht0.ne'
  field_simp
  ring

theorem jr_q (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    ⟪x 4 - x 0, x 5 - x 0⟫ = (1 - s) / t * vmA x := by
  obtain ⟨hab, hac, hbc⟩ := jc_orth hRA hd
  have h5 := jc_x5 (x := x) ht0 hd
  have ht : t ≠ 0 := ht0.ne'
  have e1 : x 4 - x 0 = (-1 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    module
  have e2 : x 5 - x 0 = ((s - 1) / t) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) + (0:ℝ) • (x 6 - x 4) := by
    have : x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) := by abel
    rw [this, h5]
    match_scalars <;> field_simp <;> ring
  rw [e1, e2, jg_ip _ _ _ hab hac hbc]
  unfold vmA; ring

theorem j0r_gl (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hD : vmAl x < (s + t - 1) * vmBe x) (hs1 : s < 1) (htb : 1 < t * vmBe x)
    (hG : J64GL F) :
    ¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∨
    ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ ∨
    (⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) ∨
    (⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫ ∧ ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) ∨
    (⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫ ∧ ⟪F.N 6, w24 x⟫ = 0) := by
  by_contra hN
  push Not at hN
  obtain ⟨⟨hV2, hV3⟩, hk, hd3, hd4, hd5⟩ := hN
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hX : 0 < ⟪x 5 - x 4, w25 x⟫ := by
    rw [jr_X F hRA hd ht0]
    have : 0 < s * ((s + t - 1) * vmBe x - vmAl x) * vmA x * vmB x / t ^ 2 := by
      have : 0 < (s + t - 1) * vmBe x - vmAl x := by linarith
      positivity
    have e : -(s * (vmAl x - (s + t - 1) * vmBe x) * vmA x * vmB x / t ^ 2) =
        s * ((s + t - 1) * vmBe x - vmAl x) * vmA x * vmB x / t ^ 2 := by ring
    rw [e]; exact this
  have hY : 0 < ⟪x 5 - x 4, w24 x⟫ := by
    rw [jr_Y F hRA hd ht0]
    have : 0 < vmA x * vmB x * ((s + t - 1) * vmBe x - vmAl x) / t := by
      have : 0 < (s + t - 1) * vmBe x - vmAl x := by linarith
      positivity
    have e : -(vmA x * vmB x * (vmAl x - (s + t - 1) * vmBe x) / t) =
        vmA x * vmB x * ((s + t - 1) * vmBe x - vmAl x) / t := by ring
    rw [e]; exact this
  have hq : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [jr_q hRA hd ht0]
    have : 0 < 1 - s := by linarith
    positivity
  rcases hG hRA.1 hRA.2.1 hRA.2.2 h4 h5 hcor hV2 hV3 with h | h | h | h
  · exact hk h
  · exact hd3 h.1 h.2
  · obtain ⟨h25, h26, hh⟩ := h
    rcases hh with hh | hh | hh
    · linarith
    · exact hd4 h25 hh.2
    · linarith [hh.1]
  · obtain ⟨h25, h26, h6, hh⟩ := h
    rcases hh with hh | hh
    · linarith
    · exact hd5 h25 h26 hh.1

theorem j0r1_gl (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : s < 1)
    (hG : J64GL F) :
    ¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∨
    ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ ∨
    (⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) := by
  by_contra hN
  push Not at hN
  obtain ⟨⟨hV2, hV3⟩, hk, hd3⟩ := hN
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hΔ : 0 < vmAl x - (s + t - 1) * vmBe x := by linarith
  have hX : ⟪x 5 - x 4, w25 x⟫ < 0 := by
    rw [jr_X F hRA hd ht0]
    have : 0 < s * (vmAl x - (s + t - 1) * vmBe x) * vmA x * vmB x / t ^ 2 := by positivity
    linarith
  have hY : ⟪x 5 - x 4, w24 x⟫ < 0 := by
    rw [jr_Y F hRA hd ht0]
    have : 0 < vmA x * vmB x * (vmAl x - (s + t - 1) * vmBe x) / t := by positivity
    linarith
  have hq : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [jr_q hRA hd ht0]
    have : 0 < 1 - s := by linarith
    positivity
  rcases hG hRA.1 hRA.2.1 hRA.2.2 h4 h5 hcor hV2 hV3 with h | h | h | h
  · exact hk h
  · exact hd3 h.1 h.2
  · obtain ⟨h25, h26, hh⟩ := h
    rcases hh with hh | hh | hh
    · linarith
    · linarith [hh.1]
    · linarith [hh.1]
  · obtain ⟨h25, h26, h6, hh⟩ := h
    rcases hh with hh | hh
    · linarith
    · linarith [hh.2]

end Minimality.T24.OSpec
