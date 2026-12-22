module
public import Minimality.Type24OffOB1Res34
public import Minimality.Type24OffOB1J0AsmI
public import Minimality.Type24OffOB1Res35
public import Minimality.Type24OffOB1J0LetH


/-!
# Type24OffOB1J0II2Slab

J0 regime II, chord 64: the piece is the slab {gamma <= 1, t beta > 1} (j0close_tbe: not J0TiltOK forces t beta > 1, the rim 6 4 3 5 2 is RobUniLex at t beta = 1; j0close_ga: not J0DSOK forces gamma <= 1, J0DSEv / J0FarOff at gamma > 1); leaves j0close_R43 (not J64GL), j0close_D03p.  TODO lint: hst unused in j0close_tbe (kept for the II2 tree's call sites).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! J0 REGIME II2 CLOSURE (2026-12-02; nopert229/notes/RISK-OFFOB1-1201.md last section; scratch /mnt/nopert-data/scratch/j0close2).
Chord 64 frame `J64RA64w`: x4 = 0, x0 = a, x3 = b, x6 = c orthogonal, x5 = (m a + b)/t, x2 = alpha a + beta b + gamma c, m = s + t - 1.
The piece `ResJ0bF F s` on chord 64: the S2 pair `6 4` is orthogonal to `x3 - x4` and `x4 - x0` (`Q45S2AdjJ0`), so `LociJ0` and `J0LeftT` are automatic and the J0b inequality is `beta > 0`;
what is left is `not J0TiltOK`, `not J0DSOK`, `not JFaceOK`.  The first two are point-level (metric-free) conditions:
`not J0TiltOK` <=> `t beta > 1` (rims `6 4 0 5 2` always, `6 4 3 5 2` unless `t beta = 1`, are not unimodal),
`not J0DSOK` <=> `gamma <= 1` (J0DSEv holds with the pair (edge `2 6`, vertex `5`) iff `gamma > 1`; J0FarOff is `gamma > 1` on this chord). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### Helper lemmas (j0close3) -/

open Filter Topology in
theorem jc_ev_lt {f : ℝ → ℝ} (hf : Continuous f) (h : f 0 < 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < 0 :=
  Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (hf.continuousAt.eventually_lt continuousAt_const h)

open Filter Topology in
theorem jc_ev_inner (p q a b : ℝ³) (h : ⟪p, b⟫ < ⟪q, b⟫) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪p, b + ε • (-a)⟫ < ⟪q, b + ε • (-a)⟫ := by
  have hcu : Continuous (fun ε : ℝ => b + ε • (-a)) := by fun_prop
  have h1 : Continuous (fun ε : ℝ => ⟪p, b + ε • (-a)⟫) := continuous_const.inner hcu
  have h2 : Continuous (fun ε : ℝ => ⟪q, b + ε • (-a)⟫) := continuous_const.inner hcu
  exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (h1.continuousAt.eventually_lt h2.continuousAt (by simpa using h))

theorem jc_det3_comb (ea eb ec : ℝ³) (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) :
    det3 (a0 • ea + a1 • eb + a2 • ec) (b0 • ea + b1 • eb + b2 • ec)
        (c0 • ea + c1 • eb + c2 • ec) =
      (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) *
        det3 ea eb ec := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem jc_delta {a b c : ℝ³} (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (ha : 0 < ⟪a, a⟫) (hb : 0 < ⟪b, b⟫) (hc : 0 < ⟪c, c⟫) : det3 a b c ≠ 0 := by
  have g := Minimality.T24.Q45.gram_decomp a b c c
  have hca : ⟪c, a⟫ = 0 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪c, b⟫ = 0 := by rw [real_inner_comm]; exact hbc
  intro h
  rw [hab, hca, hcb, h] at g
  nlinarith [mul_pos (mul_pos ha hb) hc]

theorem jc_chi (a b c N p q : ℝ³) (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (ha : 0 < ⟪a, a⟫) (hb : 0 < ⟪b, b⟫) (hc : 0 < ⟪c, c⟫) (k al be ga qq rr : ℝ)
    (hN : N = k • c) (hp : p = qq • a + rr • b) (hq : q = al • a + be • b + ga • c) (hk : k ≠ 0)
    (hne : qq * be - rr * al ≠ 0) : ⟪N, cross p q⟫ ≠ 0 := by
  have hδ := jc_delta hab hac hbc ha hb hc
  have e : ⟪N, cross p q⟫ = det3 p q N := by rw [real_inner_comm]; rfl
  have hp' : p = qq • a + rr • b + (0 : ℝ) • c := by rw [hp]; module
  have hN' : N = (0 : ℝ) • a + (0 : ℝ) • b + k • c := by rw [hN]; module
  rw [e, hp', hq, hN', jc_det3_comb]
  refine mul_ne_zero ?_ hδ
  have hk2 : k * (qq * be - rr * al) ≠ 0 := mul_ne_zero hk hne
  intro h0; apply hk2; linear_combination h0

set_option maxHeartbeats 2000000 in
open Filter Topology in
theorem jc_ds_core (z : ZMod 4 → ℝ³) (o a b c : ℝ³) (al be ga q r : ℝ)
    (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (ha : 0 < ⟪a, a⟫) (hb : 0 < ⟪b, b⟫) (hc : 0 < ⟪c, c⟫)
    (hz0 : z 0 = o + c) (hz1 : z 1 = o) (hz2 : z 2 = o + q • a + r • b)
    (hz3 : z 3 = o + al • a + be • b + ga • c)
    (hga : 1 < ga) (hq : 0 < q) (hr : 0 < r) (hal : 0 < al) (hrb : r < be) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), DepthSepAt z (b + ε • (-a)) 3 2 := by
  have hδ := jc_delta hab hac hbc ha hb hc
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hca : ⟪c, a⟫ = 0 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪c, b⟫ = 0 := by rw [real_inner_comm]; exact hbc
  have hS : 0 < al + (ga - 1) * q := by nlinarith
  have hgq : 0 < (ga - 1) * q := by nlinarith
  have hcu : Continuous (fun ε : ℝ => b + ε • (-a)) := by fun_prop
  have hcd : ∀ e v : ℝ³, Continuous (fun ε : ℝ => det3 e v (b + ε • (-a))) := fun e v => by
    unfold det3; exact continuous_const.inner hcu
  have e0 : z 0 - z 3 = (-al) • a + (-be) • b + (1 - ga) • c := by rw [hz0, hz3]; module
  have v0 : z 0 - z 2 = (-q) • a + (-r) • b + (1 : ℝ) • c := by rw [hz0, hz2]; module
  have v1 : z 1 - z 2 = (-q) • a + (-r) • b + (0 : ℝ) • c := by rw [hz1, hz2]; module
  have v3 : z 3 - z 2 = (al - q) • a + (be - r) • b + ga • c := by rw [hz3, hz2]; module
  have v32 : z 2 - z 3 = (q - al) • a + (r - be) • b + (-ga) • c := by rw [hz3, hz2]; module
  have hb' : b = (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c := by module
  have d0 := jc_det3_comb a b c (-al) (-be) (1 - ga) (-q) (-r) 1 0 1 0
  have d1 := jc_det3_comb a b c (-al) (-be) (1 - ga) (-q) (-r) 0 0 1 0
  have d3 := jc_det3_comb a b c (-al) (-be) (1 - ga) (al - q) (be - r) ga 0 1 0
  have d5 := jc_det3_comb a b c (-al) (-be) (1 - ga) (q - al) (r - be) (-ga) 0 1 0
  rw [← e0, ← v0, ← hb'] at d0
  rw [← e0, ← v1, ← hb'] at d1
  rw [← e0, ← v3, ← hb'] at d3
  rw [← e0, ← v32, ← hb'] at d5
  have p0 : det3 (z 0 - z 3) (z 0 - z 2) b * det3 (z 0 - z 3) (z 2 - z 3) b < 0 := by
    rw [d0, d5]
    have h := mul_pos (mul_self_pos.2 hδ) (mul_pos hS hS)
    nlinarith
  have p1 : det3 (z 0 - z 3) (z 1 - z 2) b * det3 (z 0 - z 3) (z 2 - z 3) b < 0 := by
    rw [d1, d5]
    have h := mul_pos (mul_self_pos.2 hδ) (mul_pos hgq hS)
    nlinarith
  have p3 : det3 (z 0 - z 3) (z 3 - z 2) b * det3 (z 0 - z 3) (z 2 - z 3) b < 0 := by
    rw [d3, d5]
    have h := mul_pos (mul_self_pos.2 hδ) (mul_pos hS hS)
    nlinarith
  have q0 := jc_ev_lt (f := fun ε => det3 (z 0 - z 3) (z 0 - z 2) (b + ε • (-a)) *
    det3 (z 0 - z 3) (z 2 - z 3) (b + ε • (-a))) ((hcd _ _).mul (hcd _ _)) (by simp only [zero_smul, add_zero]; exact p0)
  have q1 := jc_ev_lt (f := fun ε => det3 (z 0 - z 3) (z 1 - z 2) (b + ε • (-a)) *
    det3 (z 0 - z 3) (z 2 - z 3) (b + ε • (-a))) ((hcd _ _).mul (hcd _ _)) (by simp only [zero_smul, add_zero]; exact p1)
  have q3 := jc_ev_lt (f := fun ε => det3 (z 0 - z 3) (z 3 - z 2) (b + ε • (-a)) *
    det3 (z 0 - z 3) (z 2 - z 3) (b + ε • (-a))) ((hcd _ _).mul (hcd _ _)) (by simp only [zero_smul, add_zero]; exact p3)
  have i3 := jc_ev_inner (z 2) (z 3) a b (by
    rw [hz2, hz3]
    simp only [inner_add_left, real_inner_smul_left, hcb]
    nlinarith [mul_pos hb (sub_pos.2 hrb)])
  have i0 := jc_ev_inner (z 0) (z 2) a b (by
    rw [hz0, hz2]
    simp only [inner_add_left, real_inner_smul_left, hcb]
    nlinarith [mul_pos hb hr])
  have i1 := jc_ev_inner (z 1) (z 2) a b (by
    rw [hz1, hz2]
    simp only [inner_add_left, real_inner_smul_left]
    nlinarith [mul_pos hb hr])
  filter_upwards [q0, q1, q3, i3, i0, i1] with ε hq0 hq1 hq3 hi3 hi0 hi1
  have h31 : (3 : ZMod 4) + 1 = 0 := by decide
  have hv : ((3 : ZMod 4) - 2).val = 1 := by decide
  refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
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

theorem jc_rank5 (z : ZMod 5 → ℝ × ℝ × ℝ)
    (L10 : LexLt3 (z 1) (z 0)) (L14 : LexLt3 (z 1) (z 4)) (L13 : LexLt3 (z 1) (z 3))
    (L12 : LexLt3 (z 1) (z 2)) (L04 : LexLt3 (z 0) (z 4)) (L03 : LexLt3 (z 0) (z 3))
    (L02 : LexLt3 (z 0) (z 2)) (L43 : LexLt3 (z 4) (z 3)) (L42 : LexLt3 (z 4) (z 2))
    (L32 : LexLt3 (z 3) (z 2)) : RobUniLex z := by
  let r : ZMod 5 → ℕ := fun i => [2, 1, 5, 4, 3].getD i.val 0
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

theorem jc_lp1 {a b c : ℝ} (h : 0 < a) : LexPos3 a b c := Or.inl h
theorem jc_lp2 {a b c : ℝ} (ha : a = 0) (h : 0 < b) : LexPos3 a b c := Or.inr ⟨ha, Or.inl h⟩
theorem jc_lp3 {a b c : ℝ} (ha : a = 0) (hb : b = 0) (h : 0 < c) : LexPos3 a b c :=
  Or.inr ⟨ha, Or.inr ⟨hb, h⟩⟩

/-! ### The frame at `x4` -/

theorem jc_orth {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧ ⟪x 0 - x 4, x 6 - x 4⟫ = 0 ∧ ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by
  have h := vm_orth (x := x) (show K0Ch64 x from ⟨hRA.1, hRA.2.1⟩) hd
  exact ⟨hRA.2.2, by rw [real_inner_comm]; exact h.1, by rw [real_inner_comm]; exact h.2⟩

theorem jc_x5 {s t : ℝ} (ht0 : 0 < t) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 5 - x 4 = ((s + t - 1) / t) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) := by
  have h1 : t • (x 5 - x 4) = (x 3 - x 4) + (s + t - 1) • (x 0 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hd
  have h2 : x 5 - x 4 = (1 / t) • (t • (x 5 - x 4)) := by
    rw [smul_smul, one_div, inv_mul_cancel₀ ht0.ne', one_smul]
  rw [h2, h1]
  have : t ≠ 0 := ht0.ne'
  module

theorem jc_x2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 2 - x 4 = vmAl x • (x 0 - x 4) + vmBe x • (x 3 - x 4) + vmGa x • (x 6 - x 4) :=
  vm_span F (show K0Ch64 x from ⟨hRA.1, hRA.2.1⟩) hRA.2.2 hd (x 2 - x 4)

theorem jc_N3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    F.N 3 = (F.f 3 (x 6) / vmC x) • (x 6 - x 4) := by
  have h := vm_span F (show K0Ch64 x from ⟨hRA.1, hRA.2.1⟩) hRA.2.2 hd (F.N 3)
  rw [F.inner_sub 3 0 4, F.inner_sub 3 3 4, F.inner_sub 3 6 4, F.zero 3 0 (by decide),
    F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at h
  simpa using h

theorem jc_f2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    F.f 3 (x 2) = vmGa x * F.f 3 (x 6) := by
  have e := vm_expand F (show K0Ch64 x from ⟨hRA.1, hRA.2.1⟩) hRA.2.2 hd 3 2
  rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at e
  unfold vmGa
  linarith [e]

theorem jc_coord (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (y : ℝ³) (α β γ : ℝ)
    (hy : y = α • (x 0 - x 4) + β • (x 3 - x 4) + γ • (x 6 - x 4)) :
    ⟪y, x 3 - x 4⟫ = β * vmB x ∧ ⟪y, x 4 - x 0⟫ = -(α * vmA x) ∧
      ⟪y, -F.N 3⟫ = -(γ * F.f 3 (x 6)) := by
  obtain ⟨hab, hac, hbc⟩ := jc_orth hRA hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hba : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hca : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hbc
  have hD : x 4 - x 0 = -(x 0 - x 4) := (neg_sub _ _).symm
  have hCne : vmC x ≠ 0 := hC.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [hy]
    simp only [inner_add_left, real_inner_smul_left, hab, hcb]
    unfold vmB; ring
  · rw [hy, hD]
    simp only [inner_neg_right, inner_add_left, real_inner_smul_left, hba, hca]
    unfold vmA; ring
  · rw [hy, jc_N3 F hRA hd]
    simp only [inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_smul_right, hac,
      hbc]
    unfold vmC at hCne ⊢
    field_simp
    ring

theorem jc_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (v w : Fin 7) (α β γ α' β' γ' : ℝ)
    (hv : x v - x 4 = α • (x 0 - x 4) + β • (x 3 - x 4) + γ • (x 6 - x 4))
    (hw : x w - x 4 = α' • (x 0 - x 4) + β' • (x 3 - x 4) + γ' • (x 6 - x 4))
    (h : LexPos3 (β' * vmB x - β * vmB x) (-(α' * vmA x) - -(α * vmA x))
      (-(γ' * F.f 3 (x 6)) - -(γ * F.f 3 (x 6)))) :
    LexLt3 (⟪x v, x 3 - x 4⟫, ⟪x v, x 4 - x 0⟫, ⟪x v, -F.N 3⟫)
      (⟪x w, x 3 - x 4⟫, ⟪x w, x 4 - x 0⟫, ⟪x w, -F.N 3⟫) := by
  have e : ∀ y : ℝ³, ⟪x w, y⟫ - ⟪x v, y⟫ = ⟪x w - x 4, y⟫ - ⟪x v - x 4, y⟫ := by
    intro y; rw [inner_sub_left, inner_sub_left]; ring
  obtain ⟨v1, v2, v3⟩ := jc_coord F hRA hd _ α β γ hv
  obtain ⟨w1, w2, w3⟩ := jc_coord F hRA hd _ α' β' γ' hw
  unfold LexLt3
  simp only [e, v1, v2, v3, w1, w2, w3]
  exact h

set_option maxHeartbeats 2000000 in
/-- Piece fact 1. -/
theorem j0close_tbe (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (ht1 : 1 < t) (htb : 1 ≤ t * vmBe x) (p : ResJ0bF F s) :
    1 < t * vmBe x := by
  by_contra hn
  have heq : t * vmBe x = 1 := le_antisymm (not_lt.1 hn) htb
  apply p.1.1.2
  right
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hbe : vmBe x = 1 / t := by field_simp; linarith
  have hm : 0 < s + t - 1 := by linarith
  have hf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have h5 := jc_x5 ht0 hd
  have h2 := jc_x2 F hRA hd
  have h6 : x 6 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    module
  have h4 : x 4 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    module
  have h3 : x 3 - x 4 = (0 : ℝ) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    module
  have h5' : x 5 - x 4 = ((s + t - 1) / t) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) +
      (0 : ℝ) • (x 6 - x 4) := by rw [h5]; module
  have hbpos : 0 < 1 / t := by positivity
  have hb1 : 1 / t < 1 := by rw [div_lt_one ht0]; exact ht1
  have hal : (s + t - 1) / t * vmBe x - 1 / t * vmAl x < 0 := by
    have : (s + t - 1) / t * vmBe x - 1 / t * vmAl x = ((s + t - 1) * vmBe x - vmAl x) / t := by
      ring
    rw [this]; exact div_neg_of_neg_of_pos (by linarith) ht0
  have hA' : 0 < vmAl x - (s + t - 1) / t := by
    rw [hbe] at hD; have : (s + t - 1) * (1 / t) = (s + t - 1) / t := by ring
    linarith
  refine jc_rank5 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact jc_lt F hRA hd 4 6 0 0 0 0 0 1 h4 h6 (jc_lp3 (by ring) (by ring) (by nlinarith))
  · exact jc_lt F hRA hd 4 2 0 0 0 (vmAl x) (vmBe x) (vmGa x) h4 h2 (jc_lp1 (by
      rw [hbe]; nlinarith [mul_pos hbpos hB]))
  · exact jc_lt F hRA hd 4 5 0 0 0 ((s + t - 1) / t) (1 / t) 0 h4 h5' (jc_lp1 (by
      nlinarith [mul_pos hbpos hB]))
  · exact jc_lt F hRA hd 4 3 0 0 0 0 1 0 h4 h3 (jc_lp1 (by nlinarith))
  · exact jc_lt F hRA hd 6 2 0 0 1 (vmAl x) (vmBe x) (vmGa x) h6 h2 (jc_lp1 (by
      rw [hbe]; nlinarith [mul_pos hbpos hB]))
  · exact jc_lt F hRA hd 6 5 0 0 1 ((s + t - 1) / t) (1 / t) 0 h6 h5' (jc_lp1 (by
      nlinarith [mul_pos hbpos hB]))
  · exact jc_lt F hRA hd 6 3 0 0 1 0 1 0 h6 h3 (jc_lp1 (by nlinarith))
  · exact jc_lt F hRA hd 2 5 (vmAl x) (vmBe x) (vmGa x) ((s + t - 1) / t) (1 / t) 0 h2 h5'
      (jc_lp2 (by rw [hbe]; ring) (by nlinarith [mul_pos hA hA']))
  · exact jc_lt F hRA hd 2 3 (vmAl x) (vmBe x) (vmGa x) 0 1 0 h2 h3
      (jc_lp1 (by rw [hbe]; nlinarith [mul_pos (sub_pos.2 hb1) hB]))
  · exact jc_lt F hRA hd 5 3 ((s + t - 1) / t) (1 / t) 0 0 1 0 h5' h3
      (jc_lp1 (by nlinarith [mul_pos (sub_pos.2 hb1) hB]))

set_option maxHeartbeats 2000000 in
/-- Piece fact 2. -/
theorem j0close_ga (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (ht1 : 1 < t) (htb : 1 < t * vmBe x) (p : ResJ0bF F s) :
    vmGa x ≤ 1 := by
  by_contra hn
  have hga : 1 < vmGa x := not_le.1 hn
  apply p.1.2
  obtain ⟨hab, hac, hbc⟩ := jc_orth hRA hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm : 0 < s + t - 1 := by linarith
  have hf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have h5 := jc_x5 ht0 hd
  have h2 := jc_x2 F hRA hd
  have hbe : 1 / t < vmBe x := by rw [div_lt_iff₀ ht0]; linarith
  have hbpos : 0 < 1 / t := by positivity
  have hal : 0 < vmAl x := by nlinarith [mul_pos hm (hbpos.trans hbe)]
  refine ⟨⟨3, 2, ?_⟩, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
  · have hD' : x 4 - x 0 = -(x 0 - x 4) := (neg_sub _ _).symm
    have key := jc_ds_core (fun i => x (quad 6 4 5 2 i)) (x 4) (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)
      (vmAl x) (vmBe x) (vmGa x) ((s + t - 1) / t) (1 / t) hab hac hbc
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (by show x 6 = _; module) (by show x 4 = _; module)
      (by show x 5 = _; rw [sub_eq_iff_eq_add'.1 h5]; module)
      (by show x 2 = _; rw [sub_eq_iff_eq_add'.1 h2]; module)
      hga (by positivity) hbpos hal hbe
    rw [hD']
    exact key
  · rw [jc_f2 F hRA hd]; nlinarith
  · refine jc_chi (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) (F.N 3) (x 5 - x 4) (x 2 - x 4) hab hac hbc
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (F.f 3 (x 6) / vmC x) (vmAl x) (vmBe x) (vmGa x) ((s + t - 1) / t) (1 / t)
      (jc_N3 F hRA hd) h5 h2 (div_ne_zero hf6.ne hC.ne') ?_
    have : (s + t - 1) / t * vmBe x - 1 / t * vmAl x = ((s + t - 1) * vmBe x - vmAl x) / t := by
      ring
    rw [this]; exact div_ne_zero (by linarith) ht0.ne'

/-- The R43 leaf (landed pieces: `j64GL_of`): `not J64GL F` and no facet cell give a lex cell. -/
theorem j0close_R43 (F : S0xFac 9 s0x_S24 x) (hG : ¬ J64GL F) (hC : ¬ Z0.FacetCellF F) : Gen.LexAny F := by
  by_contra hL
  exact hG (j64GL_of F hL hC)

/-- The D03p leaf (landed `a133_D03p`) with its literal hypotheses as one conjunction. -/
def J0cD03p (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  1 < oblX0 x 3 ∧ 1 ≤ t ∧ vmAl x * vmA x < vmB x * vmBe x ∧
    vmB x * (t * vmBe x - 1) < (t * vmAl x - (s + t - 1)) * vmA x

theorem j0close_D03p (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h : J0cD03p x s t) : Gen.LexAny F :=
  a133_D03p F hRA hd ht0 hst h.1 h.2.1 h.2.2.1 h.2.2.2


end Minimality.T24.OSpec
