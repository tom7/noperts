module

public import Minimality.RimCellConv
public import Minimality.SilS0XA

@[expose] public section

/-!
# The turn-cone lemma, type-agnostic

Setting (the `RimCell` conventions of `Minimality/RimCellConv.lean`): a rim is `y : ZMod k → Fin 3 → ℝ`,
`omega u x z = det (x, z, u)`, and `convSet y = {u | ∀ i, 0 < omega u (y (i+1) - y i) (y (i+2) - y i)}` is
the open turn cone `P_R` (`omega u (e_i) (e_i + e_{i+1}) = τ_{i+1}(u)`).  A depth covector is any
`η : Fin 3 → ℝ`, the depths are `η ⬝ᵥ y i` (with a metric `G`, `η = G v`).

* `ConvAlong y u`: every cyclically ordered triple of the rim turns strictly left along `u` (the projected rim is a
  strictly convex polygon in the given cyclic order).  `WeakTurn y u`: the consecutive turns are `≥ 0` (the closure
  of `P_R` when `P_R ≠ ∅`).
* **Lemma A** `convAlong_of_mem_convSet`: strictly convex along one `p`, then along every `c ∈ P_R` (this is
  `RimCell.strict_of_conv_path`, no winding numbers).  `convAlong_four`: for `k = 4` every `c ∈ P_R` (no base view).
  `convAlong_of_mem_cellSet`: a view of the open rim cell (tope) is a base view.
* **Lemma B** `robUni_of_convAlong` / `robUni_of_mem_convSet`: `η ≠ 0`, `η ⬝ᵥ w = 0`, `w` strictly convex (or
  `w ∈ P_R` with a base view) give `RobUni` on the depths.  Core: `quartet_core` (one Plücker identity).
* **Lemma C** `turnCone_nonneg`: base view `p`, `v` weakly in `P_R`, `0 < η ⬝ᵥ v`, `RobUni` fails on the depths of
  `η`; then `0 ≤ η ⬝ᵥ w` for every `w` weakly in `P_R`.  `turnCone_pos`: a strict alternating quartet gives
  `0 < η ⬝ᵥ w` for `w ≠ 0`.  `_four` variants need no base view; `_R3` variants are stated in `ℝ³` with `det3`
  and `⟪·,·⟫`.  `turnCone_row`: the same for a rim of either orientation.
-/

set_option autoImplicit false

namespace Minimality.TurnCone

open Finset Matrix Filter Topology
open scoped RealInnerProductSpace
open Minimality.RimCell Minimality.H21

/-- The rim `y` is a strictly convex polygon along `u`: every cyclically ordered triple turns left. -/
def ConvAlong {k : ℕ} (y : ZMod k → Fin 3 → ℝ) (u : Fin 3 → ℝ) : Prop :=
  ∀ i j l : ZMod k, CycBetween i j l → 0 < omega u (y j - y i) (y l - y i)

/-- `u` satisfies the consecutive turn inequalities weakly (closure of the turn cone `P_R`). -/
def WeakTurn {k : ℕ} (y : ZMod k → Fin 3 → ℝ) (u : Fin 3 → ℝ) : Prop :=
  ∀ i : ZMod k, 0 ≤ omega u (y (i + 1) - y i) (y (i + 2) - y i)

/-- A strict alternating quartet (the strict failure of `RobUni`). -/
def StrictFail {k : ℕ} (z : ZMod k → ℝ) : Prop :=
  ∃ (B : ZMod k) (b c d : ℕ), 0 < b ∧ b < c ∧ c < d ∧ d < k ∧
    z (B + b) < z B ∧ z (B + b) < z (B + c) ∧ z (B + d) < z B ∧ z (B + d) < z (B + c)

private theorem not_robUni_of_strictFail {k : ℕ} {z : ZMod k → ℝ} (h : StrictFail z) : ¬ H21.RobUni z := by
  obtain ⟨B, b, c, d, hb, hbc, hcd, hdk, h1, h2, h3, h4⟩ := h
  exact fun hr => hr B b c d hb hbc hcd hdk ⟨h1.le, h2.le, h3.le, h4.le⟩

private theorem omega_add_smul (u p x z : Fin 3 → ℝ) (ε : ℝ) :
    omega (u + ε • p) x z = omega u x z + ε * omega p x z := by
  simpa using omega_comb 1 ε u p x z

private theorem omega_rot (u p q r : Fin 3 → ℝ) : omega u (q - p) (r - p) = omega u (r - q) (p - q) := by
  simp only [omega, Matrix.det_fin_three]; simp; ring

private theorem mem_convSet_of_convAlong {k : ℕ} [NeZero k] (hk : 3 ≤ k) {y : ZMod k → Fin 3 → ℝ}
    {u : Fin 3 → ℝ} (h : ConvAlong y u) : u ∈ convSet y := fun i =>
  h i (i + 1) (i + 2) (cycBetween_succ hk i (i + 2) (two_ne hk i).1 (two_ne hk i).2)

private theorem weakTurn_of_mem_convSet {k : ℕ} {y : ZMod k → Fin 3 → ℝ} {u : Fin 3 → ℝ}
    (h : u ∈ convSet y) : WeakTurn y u := fun i => (h i).le

/-! ## Lemma A -/

/-- **Lemma A.**  Strictly convex along a base view `p` and `c ∈ P_R`: strictly convex along `c`. -/
theorem convAlong_of_mem_convSet {k : ℕ} [NeZero k] (hk : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ)
    {p c : Fin 3 → ℝ} (hp : ConvAlong y p) (hc : c ∈ convSet y) : ConvAlong y c :=
  strict_of_conv_path hk y p c (fun i j h1 h2 => hp i (i + 1) j (cycBetween_succ hk i j h1 h2)) hc

/-- **Lemma A for quadrilaterals.**  Every triple of a 4-cycle is a consecutive triple up to rotation, so
`P_R` itself is the strict-convexity cone (no base view). -/
theorem convAlong_four (y : ZMod 4 → Fin 3 → ℝ) {c : Fin 3 → ℝ} (hc : c ∈ convSet y) :
    ConvAlong y c := by
  intro i j l h
  obtain ⟨h1, h2⟩ := h
  have hl4 : (l - i).val < 4 := ZMod.val_lt _
  have hj : j = i + (((j - i).val : ℕ) : ZMod 4) := by rw [ZMod.natCast_zmod_val]; ring
  have hl : l = i + (((l - i).val : ℕ) : ZMod 4) := by rw [ZMod.natCast_zmod_val]; ring
  generalize (j - i).val = a at hj h1 h2
  generalize (l - i).val = b at hl h2 hl4
  subst hj hl
  have e4 : (4 : ZMod 4) = 0 := rfl
  have ha4 : a < 4 := by omega
  interval_cases a <;> interval_cases b
  · simpa using hc i
  · have h := hc (i + 3)
    have e1 : i + 3 + 1 = i := by rw [add_assoc]; norm_num; rw [e4]
    have e2 : i + 3 + 2 = i + 1 := by rw [add_assoc]; norm_num; rw [show (5 : ZMod 4) = 1 from rfl]
    rw [e1, e2, omega_rot] at h
    simpa using h
  · have h := hc (i + 2)
    have e1 : i + 2 + 1 = i + 3 := by rw [add_assoc]; norm_num
    have e2 : i + 2 + 2 = i := by rw [add_assoc]; norm_num; rw [e4]
    rw [e1, e2] at h
    rw [omega_rot]
    simpa using h

/-! ## Lemma B -/

/-- **Quartet core.**  Four points `a, b, c, d` in strictly convex position along `w` (all four triangles
counterclockwise), `η ⬝ᵥ w = 0`, and the weak alternating pattern `b, d ≤ a, c` of the depths `η`: then
`η = 0`. -/
private theorem quartet_core (a b c d w η : Fin 3 → ℝ)
    (habc : 0 < omega w (b - a) (c - a)) (hacd : 0 < omega w (c - a) (d - a))
    (habd : 0 < omega w (b - a) (d - a)) (hbcd : 0 < omega w (c - b) (d - b))
    (hηw : η ⬝ᵥ w = 0)
    (h1 : η ⬝ᵥ b ≤ η ⬝ᵥ a) (h2 : η ⬝ᵥ b ≤ η ⬝ᵥ c) (h3 : η ⬝ᵥ d ≤ η ⬝ᵥ a)
    (h4 : η ⬝ᵥ d ≤ η ⬝ᵥ c) : η = 0 := by
  have hid : omega w (c - a) (d - a) * (η ⬝ᵥ b - η ⬝ᵥ a) - omega w (b - a) (d - a) * (η ⬝ᵥ c - η ⬝ᵥ a)
      + omega w (b - a) (c - a) * (η ⬝ᵥ d - η ⬝ᵥ a) =
      (Matrix.of ![b - a, c - a, d - a]).det * (η ⬝ᵥ w) := by
    simp only [omega, Matrix.det_fin_three, dotProduct, Fin.sum_univ_three]; simp; ring
  have hsum : omega w (c - b) (d - b) =
      omega w (c - a) (d - a) - omega w (b - a) (d - a) + omega w (b - a) (c - a) := by
    simp only [omega, Matrix.det_fin_three]; simp; ring
  rw [hηw, mul_zero] at hid
  rw [hsum] at hbcd
  have hb : η ⬝ᵥ b = η ⬝ᵥ a ∧ η ⬝ᵥ c = η ⬝ᵥ a := by
    generalize omega w (c - a) (d - a) = C at hid hacd hbcd
    generalize omega w (b - a) (d - a) = D at hid habd hbcd
    generalize omega w (b - a) (c - a) = A at hid habc hbcd
    generalize η ⬝ᵥ a = za at *
    generalize η ⬝ᵥ b = zb at *
    generalize η ⬝ᵥ c = zc at *
    generalize η ⬝ᵥ d = zd at *
    have hc0 : zc - za ≤ 0 := by
      nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨hacd.le, sub_nonpos.mpr h1⟩),
        mul_nonpos_iff.mpr (Or.inl ⟨habc.le, sub_nonpos.mpr h3⟩)]
    have hc1 : 0 ≤ zc - za := by
      nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right h2 za) hacd.le,
        mul_le_mul_of_nonneg_left (sub_le_sub_right h4 za) habc.le]
    have hzc : zc = za := by linarith
    subst hzc
    have hb0 : zb - zc = 0 := by
      nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨hacd.le, sub_nonpos.mpr h1⟩),
        mul_nonpos_iff.mpr (Or.inl ⟨habc.le, sub_nonpos.mpr h3⟩)]
    exact ⟨by linarith, rfl⟩
  have hdet : (Matrix.of ![b - a, c - a, w]).det ≠ 0 := habc.ne'
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  ext i
  fin_cases i
  · show (b - a) ⬝ᵥ η = 0
    rw [dotProduct_comm, dotProduct_sub]; linarith [hb.1]
  · show (c - a) ⬝ᵥ η = 0
    rw [dotProduct_comm, dotProduct_sub]; linarith [hb.2]
  · show w ⬝ᵥ η = 0
    rw [dotProduct_comm]; exact hηw

/-- **Lemma B, convex form.**  If the rim is strictly convex along `w` and the covector `η ≠ 0` annihilates
`w`, the depths `η ⬝ᵥ y i` are robustly unimodal. -/
theorem robUni_of_convAlong {k : ℕ} [NeZero k] (y : ZMod k → Fin 3 → ℝ) {w η : Fin 3 → ℝ}
    (hw : ConvAlong y w) (hη : η ≠ 0) (hηw : η ⬝ᵥ w = 0) :
    H21.RobUni (fun i => η ⬝ᵥ y i) := by
  intro B b c d hb hbc hcd hdk hq
  obtain ⟨q1, q2, q3, q4⟩ := hq
  have t : ∀ a' b' c' : ℕ, a' < b' → b' < c' → c' < k →
      0 < omega w (y (B + (b' : ZMod k)) - y (B + (a' : ZMod k)))
        (y (B + (c' : ZMod k)) - y (B + (a' : ZMod k))) :=
    fun a' b' c' h1 h2 h3 => hw _ _ _ (cycBetween_of_lt B h1 h2 h3)
  have habc := t 0 b c hb hbc (by omega)
  have hacd := t 0 c d (by omega) hcd hdk
  have habd := t 0 b d hb (by omega) hdk
  have hbcd := t b c d hbc hcd hdk
  simp only [Nat.cast_zero, add_zero] at habc hacd habd
  exact hη (quartet_core (y B) (y (B + b)) (y (B + c)) (y (B + d)) w η habc hacd habd hbcd hηw
    q1 q2 q3 q4)

/-- **Lemma B.**  Base view `p` (strictly convex), `w ∈ P_R`, `η ≠ 0`, `η ⬝ᵥ w = 0`: `RobUni`. -/
theorem robUni_of_mem_convSet {k : ℕ} [NeZero k] (hk : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ)
    {p w η : Fin 3 → ℝ} (hp : ConvAlong y p) (hw : w ∈ convSet y) (hη : η ≠ 0)
    (hηw : η ⬝ᵥ w = 0) : H21.RobUni (fun i => η ⬝ᵥ y i) :=
  robUni_of_convAlong y (convAlong_of_mem_convSet hk y hp hw) hη hηw

/-! ## Lemma C -/

/-- **Lemma C.**  Base view `p`, `v` weakly in `P_R` with `0 < η ⬝ᵥ v`, and `RobUni` failing on the
depths `η ⬝ᵥ y i`: then `η` is nonnegative on the weak turn cone. -/
theorem turnCone_nonneg {k : ℕ} [NeZero k] (hk : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ)
    {p v w η : Fin 3 → ℝ} (hp : ConvAlong y p) (hv : WeakTurn y v) (hηv : 0 < η ⬝ᵥ v)
    (hfail : ¬ H21.RobUni (fun i => η ⬝ᵥ y i)) (hw : WeakTurn y w) : 0 ≤ η ⬝ᵥ w := by
  have hη : η ≠ 0 := by rintro rfl; simp at hηv
  have hpc : p ∈ convSet y := mem_convSet_of_convAlong hk hp
  have shift : ∀ u, WeakTurn y u → ∀ ε : ℝ, 0 < ε → u + ε • p ∈ convSet y := by
    intro u hu ε hε i
    rw [omega_add_smul]
    have := hu i
    have := hpc i
    nlinarith [mul_pos hε (hpc i)]
  have hdot : ∀ u : Fin 3 → ℝ, ∀ ε : ℝ, η ⬝ᵥ (u + ε • p) = η ⬝ᵥ u + ε * (η ⬝ᵥ p) := by
    intro u ε; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have zero_in : ∀ q1 q2, q1 ∈ convSet y → q2 ∈ convSet y → 0 < η ⬝ᵥ q1 → η ⬝ᵥ q2 < 0 →
      False := by
    intro q1 q2 h1 h2 hp1 hn2
    have hden : 0 < η ⬝ᵥ q1 - η ⬝ᵥ q2 := by linarith
    set t := (η ⬝ᵥ q1) / (η ⬝ᵥ q1 - η ⬝ᵥ q2) with ht
    have ht0 : 0 ≤ t := div_nonneg hp1.le hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
    have hq := convSet_combo y h1 h2 ht0 ht1
    have hz : η ⬝ᵥ ((1 - t) • q1 + t • q2) = 0 := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ht]
      field_simp
      ring
    exact hfail (robUni_of_mem_convSet hk y hp hq hη hz)
  by_contra hneg
  push Not at hneg
  rcases lt_trichotomy (η ⬝ᵥ p) 0 with hp0 | hp0 | hp0
  · set ε := (η ⬝ᵥ v) / (-(η ⬝ᵥ p)) / 2 with hε
    have hε0 : 0 < ε := div_pos (div_pos hηv (by linarith)) two_pos
    have hpne : η ⬝ᵥ p ≠ 0 := hp0.ne
    have hεp : ε * (η ⬝ᵥ p) = -(η ⬝ᵥ v) / 2 := by
      rw [hε]; field_simp
    refine zero_in (v + ε • p) p (shift v hv ε hε0) hpc ?_ hp0
    rw [hdot, hεp]; linarith
  · exact hfail (robUni_of_convAlong y hp hη hp0)
  · set ε := -(η ⬝ᵥ w) / (η ⬝ᵥ p) / 2 with hε
    have hε0 : 0 < ε := div_pos (div_pos (by linarith) hp0) two_pos
    have hpne : η ⬝ᵥ p ≠ 0 := hp0.ne'
    have hεp : ε * (η ⬝ᵥ p) = -(η ⬝ᵥ w) / 2 := by
      rw [hε]; field_simp
    refine zero_in p (w + ε • p) hpc (shift w hw ε hε0) hp0 ?_
    rw [hdot, hεp]; linarith

private theorem eventually_pos_sub (A B : ℝ) (hA : 0 < A) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < A - δ * B := by
  have hc : Continuous fun δ : ℝ => A - δ * B := by fun_prop
  have h0 : (0 : ℝ) < (fun δ : ℝ => A - δ * B) 0 := by simpa using hA
  exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually (lt_mem_nhds h0))

/-- **Lemma C, strict form.**  A strict alternating quartet gives `0 < η ⬝ᵥ w` for every nonzero `w`
weakly in `P_R`. -/
theorem turnCone_pos {k : ℕ} [NeZero k] (hk : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ)
    {p v w η : Fin 3 → ℝ} (hp : ConvAlong y p) (hv : WeakTurn y v) (hηv : 0 < η ⬝ᵥ v)
    (hfail : StrictFail (fun i => η ⬝ᵥ y i)) (hw : WeakTurn y w) (hw0 : w ≠ 0) :
    0 < η ⬝ᵥ w := by
  by_contra hneg
  push Not at hneg
  have hww : 0 < w ⬝ᵥ w := by
    have h0 : 0 ≤ w ⬝ᵥ w := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]
    exact lt_of_le_of_ne h0 (fun h => hw0 (dotProduct_self_eq_zero.mp h.symm))
  obtain ⟨B, b, c, d, hb, hbc, hcd, hdk, s1, s2, s3, s4⟩ := hfail
  have hpt : ∀ (δ : ℝ) (q : Fin 3 → ℝ), (η - δ • w) ⬝ᵥ q = η ⬝ᵥ q - δ * (w ⬝ᵥ q) := by
    intro δ q; rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have ev := ((((eventually_pos_sub _ (w ⬝ᵥ v) hηv).and
    (eventually_pos_sub _ (w ⬝ᵥ y B - w ⬝ᵥ y (B + b)) (sub_pos.mpr s1))).and
    (eventually_pos_sub _ (w ⬝ᵥ y (B + c) - w ⬝ᵥ y (B + b)) (sub_pos.mpr s2))).and
    (eventually_pos_sub _ (w ⬝ᵥ y B - w ⬝ᵥ y (B + d)) (sub_pos.mpr s3))).and
    (eventually_pos_sub _ (w ⬝ᵥ y (B + c) - w ⬝ᵥ y (B + d)) (sub_pos.mpr s4))
  obtain ⟨δ, ⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, hδ⟩ := (ev.and self_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ
  have hfail' : StrictFail (fun i => (η - δ • w) ⬝ᵥ y i) := by
    refine ⟨B, b, c, d, hb, hbc, hcd, hdk, ?_, ?_, ?_, ?_⟩ <;> simp only [hpt] <;> linarith
  have := turnCone_nonneg hk y hp hv (by rw [hpt]; linarith) (not_robUni_of_strictFail hfail') hw
  rw [hpt, dotProduct_comm w w] at this
  nlinarith [mul_pos hδ0 hww]

/-! ## Quadrilaterals: no base view -/

private theorem turnCone_pos_four (y : ZMod 4 → Fin 3 → ℝ) {p v w η : Fin 3 → ℝ} (hp : p ∈ convSet y)
    (hv : WeakTurn y v) (hηv : 0 < η ⬝ᵥ v) (hfail : StrictFail (fun i => η ⬝ᵥ y i))
    (hw : WeakTurn y w) (hw0 : w ≠ 0) : 0 < η ⬝ᵥ w :=
  turnCone_pos (by norm_num) y (convAlong_four y hp) hv hηv hfail hw hw0

/-! ## `ℝ³` form (`det3`, `⟪·,·⟫`) -/

theorem det3_eq_omega (X Y Z : ℝ³) :
    det3 X Y Z = omega (WithLp.ofLp Z) (WithLp.ofLp X) (WithLp.ofLp Y) := by
  have h := det3_emb 1 (WithLp.ofLp X) (WithLp.ofLp Y) (WithLp.ofLp Z)
  simpa [emb, omega] using h

private theorem inner_eq_dot (X Y : ℝ³) : ⟪X, Y⟫ = WithLp.ofLp X ⬝ᵥ WithLp.ofLp Y := by
  simp [PiLp.inner_apply, dotProduct, Fin.sum_univ_three, mul_comm]

/-- **Lemma C in `ℝ³`.**  Rim `P`, base view `p` (every cyclically ordered triple counterclockwise), `v` and `w`
weakly in the turn cone, `0 < ⟪η, v⟫`, `RobUni` failing on the depths `⟪η, P i⟫`: `0 ≤ ⟪η, w⟫`. -/
theorem turnCone_nonneg_R3 {k : ℕ} [NeZero k] (hk : 3 ≤ k) (P : ZMod k → ℝ³) {p v w η : ℝ³}
    (hp : ∀ i j l : ZMod k, CycBetween i j l → 0 < det3 (P j - P i) (P l - P i) p)
    (hv : ∀ i, 0 ≤ det3 (P (i + 1) - P i) (P (i + 2) - P i) v) (hηv : 0 < ⟪η, v⟫)
    (hfail : ¬ H21.RobUni (fun i => ⟪η, P i⟫))
    (hw : ∀ i, 0 ≤ det3 (P (i + 1) - P i) (P (i + 2) - P i) w) : 0 ≤ ⟪η, w⟫ := by
  simp only [det3_eq_omega, WithLp.ofLp_sub] at hp hv hw
  simp only [inner_eq_dot] at hηv hfail ⊢
  exact turnCone_nonneg hk (fun i => WithLp.ofLp (P i)) hp hv hηv hfail hw

/-! ## `RobUni` under scaling, and the lemma for both orientations -/

/-- `RobUni` is invariant under negating the depths. -/
theorem robUni_neg {k : ℕ} {z : ZMod k → ℝ} (h : RobUni z) : RobUni (fun i => - z i) := by
  intro B b c d hb hbc hcd hd hh
  apply h (B + b) (c - b) (d - b) (k - b) (by omega) (by omega) (by omega) (by omega)
  have e1 : (B + (b : ZMod k)) + ((c - b : ℕ) : ZMod k) = B + c := by
    rw [Nat.cast_sub hbc.le]; ring
  have e2 : (B + (b : ZMod k)) + ((d - b : ℕ) : ZMod k) = B + d := by
    rw [Nat.cast_sub (by omega : b ≤ d)]; ring
  have e3 : (B + (b : ZMod k)) + ((k - b : ℕ) : ZMod k) = B := by
    rw [Nat.cast_sub (by omega : b ≤ k), ZMod.natCast_self]; ring
  rw [e1, e2, e3]
  simp only at hh
  obtain ⟨h1, h2, h3, h4⟩ := hh
  exact ⟨by linarith only [h2, h4, h1, h3], by linarith only [h2, h4, h1, h3], by linarith only [h2, h4, h1, h3], by linarith only [h2, h4, h1, h3]⟩

/-- `RobUni` is invariant under a positive factor. -/
theorem robUni_smul {k : ℕ} {z : ZMod k → ℝ} (hz : RobUni z) {κ : ℝ} (hκ : 0 < κ) : RobUni (fun i => κ * z i) := by
  intro B b c d h1 h2 h3 h4 ⟨e1, e2, e3, e4⟩
  exact hz B b c d h1 h2 h3 h4 ⟨le_of_mul_le_mul_left e1 hκ, le_of_mul_le_mul_left e2 hκ, le_of_mul_le_mul_left e3 hκ, le_of_mul_le_mul_left e4 hκ⟩

/-- A factor that isn't zero can be removed. -/
theorem robUni_of_smul {k : ℕ} {z : ZMod k → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (h : RobUni (fun i => σ * z i)) : RobUni z := by
  rcases lt_or_gt_of_ne hσ with hn | hp
  · have h1 := robUni_neg h
    have h2 := robUni_smul h1 (κ := -σ⁻¹) (neg_pos.2 (inv_lt_zero.2 hn))
    have e : (fun i => -σ⁻¹ * -(σ * z i)) = z := by funext i; field_simp
    rwa [e] at h2
  · have h2 := robUni_smul h (κ := σ⁻¹) (inv_pos.2 hp)
    have e : (fun i => σ⁻¹ * (σ * z i)) = z := by funext i; field_simp
    rwa [e] at h2

/-- On a 4-cycle, `RobUni` excludes that two opposite corners are both at or below the two others. -/
theorem robUni_four_iff (z : ZMod 4 → ℝ) :
    RobUni z ↔ ¬ (z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ z 0 ∧ z 3 ≤ z 2) ∧ ¬ (z 2 ≤ z 1 ∧ z 2 ≤ z 3 ∧ z 0 ≤ z 1 ∧ z 0 ≤ z 3) := by
  constructor
  · intro h
    exact ⟨h 0 1 2 3 (by omega) (by omega) (by omega) (by omega), h 1 1 2 3 (by omega) (by omega) (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩ B b c d hb hbc hcd hd ⟨e1, e2, e3, e4⟩
    obtain rfl : b = 1 := by omega
    obtain rfl : c = 2 := by omega
    obtain rfl : d = 3 := by omega
    fin_cases B
    · exact h1 ⟨e1, e2, e3, e4⟩
    · exact h2 ⟨e1, e2, e3, e4⟩
    · exact h1 ⟨e4, e3, e2, e1⟩
    · exact h2 ⟨e4, e3, e2, e1⟩

private theorem det3_smul_right (a b p : ℝ³) (σ : ℝ) : det3 a b (σ • p) = σ * det3 a b p := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

/-- **Signed Lemma C.**  Rim `P`, orientation `σ` (either sign), base view `p` (every cyclic triple turns
strictly with sign `σ`), the view `v ≠ 0` and `w` weakly in the turn cone, `RobUni` failing on the depths
`⟪P i, v⟫`: then `0 ≤ ⟪w, v⟫`. -/
theorem turnCone_row {k : ℕ} [NeZero k] (hk : 3 ≤ k) (P : ZMod k → ℝ³) (σ : ℝ) {p v w : ℝ³}
    (hp : ∀ i j l : ZMod k, CycBetween i j l → 0 < σ * det3 (P j - P i) (P l - P i) p)
    (hv : ∀ i, 0 ≤ σ * det3 (P (i + 1) - P i) (P (i + 2) - P i) v) (hv0 : v ≠ 0)
    (hfail : ¬ RobUni (fun i => ⟪P i, v⟫))
    (hw : ∀ i, 0 ≤ σ * det3 (P (i + 1) - P i) (P (i + 2) - P i) w) : 0 ≤ ⟪w, v⟫ := by
  have hσ : σ ≠ 0 := by
    rintro rfl
    have hc := cycBetween_of_lt (0 : ZMod k) (show 0 < 1 by norm_num) (show 1 < 2 by norm_num)
      (show 2 < k by omega)
    have := hp _ _ _ hc
    rw [zero_mul] at this
    exact lt_irrefl 0 this
  have hσσ := mul_self_pos.2 hσ
  have hvv : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv0
  have key := turnCone_nonneg_R3 hk P (p := σ • p) (v := σ • v) (w := σ • w) (η := σ • v)
    (fun i j l h => by rw [det3_smul_right]; exact hp i j l h)
    (fun i => by rw [det3_smul_right]; exact hv i)
    (by rw [real_inner_smul_left, real_inner_smul_right]; nlinarith only [hσσ, hvv])
    (fun h => hfail (robUni_of_smul hσ (by
      have e : (fun i => ⟪σ • v, P i⟫) = fun i => σ * ⟪P i, v⟫ := by
        funext i; rw [real_inner_smul_left, real_inner_comm (P i) v]
      rwa [e] at h)))
    (fun i => by rw [det3_smul_right]; exact hw i)
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm w v] at key
  by_contra hneg
  push Not at hneg
  nlinarith


/-! ## Satisfiability instance (skew quadrilateral; `p = v = η = e_z`) -/

/-- The skew square `(1,0,0), (0,1,1), (-1,0,0), (0,-1,1)`: turn cone `|w_x|, |w_y| < w_z`. -/
def exY : ZMod 4 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 1], ![-1, 0, 0], ![0, -1, 1]]

def exZ : Fin 3 → ℝ := ![0, 0, 1]

private theorem exY_eval (j : ZMod 4) : exY j = if j = 0 then ![1, 0, 0] else if j = 1 then ![0, 1, 1]
    else if j = 2 then ![-1, 0, 0] else ![0, -1, 1] := by
  fin_cases j <;> rfl

private theorem exY_evalF (j : Fin 4) : exY j = if j = 0 then ![1, 0, 0] else if j = 1 then ![0, 1, 1]
    else if j = 2 then ![-1, 0, 0] else ![0, -1, 1] := by
  fin_cases j <;> rfl

private theorem exZ_mem : exZ ∈ convSet exY := by
  intro i
  fin_cases i <;> simp only [exY_eval] <;>
    simp (config := {decide := true}) [exY_evalF, omega, Matrix.det_fin_three, exZ]

private theorem exZ_strictFail : StrictFail (fun i => exZ ⬝ᵥ exY i) := by
  refine ⟨1, 1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [exY_eval]
  simp (config := {decide := true}) [exZ, dotProduct, Fin.sum_univ_three]

/-- All hypotheses of `turnCone_pos_four` (hence of `turnCone_nonneg_four`, `turnCone_pos`, `turnCone_nonneg`)
hold at once. -/
example : 0 < exZ ⬝ᵥ exZ :=
  turnCone_pos_four exY exZ_mem (weakTurn_of_mem_convSet exZ_mem) (by simp [exZ, dotProduct, Fin.sum_univ_three])
    exZ_strictFail (weakTurn_of_mem_convSet exZ_mem) (by simp [exZ, funext_iff, Fin.forall_fin_succ])

end Minimality.TurnCone
