module

public import Minimality.FootView012

namespace Minimality.FootView012b

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.T24.Stmt
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym
open Minimality.HeadSelf2 Minimality.TailK2Close Minimality.MidAssembly
open Minimality.HeadCE1 Minimality.HeadCE1Proof Minimality.GenQuad
open Minimality.RimCell Minimality.CoverOB1 Minimality.TailR0Cells Minimality.Frame
open Minimality.FootView012

/-! ### 1. `LC012Tie` and `h012` / `OB1` / `PD` positivity helpers -/

/-- `LC012Tie x F`: some facing of `N 3, 4, 6, 7, 8` against `V012 x` is `0`,
or two distinct vertices among `{2, 3, 4, 5, 6}` have equal `h012` height. -/
public def LC012Tie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 3, V012 x⟫ = 0 ∨ ⟪F.N 4, V012 x⟫ = 0 ∨ ⟪F.N 6, V012 x⟫ = 0 ∨
  ⟪F.N 7, V012 x⟫ = 0 ∨ ⟪F.N 8, V012 x⟫ = 0 ∨
  ∃ i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∃ j ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
    i ≠ j ∧ h012 x i = h012 x j

/-- `0 < Gm 1 1 - Gm 0 1`, `0 < Gm 0 0 - Gm 0 1`, `0 < Gm 0 0 * Gm 1 1 - Gm 0 1 ^ 2`,
and `0 ≤ (A*(-Gm 0 2) + B*(-Gm 1 2)) / M22` from `OB1 x` and `S0xFac`. -/
public theorem v012_pos_of_ob1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < Gm x 1 1 - Gm x 0 1 ∧ 0 < Gm x 0 0 - Gm x 0 1 ∧
    0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ∧
    0 ≤ ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) /
          (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hg00 : 0 < Gm x 0 0 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr h01
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr h21
  have hg01 : Gm x 0 1 ≤ 0 := by simpa [Gm, frameGram] using hO.1
  have hg02 : Gm x 0 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.2
  have hA : 0 < Gm x 1 1 - Gm x 0 1 := by linarith
  have hB : 0 < Gm x 0 0 - Gm x 0 1 := by linarith
  have hM22 : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by
    have hli : ¬ ∃ c : ℝ, x 2 - x 1 = c • (x 0 - x 1) := by
      rintro ⟨c, hc⟩
      have h10 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
        rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
      have h12 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
        rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
      rw [hc, real_inner_smul_right, h10, mul_zero] at h12
      exact lt_irrefl 0 h12
    let u := x 0 - x 1
    let v := x 2 - x 1
    let w := ⟪u, u⟫ • v - ⟪u, v⟫ • u
    have hw : w ≠ 0 := by
      intro h0
      apply hli
      refine ⟨⟪u, v⟫ / ⟪u, u⟫, ?_⟩
      have h1 : ⟪u, u⟫ • v = ⟪u, v⟫ • u := sub_eq_zero.mp h0
      have hne : ⟪u, u⟫ ≠ 0 := (real_inner_self_pos.mpr h01).ne'
      have h2 := congrArg (fun z : ℝ³ => (⟪u, u⟫⁻¹) • z) h1
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
      simpa [div_eq_inv_mul] using h2
    have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.mpr hw
    have hid : ⟪w, w⟫ = ⟪u, u⟫ * (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) := by
      simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm u v]
      ring
    have hpos : 0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
      rw [hid] at hww
      exact (mul_pos_iff_of_pos_left hg00).mp hww
    change 0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 at hpos
    change 0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2
    exact hpos
  have hmu : 0 ≤ ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) /
        (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) :=
    div_nonneg (add_nonneg (mul_nonneg hA.le (by linarith)) (mul_nonneg hB.le (by linarith))) hM22.le
  exact ⟨hA, hB, hM22, hmu⟩

/-- `h012 x 0 = 1`, `h012 x 2 = 1`, and `h012 x 6 = -mu012 x`. -/
public theorem h012_026 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : M22_012 x ≠ 0) :
    h012 x 0 = 1 ∧ h012 x 2 = 1 ∧ h012 x 6 = -mu012 x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hY0 : Yf x 0 = ![1, 0, 0] := Minimality.T24.TailCerts.frameY_0 hE
  have hY2 : Yf x 2 = ![0, 1, 0] := Minimality.T24.TailCerts.frameY_2 hE
  have hY6 : Yf x 6 = ![0, 0, 1] := Minimality.T24.TailCerts.frameY_6 hE
  refine ⟨?_, ?_, ?_⟩
  · rw [h012_eq F hM 0, hY0]; simp
  · rw [h012_eq F hM 2, hY2]; simp
  · rw [h012_eq F hM 6, hY6]; simp

/-- Linear identity `(L)` for `h012`: `h3 - h2 = s*(h4 - h2) + t*(h5 - h2)`. -/
public theorem h012_L {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hM : M22_012 x ≠ 0) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    h012 x 3 - h012 x 2 = s * (h012 x 4 - h012 x 2) + t * (h012 x 5 - h012 x 2) := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hY0 : Yf x 0 = ![1, 0, 0] := Minimality.T24.TailCerts.frameY_0 hE
  have hY2 : Yf x 2 = ![0, 1, 0] := Minimality.T24.TailCerts.frameY_2 hE
  have hy3 : Yf x 3 = s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0 := by
    have hsub : x 3 - x 1 = s • ((x 4 - x 1) - (x 0 - x 1)) + t • ((x 5 - x 1) - (x 0 - x 1)) + (x 0 - x 1) := by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      have := congrArg (· + (x 0 - x 1)) hx3
      simpa [sub_add_sub_cancel'] using this
    ext k
    have h0 := frame_eq x 1 0 2 6 hE 0
    have h3 := frame_eq x 1 0 2 6 hE 3
    have h4 := frame_eq x 1 0 2 6 hE 4
    have h5 := frame_eq x 1 0 2 6 hE 5
    have hinj := emb_injective hE
    have heq : emb (frameE x 1 0 2 6) (Yf x 3) =
        emb (frameE x 1 0 2 6) (s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0) := by
      rw [← sub_eq_iff_eq_add'.mpr h3]
      ext j
      have e0 : (x 0 - x 1).ofLp j = (emb (frameE x 1 0 2 6) (Yf x 0)).ofLp j :=
        congrFun (congrArg (fun z : ℝ³ => z.ofLp) (sub_eq_iff_eq_add'.mpr h0)) j
      have e4 : (x 4 - x 1).ofLp j = (emb (frameE x 1 0 2 6) (Yf x 4)).ofLp j :=
        congrFun (congrArg (fun z : ℝ³ => z.ofLp) (sub_eq_iff_eq_add'.mpr h4)) j
      have e5 : (x 5 - x 1).ofLp j = (emb (frameE x 1 0 2 6) (Yf x 5)).ofLp j :=
        congrFun (congrArg (fun z : ℝ³ => z.ofLp) (sub_eq_iff_eq_add'.mpr h5)) j
      have ex := congrFun (congrArg (fun z : ℝ³ => z.ofLp) hsub) j
      simp only [emb_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul] at e0 e4 e5 ex ⊢
      rw [← e0, ← e4, ← e5]
      exact ex
    exact congrFun (hinj heq) k
  rw [h012_eq F hM 3, h012_eq F hM 2, h012_eq F hM 4, h012_eq F hM 5, hY2]
  have hy30 := congrFun hy3 0
  have hy31 := congrFun hy3 1
  have hy32 := congrFun hy3 2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hY0] at hy30 hy31 hy32
  rw [hy30, hy31, hy32]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### 2. Generic `LexAny` closer from `S0xCycUD` and `h012` unimodality on `k ≥ 4` -/

/-- Generic `LexClause` helper from strict `b`-inequalities or tied `b` broken by `d2`. -/
public theorem lexAny_of_v012_cyc {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod k → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V012 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 0 → ⟪F.N t, V012 x⟫ < 0)
    (h0V : ⟪F.N 0, V012 x⟫ = 0)
    (hLex : ∀ (B : ZMod k) (b' c' d' : ℕ), 0 < b' → b' < c' → c' < d' → d' < k →
      LexClause (x (c (B + b'))) (x (c (B + d'))) (x (c B)) (x (c (B + c')))
        (V012 x) (-F.N 0) (x 0 - x 2)) :
    Gen.LexAny F := by
  have hN0 : F.N 0 ≠ 0 := by
    intro h0
    have hsub := F.inner_sub 0 6 0
    rw [h0, inner_zero_left] at hsub
    linarith [F.neg 0 6 (by decide), F.zero 0 0 (by decide)]
  refine lexAny_of_clauses F hk hc hcyc (V012 x) (-F.N 0) (x 0 - x 2)
    (fun t ht => Or.inl (hU t ht))
    (fun t ht => by
      by_cases ht0 : t = 0
      · subst ht0
        refine Or.inr ⟨by rw [h0V, neg_zero], Or.inl ?_⟩
        simp only [inner_neg_right, neg_neg]
        exact real_inner_self_pos.mpr hN0
      · exact Or.inl (by linarith [hD t ht ht0]))
    hLex

/-! ### 3. Head hypothesis bundle and narrowing `HeadCE1LCTri` to `HeadCE1Open4` -/

/-- The narrowed open statement for `HeadCE1LCTri`: `c, e ≥ 1` heads in `CoreRestDomain`
satisfying `(HeadCE1Exc2 ∨ LC012Tie)` on both the solid and its `pi24` mirror satisfy `LCTriAny F`. -/
public def HeadCE1Open4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
    1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 →
    (HeadCE1Exc2 x F ∨ LC012Tie x F) →
    (HeadCE1Exc2 (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    LCTriAny F

/-- Reduction of `HeadCE1LCTri` to `HeadCE1Open4` given `lc012_or_fail_head` (which turns
`¬ LC012_02 F` into `HeadCE1Exc2 x F ∨ LC012Tie x F` on `c, e ≥ 1` heads). -/
public theorem headCE1LCTri_of_open4
    (h012 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 →
      LC012_02 F ∨ HeadCE1Exc2 x F ∨ LC012Tie x F)
    (h016 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 →
      LCRows F 1 0 6 1 ∨ HeadCE1Exc2 (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F))
    (h4 : HeadCE1Open4) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 → LCTriAny F := by
  intro x F s t hCR hb hb24 hts hc he
  rcases h012 x F s t hCR hb hb24 hts hc he with hL0 | hE0
  · exact lcTriAny_of_012_02 F hL0
  · rcases h016 x F s t hCR hb hb24 hts hc he with hL1 | hE1
    · exact lcTriAny_of_016_06 F hL1
    · exact h4 x F s t hCR hb hb24 hts hc he hE0 hE1


/-- Unfolding `LC012Tie`. -/
public theorem lc012Tie_iff (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) :
    LC012Tie x F ↔
      (⟪F.N 3, V012 x⟫ = 0 ∨ ⟪F.N 4, V012 x⟫ = 0 ∨ ⟪F.N 6, V012 x⟫ = 0 ∨
       ⟪F.N 7, V012 x⟫ = 0 ∨ ⟪F.N 8, V012 x⟫ = 0 ∨
       ∃ i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∃ j ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
         i ≠ j ∧ h012 x i = h012 x j) := by
  unfold LC012Tie; exact Iff.rfl

end Minimality.FootView012b
