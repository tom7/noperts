module

public import Minimality.Type24OffOB1All12

/-!
# Type 24 off-`OB1`: two spine emptiness lemmas (job SPINE2A)

nopert229 notes/SPINE-TABLE.md sections 2A and 2B.

* 2A: on the corner tie `ResB2T` (frame sign `b1`) the point is on `T234BrL` (`t234BrL_of_resB2T`), which `Q45ResWR24`
  (inside `Q45ResWAll12`) excludes; the mirror `ResC2T` is on `T234BrL (sym24 F)`.
* 2B: `E26M28Res1` (inside `Q45ResWR33`) and `Bs1Res3` (inside `Q45ResWR34`) contradict on `s = 1`, `TieBs1` unless
  `a5 = 1`; mirror `t = 1`, `TieCt1`, `a4 = 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **2A.** `b1` and the corner tie `ResB2T` give `T234BrL F`. -/
private theorem sp2_b2t_brL (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : ResB2T x s) (ht : 0 < t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : T234BrL F :=
  t234BrL_of_resB2T F h ht hd hb1

/-- **2A, B2T empty:** `Q45ResWAll12` (through `Q45ResWR24`) excludes the corner tie `ResB2T`. -/
theorem sp2_b2t_empty {F : S0xFac 9 s0x_S24 x} (hR : Q45ResWAll12 F) {s t : ℝ} (h : ResB2T x s) (ht : 0 < t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : False :=
  hR.2.2.2.2.1.2.1 (sp2_b2t_brL F h ht hd hb1)

/-- `kOm` of the mirror. -/
theorem sp2_kOm_pi24 (x : Fin 7 → ℝ³) : kOm (x ∘ Sym.pi24) = - kOm x := by
  simp [kOm, det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The mirror carries the corner tie `T-C2` to `T-B2` (swapping the roles of `s` and `t`). -/
private theorem sp2_resC2T_mirror {t : ℝ} (h : ResC2T x t) : ResB2T (x ∘ Sym.pi24) t := by
  obtain ⟨hk, ht, hm, hl, hT⟩ := h
  refine ⟨?_, ht, ?_, ?_, ?_⟩
  · rw [sp2_kOm_pi24]; linarith
  · simp only [Function.comp_apply, Sym.pi24_2, Sym.pi24_4, Sym.pi24_6]
    rw [max_comm]
    exact hm
  · intro hB
    apply hl
    obtain ⟨i, hi, j, hj, hc⟩ := hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_5] at hc
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact ⟨3, by decide, 2, by decide, by simpa using hc⟩
    · exact ⟨3, by decide, 4, by decide, by simpa using hc⟩
    · exact ⟨6, by decide, 2, by decide, by simpa using hc⟩
    · exact ⟨6, by decide, 4, by decide, by simpa using hc⟩
  · simp only [Q45TieLocusB2, Q45TieLocusC2, Function.comp_apply, Sym.pi24_2, Sym.pi24_6] at hT ⊢
    exact ⟨hT.2.symm, hT.1.symm⟩

/-- **2A mirror, C2T empty:** `Q45ResWAll12` (through `Q45ResWR24` on `Sym.sym24 F`) excludes `ResC2T`; the frame sign
is `b2` of the hole hypotheses. -/
theorem sp2_c2t_empty {F : S0xFac 9 s0x_S24 x} (hR : Q45ResWAll12 F) {s t : ℝ} (h : ResC2T x t) (hs : 0 < s)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) : False := by
  have hd' : (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
      t • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hd, add_comm]
  have hb1 : oblX0 (x ∘ Sym.pi24) 4 * oblX6 (x ∘ Sym.pi24) 3 - oblX0 (x ∘ Sym.pi24) 3 * oblX6 (x ∘ Sym.pi24) 4 < 0 := by
    simp only [Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_3, Sym.pi24_4]
    linarith
  exact hR.2.2.2.2.1.2.2.1 (sp2_b2t_brL (Sym.sym24 F) (sp2_resC2T_mirror h) hs hd' hb1)

/-- The two decomposition coefficients of `x 3 - x 0` in `e4, e5` are unique (facet `046` kills `e4`, not `e5`). -/
private theorem sp2_dec_unique (F : S0xFac 9 s0x_S24 x) {s t s' t' : ℝ}
    (h : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h' : x 3 - x 0 = s' • (x 4 - x 0) + t' • (x 5 - x 0)) : s = s' ∧ t = t' := by
  have e : (s - s') • (x 4 - x 0) + (t - t') • (x 5 - x 0) = 0 := by
    rw [sub_smul, sub_smul]
    have := h.symm.trans h'
    rw [← sub_eq_zero] at this
    rw [← this]; abel
  have n4 := congrArg (fun v => ⟪F.N 4, v⟫) e
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right, F.inner_sub 4 4 0, F.inner_sub 4 5 0,
    F.zero 4 4 (by decide), F.zero 4 0 (by decide)] at n4
  have f5 : F.f 4 (x 5) < 0 := F.neg 4 5 (by decide)
  have ht : t = t' := by
    have : (t - t') * F.f 4 (x 5) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  refine ⟨?_, ht⟩
  rw [ht, sub_self, zero_smul, add_zero] at e
  rcases smul_eq_zero.mp e with h0 | h0
  · linarith
  · exact absurd h0 (bs1_e4_ne F)

/-- **2B.** On `s = 1` with the tie `TieBs1`, `Q45ResWR33` (`E26M28Res1`) and `Q45ResWR34` (`Bs1Res3`) contradict if
`1 < a5`. -/
private theorem sp2_bs1_not_gt {F : S0xFac 9 s0x_S24 x} (h33 : Q45ResWR33 F) (h34 : Q45ResWR34 F) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : s = 1) (hT : Q45TieLocusBs1 x) :
    ¬ 1 < oblX0 x 5 := by
  intro ha
  obtain ⟨-, s1, t1, -, -, -, hd1, hE⟩ := h33
  obtain ⟨-, s2, t2, -, -, -, hd2, hB⟩ := h34
  have u1 := sp2_dec_unique F hd hd1
  have u2 := sp2_dec_unique F hd hd2
  have hE1 := hE.1 (u1.1.symm.trans hs) hT
  have hB1 := hB.1.1 (u2.1.symm.trans hs) hT (Or.inl ha)
  linarith [hB1.1]

/-- **2B.** `s = 1` with `TieBs1`, `1 <= a5`: `a5 = 1` (and, by `NoWall45`, `a4 != 1`). -/
theorem sp2_bs1_wall {F : S0xFac 9 s0x_S24 x} (hR : Q45ResWAll12 F) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : s = 1) (hT : Q45TieLocusBs1 x)
    (h5 : 1 ≤ oblX0 x 5) : oblX0 x 5 = 1 ∧ oblX0 x 4 ≠ 1 := by
  have h1 := sp2_bs1_not_gt hR.2.2.1 hR.2.2.2.1 hd hs hT
  have e5 : oblX0 x 5 = 1 := le_antisymm (not_lt.mp h1) h5
  exact ⟨e5, fun h4 => hR.1 h4 e5⟩

/-- **2B mirror.** `t = 1` with `Q45TieLocusCt1`: contradiction if `1 < a4`. -/
private theorem sp2_ct1_not_gt {F : S0xFac 9 s0x_S24 x} (h33 : Q45ResWR33 F) (h34 : Q45ResWR34 F) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : t = 1) (hT : Q45TieLocusCt1 x) :
    ¬ 1 < oblX0 x 4 := by
  intro ha
  obtain ⟨-, s1, t1, -, -, -, hd1, hE⟩ := h33
  obtain ⟨-, s2, t2, -, -, -, hd2, hB⟩ := h34
  have u1 := sp2_dec_unique F hd hd1
  have u2 := sp2_dec_unique F hd hd2
  have hT' : Q45TieLocusBs1 (x ∘ Sym.pi24) := by
    simp only [Q45TieLocusBs1, Function.comp_apply, Sym.pi24_2, Sym.pi24_5, Sym.pi24_6, Sym.pi24_0]
    exact hT.symm
  have hE1 := hE.2 (u1.2.symm.trans ht) hT'
  have hB1 := hB.1.2 (u2.2.symm.trans ht) hT (Or.inl ha)
  simp only [Function.comp_apply, Sym.pi24_3, Sym.pi24_6, Sym.pi24_5, Sym.pi24_0] at hE1
  linarith [hB1.1]

/-- **2B mirror.** `t = 1` with `TieCt1`, `1 <= a4`: `a4 = 1` (and `a5 != 1`). -/
theorem sp2_ct1_wall {F : S0xFac 9 s0x_S24 x} (hR : Q45ResWAll12 F) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : t = 1) (hT : Q45TieLocusCt1 x)
    (h4 : 1 ≤ oblX0 x 4) : oblX0 x 4 = 1 ∧ oblX0 x 5 ≠ 1 := by
  have h1 := sp2_ct1_not_gt hR.2.2.1 hR.2.2.2.1 hd ht hT
  have e4 : oblX0 x 4 = 1 := le_antisymm (not_lt.mp h1) h4
  exact ⟨e4, fun h5 => hR.1 e4 h5⟩

end Minimality.T24.OSpec
