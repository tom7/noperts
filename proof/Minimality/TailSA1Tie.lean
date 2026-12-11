module

public import Minimality.TailLamNeg
public import Minimality.TailTieEO
public import Minimality.TailTieEOFrame
public import Minimality.EdgeOnFace
public import Minimality.CornerEQCert
public import Minimality.TailWire
public import Minimality.MidQuad2

@[expose] public section

/-!
# s198: type 24 tail `Lam > 0`, tie leaf of S_A1 (scratch)

Stratum `⟪x6 - x0, x6 - x2⟫ = ⟪x6 - x0, x3 - x2⟫ = 0`: `b = x0 - x6` is orthogonal to the plane
`(2, 6, 3)`, the depth along `b` is a positive multiple of the height over that plane, and the lex
view `(b, x5 - x6, 0)` closes the rim `0 1 2 3 4`.
-/

set_option autoImplicit false

namespace Minimality.TailSA1Tie

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.H21 Minimality.LexCell Minimality.T24.SAT
  Minimality.T24.ResidueRows Minimality.TailTieEO Minimality.RimCell Minimality.Frame
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24

theorem cramer3_198 (p q w w0 : Fin 3 → ℝ) :
    (Matrix.of ![p, q, w0]).det • w = (Matrix.of ![w, q, w0]).det • p +
      (Matrix.of ![p, w, w0]).det • q + (Matrix.of ![p, q, w]).det • w0 := by
  ext i; fin_cases i <;> simp [Matrix.det_fin_three] <;> ring

theorem emb_comb_198 (E : Matrix (Fin 3) (Fin 3) ℝ) (a b c : ℝ) (p q r : Fin 3 → ℝ) :
    emb E (a • p + b • q + c • r) = a • emb E p + b • emb E q + c • emb E r := by
  ext k; simp [emb, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- A vector `n` orthogonal to the embedded images of `p, q` pairs a frame vector `w` like the
determinant `det [p, q, w]`. -/
theorem pair_det_198 (E : Matrix (Fin 3) (Fin 3) ℝ) (n : ℝ³) (p q w w0 : Fin 3 → ℝ)
    (hp : ⟪n, emb E p⟫ = 0) (hq : ⟪n, emb E q⟫ = 0) :
    (Matrix.of ![p, q, w0]).det * ⟪n, emb E w⟫ = (Matrix.of ![p, q, w]).det * ⟪n, emb E w0⟫ := by
  have h := congrArg (fun v => ⟪n, emb E v⟫) (cramer3_198 p q w w0)
  simp only [emb_comb_198, inner_add_right, real_inner_smul_right, hp, hq] at h
  have e : emb E ((Matrix.of ![p, q, w0]).det • w) = (Matrix.of ![p, q, w0]).det • emb E w := by
    ext k; simp [emb, Matrix.mulVec_smul]
  have h' := congrArg (fun v => ⟪n, v⟫) e
  simp only [real_inner_smul_right] at h'
  have h2 := congrArg (fun v => ⟪n, emb E v⟫) (cramer3_198 p q w w0)
  simp only [emb_comb_198, inner_add_right, real_inner_smul_right, hp, hq] at h2
  rw [e, real_inner_smul_right] at h2
  rw [h2]; ring

theorem x_sub_198 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i j : Fin 7) :
    x i - x j = emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i - frameY x 1 0 2 6 j) := by
  rw [frame_eq x 1 0 2 6 hE i, frame_eq x 1 0 2 6 hE j]
  have : x 1 + emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) -
      (x 1 + emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 j)) =
      emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) -
      emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 j) := by abel
  rw [this]; ext k; simp [emb, Matrix.mulVec_sub]

/-- Depth along `b = x0 - x6` (orthogonal to plane `(2,6,3)`): `⟪x i - x 2, b⟫ = λ d_i`, `λ > 0`. -/
theorem depth_height_198 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    {s t : ℝ} (H : Facts (frameY x 1 0 2 6) s t) (hx : Function.Injective x)
    (hs1 : ⟪x 6 - x 0, x 6 - x 2⟫ = 0) (hs2 : ⟪x 6 - x 0, x 3 - x 2⟫ = 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ i : Fin 7, ⟪x i - x 2, x 0 - x 6⟫ =
      lam * (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 i - frameY x 1 0 2 6 2]).det := by
  have hb : x 0 - x 6 = -(x 6 - x 0) := by abel
  have hp : ⟪x 0 - x 6, emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2)⟫ = 0 := by
    rw [← x_sub_198 hE, hb, inner_neg_left, hs2, neg_zero]
  have hq : ⟪x 0 - x 6, emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2)⟫ = 0 := by
    rw [← x_sub_198 hE, hb, inner_neg_left, hs1, neg_zero]
  have hd0 := H.d0
  have hpos : 0 < ⟪x 0 - x 2, x 0 - x 6⟫ := by
    have e : x 0 - x 2 = (x 0 - x 6) + (x 6 - x 2) := by abel
    have h62 : ⟪x 0 - x 6, x 6 - x 2⟫ = 0 := by
      rw [hb, inner_neg_left, hs1, neg_zero]
    rw [e, inner_add_left, real_inner_comm (x 0 - x 6) (x 6 - x 2), h62, add_zero]
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr (fun e => absurd (hx e) (by decide)))
  refine ⟨⟪x 0 - x 2, x 0 - x 6⟫ / (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2]).det,
    div_pos hpos hd0, fun i => ?_⟩
  have key := pair_det_198 (frameE x 1 0 2 6) (x 0 - x 6) _ _ (frameY x 1 0 2 6 i - frameY x 1 0 2 6 2)
    (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2) hp hq
  rw [← x_sub_198 hE, ← x_sub_198 hE, real_inner_comm (x i - x 2) (x 0 - x 6),
    real_inner_comm (x 0 - x 2) (x 0 - x 6)] at key
  field_simp
  linarith

/-- Positive / zero / negative first and second keys of facets on vertex differences. -/
theorem pos_of_198 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b : Fin 7)
    (ha : a ∈ s0x_S24 t) (hb : b ∉ s0x_S24 t) : 0 < ⟪F.N t, x a - x b⟫ := by
  rw [F.inner_sub, F.zero t a ha]; linarith [F.neg t b hb]

theorem neg_of_198 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b : Fin 7)
    (ha : a ∉ s0x_S24 t) (hb : b ∈ s0x_S24 t) : 0 < -⟪F.N t, x a - x b⟫ := by
  rw [F.inner_sub, F.zero t b hb]; linarith [F.neg t a ha]

theorem zero_of_198 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b : Fin 7)
    (ha : a ∈ s0x_S24 t) (hb : b ∈ s0x_S24 t) : ⟪F.N t, x a - x b⟫ = 0 := by
  rw [F.inner_sub, F.zero t a ha, F.zero t b hb, sub_self]

/-- Facet `G = 235` at the first key `x0 - x6`: nonnegative iff `G >= 0`. -/
theorem facG_first_198 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {s t : ℝ} (H : Facts (frameY x 1 0 2 6) s t)
    (hG : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 0 - frameY x 1 0 2 6 6]).det) :
    0 ≤ ⟪F.N 6, x 0 - x 6⟫ := by
  have hp : ⟪F.N 6, emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2)⟫ = 0 := by
    rw [← x_sub_198 hE]; exact zero_of_198 F 6 3 2 (by decide) (by decide)
  have hq : ⟪F.N 6, emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2)⟫ = 0 := by
    rw [← x_sub_198 hE]; exact zero_of_198 F 6 5 2 (by decide) (by decide)
  have key := pair_det_198 (frameE x 1 0 2 6) (F.N 6) _ _ (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 6)
    (frameY x 1 0 2 6 1 - frameY x 1 0 2 6 2) hp hq
  rw [← x_sub_198 hE, ← x_sub_198 hE] at key
  have h12 : ⟪F.N 6, x 1 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]; exact F.neg 6 1 (by decide)
  have hf1 := H.f1
  by_contra hX
  push Not at hX
  nlinarith [mul_pos_of_neg_of_neg (show (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 1 - frameY x 1 0 2 6 2]).det < 0 by linarith) hX,
    mul_nonneg hG (neg_nonneg.mpr h12.le)]

def cS198 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem inj_cS198 : Function.Injective cS198 := by
  intro i j h
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [cS198]

theorem ndp_five_198 {z0 z1 z2 z3 z4 : ℝ} (h20 : z2 < z0) (h21 : z2 < z1) (h24 : z2 < z4)
    (h10 : z1 < z0) (h32 : z3 = z2) :
    NDP z0 z1 z2 z3 ∧ NDP z0 z1 z2 z4 ∧ NDP z0 z1 z3 z4 ∧ NDP z0 z2 z3 z4 ∧ NDP z1 z2 z3 z4 := by
  subst h32
  unfold NDP
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [h20, h21, h24, h10]

/-- **s198, tie leaf of S_A1.** -/
theorem isRupert_SA1_tie_of_G {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hq1 : 1 < frameY x 1 0 2 6 3 1)
    (hG : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 0 - frameY x 1 0 2 6 6]).det)
    (hs1 : ⟪x 6 - x 0, x 6 - x 2⟫ = 0) (hs2 : ⟪x 6 - x 0, x 3 - x 2⟫ = 0) :
    IsRupert (Finset.univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have H := facts_of_fac F hs ht hx3
  obtain ⟨lam, hlam, hd⟩ := depth_height_198 hE H hx hs1 hs2
  have hG6 := facG_first_198 F hE H hG
  -- depths
  have hz : ∀ i, ⟪x i, x 0 - x 6⟫ = ⟪x 2, x 0 - x 6⟫ + ⟪x i - x 2, x 0 - x 6⟫ := by
    intro i; rw [inner_sub_left]; ring
  have D2 : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 2 - frameY x 1 0 2 6 2]).det = 0 := by
    simp [Matrix.det_fin_three]
  have D3 : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det = 0 := by
    simp [Matrix.det_fin_three]; ring
  have D01 : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 1 - frameY x 1 0 2 6 2]).det <
      (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2]).det := by
    have p32 := H.p32
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
    simp
    nlinarith
  have d0 := H.d0
  have d1 := H.d1
  have d4 := H.d4
  have e2 := hd 2
  have e3 := hd 3
  have e0 := hd 0
  have e1 := hd 1
  have e4 := hd 4
  rw [D2] at e2
  rw [D3] at e3
  obtain ⟨q0, q1, q2, q3, q4⟩ := ndp_five_198
    (z0 := ⟪x 0, x 0 - x 6⟫) (z1 := ⟪x 1, x 0 - x 6⟫) (z2 := ⟪x 2, x 0 - x 6⟫)
    (z3 := ⟪x 3, x 0 - x 6⟫) (z4 := ⟪x 4, x 0 - x 6⟫)
    (by rw [hz 0, e0]; nlinarith) (by rw [hz 1, e1]; nlinarith) (by rw [hz 4, e4]; nlinarith)
    (by rw [hz 1, hz 0, e1, e0]; nlinarith [mul_lt_mul_of_pos_left D01 hlam])
    (by rw [hz 3, e3]; ring)
  let U0 : Finset (Fin 9) := {0, 2, 3, 6}
  let Dn0 : Finset (Fin 9) := {1, 4, 5, 7, 8}
  have hcyc : S0xCycUD s0x_S24 cS198 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 5) F hx inj_cS198 hcyc (x 0 - x 6)
    (x 5 - x 6) 0 ?_ ?_ (robUniLex_five_of_ndp _ q0 q1 q2 q3 q4)
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (pos_of_198 F 0 0 6 (by decide) (by decide))
    · exact Or.inl (pos_of_198 F 2 0 6 (by decide) (by decide))
    · exact Or.inl (pos_of_198 F 3 0 6 (by decide) (by decide))
    · rcases hG6.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, Or.inl (pos_of_198 F 6 5 6 (by decide) (by decide))⟩
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [zero_of_198 F 1 0 6 (by decide) (by decide), neg_zero],
        Or.inl (neg_of_198 F 1 5 6 (by decide) (by decide))⟩
    · exact Or.inr ⟨by rw [zero_of_198 F 4 0 6 (by decide) (by decide), neg_zero],
        Or.inl (neg_of_198 F 4 5 6 (by decide) (by decide))⟩
    · exact Or.inl (neg_of_198 F 5 0 6 (by decide) (by decide))
    · exact Or.inl (neg_of_198 F 7 0 6 (by decide) (by decide))
    · exact Or.inl (neg_of_198 F 8 0 6 (by decide) (by decide))

/-- `G = d1 + (t - 1) a2` on `Facts`: the first-key sign of facet `235` at `x0 - x6`. -/
theorem G_decomp_198 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det =
      (Matrix.of ![Y 3 - Y 2, Y 5 - Y 3, Y 4 - Y 6]).det +
        (t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
  have h0 := y3_coord H 0
  have h1 := y3_coord H 1
  have h2 := y3_coord H 2
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply]
  rw [h0, h1, h2]
  simp only [H.hY0, H.hY2, H.hY6]
  simp
  ring

/-- **s198, tie leaf of S_A1 (cell A literals).**  `Facts` (from `S0xFac`), the tail literal
`1 < Y3_1`, the cell-A literals `1 <= t` and `0 <= det [Y3-Y2, Y5-Y3, Y4-Y6]` (pp35 digit 6 on
edge `5 -> 2`), and the two stratum equalities give `IsRupert`. -/
theorem isRupert_SA1_tie {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hq1 : 1 < frameY x 1 0 2 6 3 1) (ht1 : 1 ≤ t)
    (hd1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 3, frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6]).det)
    (hs1 : ⟪x 6 - x 0, x 6 - x 2⟫ = 0) (hs2 : ⟪x 6 - x 0, x 3 - x 2⟫ = 0) :
    IsRupert (Finset.univ.image x) := by
  have H := facts_of_fac F hs ht hx3
  refine isRupert_SA1_tie_of_G F hs ht hx3 hq1 ?_ hs1 hs2
  rw [G_decomp_198 H]
  have := H.a2
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) this.le]

end Minimality.TailSA1Tie
