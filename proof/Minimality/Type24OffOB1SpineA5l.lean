module

public import Minimality.Type24OffOB1SpineA5k

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part l (job SPINEA5Q)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5O goals 1-2.
* `spa5o_wB_pos`, `spa5o_wB_geom`: strict `0 < ⟪x5 - x0, x2 - x6⟫` from J0MidLex and the Gram bound;
* `spa5o_z21`, `spa5o_z21_geom`: `0 < ⟪x2 - x1, x5 - x0⟫` (identity IDZ21o; no sign of T used);
* `spa5_E_cell''`, `spa5_Em_cell''`: the E / Em cells with `hwB` (and `hz`) derived.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

open Minimality.T24.ViewGen Minimality.LexCell
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Pure real core of `wB > 0`.  `hq : 0 < q` is needed in the tie branch `q = c`. -/
theorem spa5o_wB_pos {g c q wB : ℝ} (hq : 0 < q) (hG : c ^ 2 < g * q)
    (hlex : 0 < q - c ∨ (q - c = 0 ∧ 0 < c - g)) (hmid : q - c ≤ wB) : 0 < wB := by
  rcases hlex with h | ⟨h, h'⟩
  · linarith
  · exfalso
    have hc : c = q := by linarith
    subst hc
    nlinarith [mul_pos hq h']

/-- Pure real core of `z21e5 > 0` (identity `be * z21 = be (1-c1) x20 + (be c1 - b) wB + c delta`). -/
theorem spa5o_z21 {a b c1 al be c q k : ℝ} (hbe : 0 < be) (hc1 : c1 ≤ 1)
    (hx : 0 ≤ al * c + be * q + k) (hQ : b < be * c1) (hd : a * be < b * al) (hc : 0 ≤ c)
    (hw : 0 < al * c + be * q) : 0 < (al - a) * c + (be - b) * q + (1 - c1) * k := by
  have hid : be * ((al - a) * c + (be - b) * q + (1 - c1) * k) =
      be * (1 - c1) * (al * c + be * q + k) + (be * c1 - b) * (al * c + be * q) +
        c * (b * al - a * be) := by ring
  have h1 := mul_nonneg (mul_nonneg hbe.le (sub_nonneg.2 hc1)) hx
  have h2 := mul_pos (sub_pos.2 hQ) hw
  have h3 := mul_nonneg hc (sub_pos.2 hd).le
  have : 0 < be * ((al - a) * c + (be - b) * q + (1 - c1) * k) := by rw [hid]; linarith
  exact pos_of_mul_pos_right this hbe.le |>.trans_le le_rfl

/-- Geometric `wB > 0` on the `ResJ0aT` context. -/
theorem spa5o_wB_geom {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) : 0 < ⟪x 5 - x 0, x 2 - x 6⟫ := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨-, hL64, h45, h25, -⟩ := spa5_mid_fwd hT hn
  have hMid : J0MidLex x (x 5 - x 0) (x 4 - x 0) := by
    rcases hT.2 with h | ⟨-, -, -, hMid⟩
    · exact absurd h hn
    · exact hMid
  have h6 := hT.1.2.2.1
  have hlex : LexLt2 x (x 5 - x 0) (x 4 - x 0) 4 5 := by
    rcases hMid with ⟨-, b, -⟩ | ⟨a, b, c⟩
    · exact b
    · exfalso
      have a' : 0 ≤ ⟪x 5 - x 2, x 5 - x 0⟫ := by rcases a with a | a; exacts [a.le, a.1.ge]
      have b' : 0 ≤ ⟪x 4 - x 5, x 5 - x 0⟫ := by rcases b with a | a; exacts [a.le, a.1.ge]
      have c' : 0 ≤ ⟪x 6 - x 4, x 5 - x 0⟫ := by rcases c with a | a; exacts [a.le, a.1.ge]
      simp only [inner_sub_left] at a' b' c'
      have : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := max_eq_left (by linarith)
      rw [this] at h6; linarith
  have h64 : 0 ≤ ⟪x 4 - x 6, x 5 - x 0⟫ := by
    rcases hL64 with h | ⟨h, -⟩
    · exact h.le
    · exact h.ge
  have hmid : ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 2 - x 6⟫ := by
    have cm := real_inner_comm (x 5 - x 0) (x 2 - x 6)
    have e : x 2 - x 6 = (x 2 - x 5) + (x 5 - x 4) + (x 4 - x 6) := by abel
    have e2 : ⟪x 2 - x 6, x 5 - x 0⟫ = ⟪x 2 - x 5, x 5 - x 0⟫ + ⟪x 5 - x 4, x 5 - x 0⟫ + ⟪x 4 - x 6, x 5 - x 0⟫ := by
      rw [e, inner_add_left, inner_add_left]
    have e3 : ⟪x 5 - x 4, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  have hlex' : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ∨
      (⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧
        0 < ⟪x 4 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 4 - x 0⟫) := by
    have e3 : ⟪x 5 - x 4, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    have e4 : ⟪x 5 - x 4, x 4 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 4 - x 0⟫ := by
      rw [real_inner_comm, ← inner_sub_right]; congr 1; abel
    rcases hlex with h | ⟨h, h'⟩
    · left; rw [← e3]; exact h
    · right; rw [← e3, ← e4]; exact ⟨h, h'⟩
  exact spa5o_wB_pos hq hG hlex' hmid

/-- Geometric `z21e5 > 0` in the x1 frame. -/
theorem spa5o_z21_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0))
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x) :
    0 < ⟪x 2 - x 1, x 5 - x 0⟫ := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  have hwB := spa5o_wB_geom hT hn hNT hd
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have hc1 := spa5p_c1_le (F := F) hd hdec hs0 ht h4 h5 hω hx1
  -- c ≥ 0
  have h6 := hT.1.2.2.1
  obtain ⟨-, -, h45, h25, -⟩ := spa5_mid_fwd hT hn
  have hc : 0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra hc
    push Not at hc
    have h46 : 0 ≤ ⟪x 4 - x 6, x 5 - x 0⟫ := by
      obtain ⟨-, hL64, -, -, -⟩ := spa5_mid_fwd hT hn
      rcases hL64 with h | ⟨h, -⟩
      · exact h.le
      · exact h.ge
    simp only [inner_sub_left] at h46 h45 h25
    refine hNT (Or.inl (spa5_rob0 (by linarith) (by linarith) ?_ ?_))
    · simp only [inner_sub_left] at hc ⊢; linarith
    · simp only [inner_sub_left] at hq ⊢; linarith
  have hx20 : 0 ≤ ⟪x 2 - x 0, x 5 - x 0⟫ := by
    have : x 2 - x 0 = (x 2 - x 5) + (x 5 - x 0) := by abel
    rw [this, inner_add_left]
    linarith [real_inner_self_nonneg (x := x 5 - x 0)]
  have e21 : x 2 - x 1 = (α - a) • (x 4 - x 0) + (β - b) • (x 5 - x 0) + (1 - c1) • (x 6 - x 0) := by
    have : x 2 - x 1 = (x 2 - x 6) + (x 6 - x 0) - (x 1 - x 0) := by abel
    rw [this, hd, hx1]; simp only [sub_smul, one_smul]; abel
  have e20 : x 2 - x 0 = (x 6 - x 0) + (α • (x 4 - x 0) + β • (x 5 - x 0)) := by rw [← hd]; abel
  rw [e21]
  rw [e20] at hx20
  rw [hd, spa5n_inner_w] at hwB
  simp only [inner_add_left, real_inner_smul_left] at hx20 ⊢
  have k3 := real_inner_comm (x 5 - x 0) (x 6 - x 0)
  have k1 := real_inner_comm (x 4 - x 0) (x 5 - x 0)
  rw [k1] at hwB
  refine spa5o_z21 (a := a) (b := b) (c1 := c1) (al := α) (be := β) (c := ⟪x 4 - x 0, x 5 - x 0⟫)
    (q := ⟪x 5 - x 0, x 5 - x 0⟫) (k := ⟪x 6 - x 0, x 5 - x 0⟫) (by linarith) hc1 (by linarith) hb1
    (by linarith) hc (by linarith)


/-- E cell without `hwB`: the strict `wB > 0` is derived (`spa5o_wB_geom`). -/
theorem spa5_E_cell'' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0))
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (hTn : ⟪x 1 - x 0, x 2 - x 6⟫ < 0) : Gen.LexAny F :=
  spa5_E_cell' hT hn hNT hd hdec ht hst hx1 h4 h5 hω hm hm1 hX (spa5o_wB_geom hT hn hNT hd) hTn

/-- Em cell without `hwB` and `hz`: both derived (`spa5o_wB_geom`, `spa5o_z21_geom`). -/
theorem spa5_Em_cell'' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0))
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (hTp : 0 < ⟪x 1 - x 0, x 2 - x 6⟫) : Gen.LexAny F :=
  spa5_Em_cell' hT hn hNT hd hdec ht hst hx1 h4 h5 hω hm hm1 hX (spa5o_wB_geom hT hn hNT hd) hTp
    (spa5o_z21_geom hT hn hNT hd hdec ht hx1 h4 h5 hω)

end Minimality.T24.OSpec
