module

public import Minimality.LexCell
public import Minimality.HeadTie
public import Minimality.TailWire

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset

namespace Minimality.HeadTieTilt

open Minimality Minimality.H21 Minimality.LexCell Minimality.Frame Minimality.TailEVT
open Minimality.T24 Minimality.T24.SAT Minimality.T24.M4 Minimality.T24.TailCerts
open Minimality.T24.ResidueRows Minimality.TailWire

/-! ## Helper 1: `robUniLex_six` (6-cycle lexicographic unimodality) -/

private lemma lexLt3_trans {a b c : ℝ × ℝ × ℝ} (h1 : LexLt3 a b) (h2 : LexLt3 b c) : LexLt3 a c := by
  rcases h1 with h1 | ⟨e1, h1 | ⟨e2, h1⟩⟩ <;> rcases h2 with h2 | ⟨e1', h2 | ⟨e2', h2⟩⟩
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · right; exact ⟨by linarith, Or.inl (by linarith)⟩
  · right; exact ⟨by linarith, Or.inl (by linarith)⟩
  · exact Or.inl (by linarith)
  · right; exact ⟨by linarith, Or.inl (by linarith)⟩
  · right; exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

/-- Robust lexicographic unimodality on a 6-cycle with chain `1 < 2 < 3 < 4 < 5` and `0 < 5`
(peak at `5`, valley at `0` or `1`). -/
theorem robUniLex_six (z : ZMod 6 → ℝ × ℝ × ℝ)
    (h12 : LexLt3 (z 1) (z 2)) (h23 : LexLt3 (z 2) (z 3))
    (h34 : LexLt3 (z 3) (z 4)) (h45 : LexLt3 (z 4) (z 5))
    (h05 : LexLt3 (z 0) (z 5)) :
    RobUniLex z := by
  have hchain : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 5 → LexLt3 (z (i : ZMod 6)) (z (j : ZMod 6)) := by
    intro i j hi hij hj
    have hi5 : i ≤ 4 := by omega
    interval_cases i <;> interval_cases j
    · exact h12
    · exact lexLt3_trans h12 h23
    · exact lexLt3_trans (lexLt3_trans h12 h23) h34
    · exact lexLt3_trans (lexLt3_trans (lexLt3_trans h12 h23) h34) h45
    · exact h23
    · exact lexLt3_trans h23 h34
    · exact lexLt3_trans (lexLt3_trans h23 h34) h45
    · exact h34
    · exact lexLt3_trans h34 h45
    · exact h45
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 ∨ B = 5 := by revert B; decide
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hd5 : d = 5
    · subst hd5; right; right; left; simpa using h05
    · right; right; right; simpa using hchain c d (by omega) hcd (by omega)
  · left
    have hlt := hchain 1 (1 + b) (by omega) (by omega) (by omega)
    simpa [Nat.cast_add] using hlt
  · left
    have hlt := hchain 2 (2 + b) (by omega) (by omega) (by omega)
    simpa [Nat.cast_add] using hlt
  · by_cases hb2 : b ≤ 2
    · left
      have hlt := hchain 3 (3 + b) (by omega) (by omega) (by omega)
      simpa [Nat.cast_add] using hlt
    · have hb3 : b = 3 := by omega
      have hc4 : c = 4 := by omega
      have hd5 : d = 5 := by omega
      subst hb3 hc4 hd5
      right; right; right
      have h12' : (3 : ZMod 6) + ((4 : ℕ) : ZMod 6) = 1 := by decide
      have h23' : (3 : ZMod 6) + ((5 : ℕ) : ZMod 6) = 2 := by decide
      rw [h12', h23']; exact h12
  · by_cases hb1 : b = 1
    · subst hb1; left
      have h45' : (4 : ZMod 6) + ((1 : ℕ) : ZMod 6) = 5 := by decide
      rw [h45']; exact h45
    · right; right; right
      have hc' : (4 : ZMod 6) + (c : ZMod 6) = ((c - 2 : ℕ) : ZMod 6) := by
        have : c = 3 ∨ c = 4 := by omega
        rcases this with rfl | rfl <;> decide
      have hd' : (4 : ZMod 6) + (d : ZMod 6) = ((d - 2 : ℕ) : ZMod 6) := by
        have : d = 4 ∨ d = 5 := by omega
        rcases this with rfl | rfl <;> decide
      rw [hc', hd']
      exact hchain (c - 2) (d - 2) (by omega) (by omega) (by omega)
  · right; right; right
    have hc' : (5 : ZMod 6) + (c : ZMod 6) = ((c - 1 : ℕ) : ZMod 6) := by
      have : c = 2 ∨ c = 3 ∨ c = 4 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hd' : (5 : ZMod 6) + (d : ZMod 6) = ((d - 1 : ℕ) : ZMod 6) := by
      have : d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [hc', hd']
    exact hchain (c - 1) (d - 1) (by omega) (by omega) (by omega)

/-! ## Helper 2: `facF_iff` -/

/-- Facet `F` (`5 = {1, 2, 6}`) faces strictly up at `x 5 - x 0` iff `frameY x 1 0 2 6 5 0 < 1`. -/
theorem facF_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 5, x 5 - x 0⟫ ↔ frameY x 1 0 2 6 5 0 < 1 := by
  have hE := frameE_det_ne_of_fac F
  have h5 := frameY_eq_obl hE 5
  have ha5 : frameY x 1 0 2 6 5 0 = oblX0 x 5 := by rw [h5]; simp
  have ev5 := fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at ev5
  have hid : ⟪F.N 5, x 5 - x 0⟫ = (1 - oblX0 x 5) * (-F.f 5 (x 0)) := by
    rw [F.inner_sub, ev5]; ring
  have hpos : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
  rw [ha5, hid, mul_pos_iff_of_pos_right hpos, sub_pos]

/-! ## Main Theorem: `isRupert_head_tieTilt` -/

private def c6 : ZMod 6 → Fin 7 := ![1, 6, 4, 3, 5, 2]

/-- **HT152 (`isRupert_head_tieTilt`)**: head tie face `a5 < 1`, `φ₀ < 0` (`s153` LXC tie tilt).
Uses rim `![1, 6, 4, 3, 5, 2]` (`U = {5, 6, 7, 8}`, `Dn = {0, 1, 2, 3, 4}`), base view `x 5 - x 0`,
and first-order tilt `e = (x 2 - x 5) + (-L / (2 ‖x 3 - x 5‖²)) • (x 3 - x 5)`. -/
theorem isRupert_head_tieTilt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ha5 : frameY x 1 0 2 6 5 0 < 1)
    (h25 : ⟪x 2 - x 5, x 5 - x 0⟫ = 0)
    (h35 : ⟪x 3 - x 5, x 5 - x 0⟫ = 0)
    (hphi : ⟪x 2 - x 5, x 4 - x 5⟫ < 0)
    (hz1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (hz64 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫) :
    IsRupert (univ.image x) := by
  have hx : Function.Injective x := EdgeViewLink.inj_of_fac24 F
  have h35_ne : x 3 - x 5 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have h25_ne : x 2 - x 5 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have h50_ne : x 5 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  let N3 : ℝ := ‖x 3 - x 5‖ ^ 2
  have hN3 : 0 < N3 := sq_pos_of_pos (norm_pos_iff.mpr h35_ne)
  let L : ℝ := ⟪x 2 - x 5, x 3 - x 5⟫
  have hL_eq : L = s * ⟪x 2 - x 5, x 4 - x 5⟫ := by
    dsimp [L]
    rw [HeadTie.piv253 (x 0) (x 2) (x 3) (x 4) (x 5) hx3, h25, mul_zero, add_zero]
  have hL : L < 0 := by rw [hL_eq]; exact mul_neg_of_pos_of_neg hs hphi
  let beta : ℝ := -L / (2 * N3)
  have hbeta : 0 < beta := div_pos (neg_pos.mpr hL) (by positivity)
  let e : ℝ³ := (x 2 - x 5) + beta • (x 3 - x 5)
  have hc6 : Function.Injective c6 := by
    intro i j hij
    have hZ : ∀ z : ZMod 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
    rcases hZ i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hZ j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [c6]
  have hc6_val : c6 0 = 1 ∧ c6 1 = 6 ∧ c6 2 = 4 ∧ c6 3 = 3 ∧ c6 4 = 5 ∧ c6 5 = 2 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let U0 : Finset (Fin 9) := {5, 6, 7, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 3, 4}
  have hcyc : S0xCycUD s0x_S24 c6 {5, 6, 7, 8} {0, 1, 2, 3, 4} := by decide
  refine LexCell.isRupert_of_lexCell (k := 6) (by norm_num) F hx hc6 hcyc (x 5 - x 0) e 0 ?_ ?_ ?_
  · -- hU: t ∈ {5, 6, 7, 8}
    intro idx hidx
    have hidx' : idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx; exact hidx
    rcases hidx' with rfl | rfl | rfl | rfl
    · exact Or.inl ((facF_iff F).mpr ha5)
    · left
      rw [F.inner_sub, F.zero 6 5 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 6 0 (by decide))
    · left
      have h7 : F.f 7 (x 3) - F.f 7 (x 0) =
          s * (F.f 7 (x 4) - F.f 7 (x 0)) + t * (F.f 7 (x 5) - F.f 7 (x 0)) := by
        have h := congrArg (fun v => ⟪F.N 7, v⟫) hx3
        simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
        exact h
      rw [F.zero 7 3 (by decide), zero_sub] at h7
      have h70 : 0 < -F.f 7 (x 0) := neg_pos.mpr (F.neg 7 0 (by decide))
      have h74 : 0 < -F.f 7 (x 4) := neg_pos.mpr (F.neg 7 4 (by decide))
      have hprod : 0 < t * ⟪F.N 7, x 5 - x 0⟫ := by
        rw [F.inner_sub]; nlinarith
      exact (mul_pos_iff_of_pos_left ht).mp hprod
    · left
      have h8 : F.f 8 (x 3) - F.f 8 (x 0) =
          s * (F.f 8 (x 4) - F.f 8 (x 0)) + t * (F.f 8 (x 5) - F.f 8 (x 0)) := by
        have h := congrArg (fun v => ⟪F.N 8, v⟫) hx3
        simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
        exact h
      rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), zero_sub] at h8
      have h80 : 0 < -F.f 8 (x 0) := neg_pos.mpr (F.neg 8 0 (by decide))
      have hprod : 0 < t * ⟪F.N 8, x 5 - x 0⟫ := by
        rw [F.inner_sub]; nlinarith
      exact (mul_pos_iff_of_pos_left ht).mp hprod
  · -- hD: t ∈ {0, 1, 2, 3, 4}
    intro idx hidx
    have hidx' : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx; exact hidx
    rcases hidx' with rfl | rfl | rfl | rfl | rfl
    · left; rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero]
      exact neg_pos.mpr (F.neg 0 5 (by decide))
    · left; rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero]
      exact neg_pos.mpr (F.neg 1 5 (by decide))
    · right
      refine ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_zero, neg_zero]
      · dsimp [e]
        rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
          F.zero 2 2 (by decide), F.zero 2 5 (by decide), sub_self, sub_zero, zero_add]
        linarith [mul_pos hbeta (neg_pos.mpr (F.neg 2 3 (by decide)))]
    · right
      refine ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide), sub_zero, neg_zero]
      · dsimp [e]
        rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
          F.zero 3 3 (by decide), F.zero 3 5 (by decide), sub_self, sub_zero, mul_zero, add_zero]
        exact neg_pos.mpr (F.neg 3 2 (by decide))
    · left; rw [F.inner_sub, F.zero 4 0 (by decide), sub_zero]
      exact neg_pos.mpr (F.neg 4 5 (by decide))
  · -- hR: RobUniLex on ![1, 6, 4, 3, 5, 2]
    refine robUniLex_six _ ?_ ?_ ?_ ?_ ?_
    · -- 6 < 4
      rw [hc6_val.2.1, hc6_val.2.2.1]
      exact Or.inl (sub_pos.mpr hz64)
    · -- 4 < 3
      left
      have h45_lt : ⟪x 4 - x 5, x 5 - x 0⟫ < 0 := by
        have hdiff : x 3 - x 5 = s • (x 4 - x 5) + (s + t - 1) • (x 5 - x 0) := by
          have h1 : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
          have h4 : x 4 - x 0 = (x 4 - x 5) + (x 5 - x 0) := by abel
          rw [h1, hx3, h4]; module
        have hinner := congrArg (fun v => ⟪v, x 5 - x 0⟫) hdiff
        simp only [inner_add_left, real_inner_smul_left, h35, real_inner_self_eq_norm_sq] at hinner
        have h50sq : 0 < ‖x 5 - x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h50_ne)
        have hprod : 0 < (s + t - 1) * ‖x 5 - x 0‖ ^ 2 := mul_pos (sub_pos.mpr hst) h50sq
        nlinarith
      rw [inner_sub_left] at h45_lt h35
      dsimp; rw [hc6_val.2.2.1, hc6_val.2.2.2.1]; linarith
    · -- 3 < 5
      right
      refine ⟨?_, Or.inl ?_⟩
      · rw [inner_sub_left] at h35; dsimp; rw [hc6_val.2.2.2.1, hc6_val.2.2.2.2.1]; linarith
      · have he3 : ⟪x 5 - x 3, e⟫ = -(L / 2) := by
          have hneg : x 5 - x 3 = -(x 3 - x 5) := by abel
          rw [hneg, inner_neg_left]
          dsimp [e]
          have hcomm : ⟪x 3 - x 5, x 2 - x 5⟫ = L := real_inner_comm _ _
          rw [inner_add_right, real_inner_smul_right, hcomm, real_inner_self_eq_norm_sq]
          change -(L + beta * N3) = -(L / 2)
          dsimp [beta]; field_simp [hN3.ne']; ring
        dsimp; rw [hc6_val.2.2.2.1, hc6_val.2.2.2.2.1, ← inner_sub_left, he3]; linarith
    · -- 5 < 2
      right
      refine ⟨?_, Or.inl ?_⟩
      · rw [inner_sub_left] at h25; dsimp; rw [hc6_val.2.2.2.2.1, hc6_val.2.2.2.2.2]; linarith
      · have he2 : ⟪x 2 - x 5, e⟫ = ‖x 2 - x 5‖ ^ 2 - L ^ 2 / (2 * N3) := by
          dsimp [e]
          rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
          change ‖x 2 - x 5‖ ^ 2 + beta * L = ‖x 2 - x 5‖ ^ 2 - L ^ 2 / (2 * N3)
          dsimp [beta]; ring
        have hcs : L ^ 2 ≤ ‖x 2 - x 5‖ ^ 2 * N3 := by
          have h := abs_real_inner_le_norm (x 2 - x 5) (x 3 - x 5)
          have hsq := sq_le_sq' (by nlinarith [abs_nonneg L, norm_nonneg (x 2 - x 5), norm_nonneg (x 3 - x 5), h]) h
          nlinarith [sq_abs L]
        have h25sq : 0 < ‖x 2 - x 5‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h25_ne)
        have hhalf : ‖x 2 - x 5‖ ^ 2 / 2 ≤ ‖x 2 - x 5‖ ^ 2 - L ^ 2 / (2 * N3) := by
          have hdiv : L ^ 2 / (2 * N3) ≤ (‖x 2 - x 5‖ ^ 2 * N3) / (2 * N3) :=
            div_le_div_of_nonneg_right hcs (by positivity)
          have heq : (‖x 2 - x 5‖ ^ 2 * N3) / (2 * N3) = ‖x 2 - x 5‖ ^ 2 / 2 := by
            field_simp [hN3.ne']
          linarith
        dsimp; rw [hc6_val.2.2.2.2.1, hc6_val.2.2.2.2.2, ← inner_sub_left, he2]; linarith
    · -- 1 < 2
      left
      rw [inner_sub_left] at h25
      dsimp; rw [hc6_val.1, hc6_val.2.2.2.2.2]; linarith

end Minimality.HeadTieTilt

#print axioms Minimality.HeadTieTilt.robUniLex_six
#print axioms Minimality.HeadTieTilt.facF_iff
#print axioms Minimality.HeadTieTilt.isRupert_head_tieTilt
