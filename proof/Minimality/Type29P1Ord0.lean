module

public import Minimality.Type29PRows
public import Minimality.Type29OrdStrict
public import Minimality.Type29WallGN

/-!
Type 29, piece P1 (q = 0): weak-q copies of `PRows.corner_false`, `PRows.caseA_neg`;
case A of `exchange2` is impossible at q = 0; strict order at q = 0.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Exchange Minimality.H29.PRows

namespace Minimality.H29.P1A205

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Copy of `PRows.corner_false` with weak `hq`. -/
theorem corner_false0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hs1 : 1 < s) (hn : 0 < 1 - b - h)
    (hq : a * (1 - k) - c * (1 - h) ≤ 0) (h7 : t * a ≤ (s - 1) * (1 - b - h)) : False := by
  have h1h : 0 < 1 - h := by linarith [H.hb]
  have hs' := sub_pos.2 hs1
  have hp : 0 < b * (1 - k) + e * (1 - h) := by
    have e1 : a * (b * (1 - k) + e * (1 - h)) = (1 - h) * (a * e + a * (1 - k) - c * (1 - b - h)) +
        (1 - b - h) * -(a * (1 - k) - c * (1 - h)) := by ring
    refine (mul_pos_iff_of_pos_left H.ha).1 ?_
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos h1h H.x2F3) (mul_nonneg hn.le (neg_nonneg.2 hq))
  have f2 : 0 < (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) := by
    refine (mul_pos_iff_of_pos_left H.ha).1 ?_
    have e1 : a * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) =
        (s - 1) * ((1 - h) * (a * e + a * (1 - k) - c * (1 - b - h))) +
        ((s - 1) * (1 - b - h) - t * a) * -(a * (1 - k) - c * (1 - h)) := by ring
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos hs' (mul_pos h1h H.x2F3)) (mul_nonneg (sub_nonneg.2 h7) (neg_nonneg.2 hq))
  have f0 := add_pos (mul_pos (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)) hs') (mul_pos H.x0F4 H.ht)
  have f1 := mul_pos H.hh hs'
  have f4 := mul_pos H.hk H.ht
  have f6 := H.x2F7
  have r : 0 ≤ ⟪x 3 - x 4, Y N (s - 1) t 0⟫ := by
    refine row_gen N hN ha2 hb0 L 2 (v := ![s - 1, t, 0]) (d := ![2, 0, -1]) (fun i => ?_) 2
    rw [sg_eq]
    fin_cases i
    · left; simp [sg1435, ffp]; linarith
    · left; simp [sg1435, ffp]; linarith
    · left; simp [sg1435, ffp]; linarith
    · right; constructor
      · simp [sg1435, ffp]; linarith
      · simp [sg1435, ffp]; linarith [H.ha]
    · left; simp [sg1435, ffp]; linarith
    · right; constructor <;> simp [sg1435, ffp]
    · left; simp [sg1435, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [sg1435, ffp]; ring
      · simp [sg1435, ffp]; linarith [H.ht]
    · left; simp [sg1435, ffp]; nlinarith [H.hst]
  have f8 : ffp a b h c e k s t (s - 1) t 0 8 = -(s + t - 1) := by simp [ffp]; ring
  have f7 : ffp a b h c e k s t (s - 1) t 0 7 = 0 := by simp [ffp]; ring
  exact absurd r (not_le.2 (sep N hOB L H le_rfl (by rw [f8]; linarith [H.hst]) (Or.inr (by rw [f8]; linarith [H.hst])) (by rw [f7, zero_mul])))


/-- Copy of `PRows.caseA_neg` with weak `hq`. -/
theorem caseA_neg0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hJ : a * (k - 1) < h * c) (hL : h < a) (hk : h ≤ k) (hs1 : 1 ≤ s)
    (hq : a * (1 - k) - c * (1 - h) ≤ 0) (h1 : h ≤ 1) (hD : (1 - b) * (1 + c - k) ≠ (a - h) * e)
    (hZh : (1 - b) * (1 + c - k) < (a - h) * e → h < k * a - h * c) (hF4 : k * b + h * e - k + h < k * a - h * c)
    (hC : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫) (h05 : ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0) (h02 : ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0) : False := by
  have ha := H.ha
  have hh := H.hh
  have he := H.he
  have ht := H.ht
  have hZ := H.x0F4
  have hLp := sub_pos.2 hL
  have hs' := sub_nonneg.2 hs1
  have hg0 : 0 < 1 + c - k := by
    have p := mul_pos H.hc (sub_pos.2 hL)
    have : a * (k - 1) < a * c := by linarith
    linarith [lt_of_mul_lt_mul_left this H.ha.le]
  have r1 : 0 ≤ ⟪x 3 - x 4, Y N (-a) (b - 1) h⟫ := by
    have d1 := diff_Y N L 0 5
    simp [rimCpt] at d1
    rw [← neg_sub (x 0) (x 5)] at d1
    rw [d1, inner_neg_right, real_inner_comm]; linarith
  have r2 : 0 ≤ ⟪x 3 - x 4, Y N (-a + c) (b + e) (h - k)⟫ := by
    have d1 := diff_Y N L 0 2
    simp [rimCpt] at d1
    rw [← neg_sub (x 0) (x 2)] at d1
    rw [d1, inner_neg_right, real_inner_comm]; linarith
  have rB : 0 ≤ ⟪x 3 - x 4, Y N (-(k * a - h * c)) (k * b + h * e - k + h) 0⟫ := by
    have e1 : Y N (-(k * a - h * c)) (k * b + h * e - k + h) 0 = (k - h) • Y N (-a) (b - 1) h + h • Y N (-a + c) (b + e) (h - k) := by
      unfold Y; module
    rw [e1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hk) r1) (mul_nonneg hh.le r2)
  rcases lt_or_gt_of_ne hD with hD | hD
  · -- `D1 < 0`: the line of 015 and 234, in the cone of 0143
    have hD' := sub_pos.2 hD
    have g0 := mul_pos (add_pos (mul_pos hg0 H.hb) (mul_pos he hLp)) H.x0F4
    have g2 := mul_pos H.x4F2 (sub_pos.2 hJ)
    have g3 := mul_pos ha hD'
    have g4 := mul_pos he (sub_pos.2 (hZh hD))
    have g5 := mul_pos hh hg0
    have g7 := mul_pos hLp H.x2F7
    have g8 := add_pos (mul_pos hg0 H.x0F8) (mul_pos H.hs hD')
    have r : 0 ≤ ⟪x 3 - x 4, Y N (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k)))⟫ := by
      refine row34_gen N hN ha2 hb0 L (v := ![a * (1 + c - k), e * (a - h), -(h * (1 + c - k))]) (d := ![-1, 0, 0]) ?_
      intro i
      fin_cases i
      · left; simp [sg34, ffp]; linarith
      · right; constructor
        · refine le_of_eq ?_; simp [sg34, ffp]; ring
        · simp [sg34, ffp]; exact hh
      · left; simp [sg34, ffp]; linarith
      · left; simp [sg34, ffp]; linarith
      · left; simp [sg34, ffp]; linarith
      · left; simp [sg34, ffp]; linarith
      · right; constructor
        · refine le_of_eq ?_; simp [sg34, ffp]; ring
        · simp [sg34, ffp]; exact he
      · left; simp [sg34, ffp]; linarith
      · left; simp [sg34, ffp]; linarith
    have r' : 0 ≤ ⟪x 3 - x 4, Y N 0 ((a - h) * e - (1 - b) * (1 + c - k)) 0⟫ := by
      have e1 : Y N 0 ((a - h) * e - (1 - b) * (1 + c - k)) 0 = (1 + c - k) • Y N (-a) (b - 1) h +
          Y N (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k))) := by unfold Y; module
      rw [e1, inner_add_right, real_inner_smul_right]
      exact add_nonneg (mul_nonneg hg0.le r1) r
    have f8 : ffp a b h c e k s t 0 ((a - h) * e - (1 - b) * (1 + c - k)) 0 8 = -(s * ((a - h) * e - (1 - b) * (1 + c - k))) := by
      simp [ffp]; ring
    have f7 : ffp a b h c e k s t 0 ((a - h) * e - (1 - b) * (1 + c - k)) 0 7 = (s - 1) * ((a - h) * e - (1 - b) * (1 + c - k)) := by
      simp [ffp]; ring
    have p8 := mul_pos H.hs hD'
    refine absurd r' (not_le.2 (sep N hOB L H le_rfl (by rw [f8]; linarith) (Or.inr (by rw [f8]; linarith)) ?_))
    rw [f7]; exact mul_nonneg (mul_nonneg hs' hD'.le) hC
  · -- `D1 > 0`
    have hD' := sub_pos.2 hD
    have hcr := mul_pos hh H.x2F3
    have hb1 : 0 < 1 - b := by
      by_contra hc
      have := mul_nonneg (not_lt.1 hc |> sub_nonneg.2 |> fun z => (by linarith : 0 ≤ b - 1)) hg0.le
      linarith [mul_pos hLp he]
    have hA : 0 ≤ ⟪x 3 - x 4, Y N a (1 - b - h) 0⟫ ∨ (1 < s ∧ 0 < 1 - b - h ∧ t * a ≤ (s - 1) * (1 - b - h)) := by
      rcases lt_or_ge ((1 - b - h) * (1 + c - k)) (a * e) with hf | hf
      · left
        have hf' := sub_pos.2 hf
        have han : 0 < a + (1 - b - h) := by linarith
        have q0 := add_pos (mul_pos hD' (by nlinarith [mul_nonneg (sub_nonneg.2 hk) ha.le] : 0 < (k * b + h * e) * a + (k * a - h * c) * (1 - b - h))) (mul_pos hf' hZ)
        have q1 := mul_pos ha hD'
        have q2 := add_pos_of_nonneg_of_pos (mul_nonneg hD'.le (mul_nonneg (sub_nonneg.2 h1) H.x2F3.le)) (mul_pos hf' H.x5F2)
        have q4 : 0 < a + (1 - b - h) - (a * e + a * (1 - k) - c * (1 - b - h)) := by nlinarith [mul_pos hh hg0, mul_pos hh he]
        have q4' := mul_pos he q4
        have q7 := mul_pos han H.x2F7
        have q8 := mul_pos (add_pos he hg0) H.x0F8
        have r : 0 ≤ ⟪x 3 - x 4, Y N (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2)⟫ := by
          refine row_gen N hN ha2 hb0 L 2 (v := v36 a b h c e k) (d := ![0, 0, -1]) (fun i => ?_) 2
          rw [sg_eq]
          fin_cases i
          · left
            refine (mul_pos_iff_of_pos_left hh).1 ?_
            simp [sg1435, ffp, v36]; linarith
          · left; simp [sg1435, ffp, v36]; linarith
          · left
            refine (mul_pos_iff_of_pos_left hh).1 ?_
            simp [sg1435, ffp, v36]; linarith
          · right; constructor
            · refine le_of_eq ?_; simp [sg1435, ffp, v36]; ring
            · simpa [sg1435, ffp] using ha
          · left; simp [sg1435, ffp, v36]; linarith
          · left; simp [sg1435, ffp, v36]; linarith
          · right; constructor
            · refine le_of_eq ?_; simp [sg1435, ffp, v36]; ring
            · simpa [sg1435, ffp] using he
          · left; simp [sg1435, ffp, v36]; linarith
          · left; simp [sg1435, ffp, v36]; linarith
        have e1 : ((1 - b) * (1 + c - k) - (a - h) * e) • Y N a (1 - b - h) 0 = h • Y N (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) +
            (a * e - (1 - b - h) * (1 + c - k)) • Y N (-a) (b - 1) h := by
          simp only [v36, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          unfold Y; module
        refine nonneg_of_mul_nonneg_right ?_ hD'
        rw [← real_inner_smul_right, e1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_nonneg (mul_nonneg hh.le r) (mul_nonneg hf'.le r1)
      · have hn : 0 < 1 - b - h := by
          by_contra hc
          have := mul_nonneg (by linarith : 0 ≤ -(1 - b - h)) hg0.le
          linarith [mul_pos ha he]
        rcases lt_or_ge ((s - 1) * (1 - b - h)) (t * a) with h7 | h7
        · exact Or.inl (row_flat N hN ha2 hb0 L H hk hn hf h7)
        · refine Or.inr ⟨?_, hn, h7⟩
          by_contra hc
          have : s - 1 = 0 := by linarith
          rw [this, zero_mul] at h7
          linarith [mul_pos ht ha]
    rcases hA with hA | ⟨h1s, hn, h7⟩
    swap
    · exact corner_false0 N hN hOB ha2 hb0 L H h1s hn hq h7
    rcases lt_or_ge ((s - 1) * (1 - b - h)) (t * a) with h7 | h7
    · -- `x6 - x4` between the two rows
      have hw : 0 ≤ (s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c) := by
        refine le_of_mul_le_mul_left ?_ ha
        have e1 : a * ((s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c)) =
            (s - 1) * (h * (a * e + a * (1 - k) - c * (1 - b - h))) + (k * a - h * c) * (t * a - (s - 1) * (1 - b - h)) := by ring
        rw [e1, mul_zero]
        exact add_nonneg (mul_nonneg hs' hcr.le) (mul_nonneg hZ.le (by linarith))
      have e1 : (h * (a * e + a * (1 - k) - c * (1 - b - h))) • Y N (s - 1) t 0 =
          ((s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c)) • Y N a (1 - b - h) 0 +
          (t * a - (s - 1) * (1 - b - h)) • Y N (-(k * a - h * c)) (k * b + h * e - k + h) 0 := by unfold Y; module
      have r : 0 ≤ ⟪x 3 - x 4, Y N (s - 1) t 0⟫ := by
        refine nonneg_of_mul_nonneg_right ?_ hcr
        rw [← real_inner_smul_right, e1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_nonneg (mul_nonneg hw hA) (mul_nonneg (by linarith) rB)
      have f8 : ffp a b h c e k s t (s - 1) t 0 8 = -(s + t - 1) := by simp [ffp]; ring
      have f7 : ffp a b h c e k s t (s - 1) t 0 7 = 0 := by simp [ffp]; ring
      exact absurd r (not_le.2 (sep N hOB L H le_rfl (by rw [f8]; linarith [H.hst]) (Or.inr (by rw [f8]; linarith [H.hst])) (by rw [f7, zero_mul])))
    · have f8 : ffp a b h c e k s t a (1 - b - h) 0 8 = -((1 - t) * a - s * b - s * h + s) := by simp [ffp]; ring
      have f7 : ffp a b h c e k s t a (1 - b - h) 0 7 = (s - 1) * (1 - b - h) - t * a := by simp [ffp]; ring
      have p8 := H.x0F8
      refine absurd hA (not_le.2 (sep N hOB L H le_rfl (by rw [f8]; linarith) (Or.inr (by rw [f8]; linarith)) ?_))
      rw [f7]; exact mul_nonneg (by linarith) hC

/-- Copy of `OrdStrict.tie_depth_id`. -/
private lemma tie_depth_id0 (N : NF29 x) (L : Lt N a b h c e k s t)
    (htie : s * (k * b + h * e - k + h) = (1 - t) * (k * a - h * c)) :
    (k * a - h * c) * ⟪x 5 - x 6, x 3 - x 4⟫ =
      s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + s * h * ⟪x 0 - x 2, x 3 - x 4⟫ := by
  set K : ℝ := k * a - h * c with hK_def
  set P : ℝ³ := x 3 - x 4
  set kap : ℝ := k * b + h * e - k + h with hkap_def
  have hW_vec : Y N K (-kap) 0 = (k - h) • (x 0 - x 5) + h • (x 0 - x 2) := by
    have hx0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by
      rw [show -a = N.a0 by linarith [L.ha], L.hb, L.hh]; nf29_vec N
    have hx2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by
      rw [show -c = N.a2 by linarith [L.hc], show -e = N.b2 by linarith [L.he], L.hk]; nf29_vec N
    rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel,
        show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, hx0, hx2]
    simp only [Y, hK_def, hkap_def]; module
  have hsW : s • Y N K (-kap) 0 = K • (x 5 - x 6) := by
    have hx6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
    rw [show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, hx6]
    simp only [Y, zero_smul, add_zero]
    have h1 : s * kap = (1 - t) * K := htie
    calc s • -(K • (x 4 - x 1) + (-kap) • (x 5 - x 1))
        = (-(s * K)) • (x 4 - x 1) + (s * kap) • (x 5 - x 1) := by module
      _ = (-(K * s)) • (x 4 - x 1) + (K * (1 - t)) • (x 5 - x 1) := by rw [h1]; ring_nf
      _ = K • ((x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1))) := by module
  have hdot : ⟪s • Y N K (-kap) 0, P⟫ = ⟪K • (x 5 - x 6), P⟫ := congr_arg (⟪·, P⟫) hsW
  rw [hW_vec, inner_smul_left, inner_smul_left, inner_add_left,
      inner_smul_left, inner_smul_left] at hdot
  simp only [conj_trivial] at hdot
  linarith only [hdot]

private lemma kappa_gap_id0 (a b h c e k : ℝ) :
    (1 + c - k) * ((k * a - h * c) - (k * b + h * e - k + h)) =
      (1 + c - k + e) * ((k * a - h * c) - h) + k * ((1 - b) * (1 + c - k) - (a - h) * e) := by
  ring

/-- Case A of `exchange2` is impossible at `q = 0`. -/
theorem caseA0_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs1 : 1 < s) (hq0 : a * (1 - k) = c * (1 - h)) (hk1 : k < 1) (hhk : h < k) (hha : h < a)
    (hF4 : k * b + h * e - k + h < k * a - h * c)
    (hC : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫) (h05 : ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0)
    (h02 : ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0) : False := by
  have ha := H.ha
  have hc := H.hc
  have hk1' : 0 < 1 - k := sub_pos.2 hk1
  have h1 : h ≤ 1 := by
    have : 0 < c * (1 - h) := by rw [← hq0]; exact mul_pos ha hk1'
    have := (mul_pos_iff_of_pos_left hc).1 this
    linarith
  have hg : 0 < 1 + c - k := by linarith
  have hJ : a * (k - 1) < h * c := by
    have : 0 < c * (1 - h) := by rw [← hq0]; exact mul_pos ha hk1'
    nlinarith
  by_cases hm : (1 - b) * (1 + c - k) = (a - h) * e
  · exact OrdStrict.m1_eq_zero_caseA_false N hN hOB ha2 hb0 L H hJ hha hm hF4 hC h05
  · have hZh : (1 - b) * (1 + c - k) < (a - h) * e → h < k * a - h * c := by
      intro hm1_lt
      have hid := kappa_gap_id0 a b h c e k
      have hlhs : 0 < (1 + c - k) * ((k * a - h * c) - (k * b + h * e - k + h)) :=
        mul_pos hg (sub_pos.2 hF4)
      have hterm : k * ((1 - b) * (1 + c - k) - (a - h) * e) < 0 :=
        mul_neg_of_pos_of_neg H.hk (sub_neg.2 hm1_lt)
      have hge : 0 < (1 + c - k + e) * ((k * a - h * c) - h) := by linarith only [hid, hlhs, hterm]
      linarith only [pos_of_mul_pos_right hge (add_pos hg H.he).le]
    exact caseA_neg0 N hN hOB ha2 hb0 L H hJ hha hhk.le hs1.le (by linarith) h1 hm hZh hF4 hC h05 h02

/-- Case (B) rows at `q = 0` (case (A) excluded). -/
theorem caseB0_rows (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs1 : 1 < s) (hq0 : a * (1 - k) = c * (1 - h)) (hk1 : k < 1) (hhk : h < k) (hha : h < a)
    (hF4 : k * b + h * e - k + h < k * a - h * c) (hHM : k * b + h * e < a * e + b * c) :
    ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 5 - x 0, x 3 - x 4⟫ ≤ 0 := by
  have h1 : N.h0 < -N.a0 := by linarith [L.ha, L.hh]
  have h2 : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0 := by
    have : N.h2 * N.b0 - N.h0 * N.b2 - (N.a0 * N.b2 - N.a2 * N.b0) =
        (k * b + h * e) - (a * e + b * c) := by
      rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk]; ring
    linarith
  rcases exchange2 N hN hOB h1 h2 with ⟨hC, h05, h02⟩ | hB
  · exact (caseA0_false N hN hOB ha2 hb0 L H hs1 hq0 hk1 hhk hha hF4 hC h05 h02).elim
  · exact hB

/-- Strict order at `q = 0`. -/
theorem ordS0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs1 : 1 < s) (hq0 : a * (1 - k) = c * (1 - h)) (hk1 : k < 1) (hhk : h < k) (hha : h < a)
    (hF4 : k * b + h * e - k + h < k * a - h * c) /- (ht1 : t < 1) -/
    (hHM : k * b + h * e < a * e + b * c)
    (h7 : 0 ≤ (s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c)) :
    (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
  by_contra hcon
  have hle : s * (k * b + h * e - k + h) ≤ (1 - t) * (k * a - h * c) := not_lt.1 hcon
  obtain ⟨hC, h20, h50⟩ := caseB0_rows N hN hOB ha2 hb0 L H hs1 hq0 hk1 hhk hha hF4 hHM
  rcases hle.lt_or_eq with hlt | htie
  · exact caseB_K N hOB L H hhk.le hlt h7 hC h20 h50
  · have hid := tie_depth_id0 N L htie
    have hK := H.x0F4
    have h05 : 0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫ := by
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left]; linarith only [h50]
    have h02 : 0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫ := by
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left]; linarith only [h20]
    have h_lhs : (k * a - h * c) * ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hK.le hC
    have h_t1 : 0 ≤ s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ :=
      mul_nonneg (mul_nonneg H.hs.le (sub_nonneg.2 hhk.le)) h05
    have h_t2 : 0 ≤ s * h * ⟪x 0 - x 2, x 3 - x 4⟫ :=
      mul_nonneg (mul_nonneg H.hs.le H.hh.le) h02
    have zC : ⟪x 5 - x 6, x 3 - x 4⟫ = 0 :=
      (mul_eq_zero.mp (le_antisymm h_lhs (by linarith only [hid, h_t1, h_t2]))).resolve_left hK.ne'
    have z05 : ⟪x 0 - x 5, x 3 - x 4⟫ = 0 := by
      have : s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ = 0 := by rw [zC, mul_zero] at hid; linarith only [hid, h_t1, h_t2]
      exact (mul_eq_zero.mp this).resolve_left (mul_pos H.hs (sub_pos.2 hhk)).ne'
    have z02 : ⟪x 0 - x 2, x 3 - x 4⟫ = 0 := by
      have : s * h * ⟪x 0 - x 2, x 3 - x 4⟫ = 0 := by rw [zC, mul_zero] at hid; linarith only [hid, h_t1, h_t2]
      exact (mul_eq_zero.mp this).resolve_left (mul_pos H.hs H.hh).ne'
    exact caseA0_false N hN hOB ha2 hb0 L H hs1 hq0 hk1 hhk hha hF4 zC.ge z05.le z02.le

end geom
end Minimality.H29.P1A205
