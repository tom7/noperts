module

public import Minimality.Type29RimX

/-!
# Type 29: the stronger exchange of 3 and 4, and what follows at the view `P = x3 - x4` alone

* `exchange2`: at `P`, either `z6 ≤ z5`, `z0 ≤ z5`, `z0 ≤ z2` (case A), or `z5 ≤ z6`, `z2 ≤ z0`, `z5 ≤ z0` (case B).  The third inequality of each case is new; the rims are those of `Exchange.exchange`.
* With `K = k b + h e - k + h` and `Z = k a - h c`, the last two rows of either case combine to one:
  `(k - h) (x0 - x5) + h (x0 - x2)` is the vector `(-Z, K, 0)`, and case B gives its negative.
* `caseA_neg`: case A is impossible for `a (k - 1) < h c` (and `1 ≤ s`, `D1 ≠ 0`).  One row of the rim 0143 or 1435 gives `(0, 1, 0)` or `(a, 1 - b - h, 0)`;
  with `(-Z, K, 0)` this gives `x6 - x4 = (s - 1, t, 0)`, and `z4 < z6` by `OB6`.
* `caseB_K`: case B is impossible when `s K < (1 - t) Z` and `0 ≤ t Z + (s - 1) K`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.PRows
open Minimality.H29.Edge34 Minimality.H29.Exchange

section orders
variable (d : ZMod 5 → ℝ)

local macro "cls_tac" : tactic =>
  `(tactic| (
    unfold Cls Cl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (left; linarith) | (right; left; linarith) | (right; right; left; linarith) | (right; right; right; linarith)))

theorem rim1_A (h34 : d 3 < d 4) (h21 : d 2 < d 1) (h10 : d 1 < d 0) : Cls d := by cls_tac
theorem rim1_A' (h23 : d 2 < d 3) (h34 : d 3 < d 4) (h21 : d 2 ≤ d 1) (h10 : d 1 < d 0) : Cls d := by cls_tac
theorem rim2_B (h32 : d 3 < d 2) (h43 : d 4 < d 3) (h21 : d 2 < d 1) : Cls d := by cls_tac
end orders

section geom
variable {x : Fin 7 → ℝ³}

/-- **The exchange of 3 and 4**, with three rows in each case. -/
theorem exchange2 (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (h1 : N.h0 < -N.a0) (h2 : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0) :
    (0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0) ∨
    (⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 5 - x 0, x 3 - x 4⟫ ≤ 0) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := ffb N h1 h2
  obtain ⟨dn6, dn7, up6, up7⟩ := tilts N
  obtain ⟨o36, o46⟩ := depth_OB N hOB
  have Yb : Y N (-1) 0 1 = -(x 3 - x 4) := by simp only [Y]; module
  have dep : ∀ i, ⟪x i, Y N (-1) 0 1⟫ = -⟪x i, x 3 - x 4⟫ := by
    intro i; rw [Yb, inner_neg_right]
  have R1 : ¬ Cls (fun i => ⟪x (Exchange.rim1 i), Y N (-1) 0 1⟫) := by
    refine fun hc => core N hN Exchange.rim1_inj Exchange.rim1_cyc (Y N 0 0 1) ?_ ?_ hc
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [Or.inl f0, Or.inl f1, Or.inl f4, Or.inl f5]
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl f2, Or.inl f3, Or.inr ⟨f6, dn6⟩, Or.inr ⟨f7, dn7⟩, Or.inl f8]
  have R2 : ¬ Cls (fun i => ⟪x (Exchange.rim2 i), Y N (-1) 0 1⟫) := by
    refine fun hc => core N hN Exchange.rim2_inj Exchange.rim2_cyc (Y N 0 0 (-1)) ?_ ?_ hc
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl f0, Or.inl f1, Or.inl f4, Or.inl f5, Or.inr ⟨f6, up6⟩, Or.inr ⟨f7, up7⟩]
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [Or.inl f2, Or.inl f3, Or.inl f8]
  have e0 : ⟪x (Exchange.rim1 0), Y N (-1) 0 1⟫ = -⟪x 2, x 3 - x 4⟫ := dep 2
  have e1 : ⟪x (Exchange.rim1 1), Y N (-1) 0 1⟫ = -⟪x 0, x 3 - x 4⟫ := dep 0
  have e2 : ⟪x (Exchange.rim1 2), Y N (-1) 0 1⟫ = -⟪x 5, x 3 - x 4⟫ := dep 5
  have e3 : ⟪x (Exchange.rim1 3), Y N (-1) 0 1⟫ = -⟪x 6, x 3 - x 4⟫ := dep 6
  have e4 : ⟪x (Exchange.rim1 4), Y N (-1) 0 1⟫ = -⟪x 4, x 3 - x 4⟫ := dep 4
  have g0 : ⟪x (Exchange.rim2 0), Y N (-1) 0 1⟫ = -⟪x 2, x 3 - x 4⟫ := dep 2
  have g1 : ⟪x (Exchange.rim2 1), Y N (-1) 0 1⟫ = -⟪x 0, x 3 - x 4⟫ := dep 0
  have g2 : ⟪x (Exchange.rim2 2), Y N (-1) 0 1⟫ = -⟪x 5, x 3 - x 4⟫ := dep 5
  have g3 : ⟪x (Exchange.rim2 3), Y N (-1) 0 1⟫ = -⟪x 6, x 3 - x 4⟫ := dep 6
  have g4 : ⟪x (Exchange.rim2 4), Y N (-1) 0 1⟫ = -⟪x 3, x 3 - x 4⟫ := dep 3
  simp only [inner_sub_left (x 5) (x 6), inner_sub_left (x 0) (x 5), inner_sub_left (x 0) (x 2), inner_sub_left (x 2) (x 0),
    inner_sub_left (x 5) (x 0)]
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  rcases lt_trichotomy ⟪x 5, x 3 - x 4⟫ ⟪x 6, x 3 - x 4⟫ with h | h | h
  · have hB' : ⟪x 0, x 3 - x 4⟫ < ⟪x 2, x 3 - x 4⟫ ∨ ⟪x 0, x 3 - x 4⟫ < ⟪x 5, x 3 - x 4⟫ := by
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      exact hB ⟨by linarith, by linarith [hc.1], by linarith [hc.2]⟩
    rcases lt_or_ge ⟪x 0, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ with h05 | h05
    · refine R2 (rim2_B _ ?_ ?_ ?_)
      · rw [g3, g2]; linarith
      · rw [g4, g3]; linarith
      · rw [g2, g1]; linarith
    · have h02 : ⟪x 0, x 3 - x 4⟫ < ⟪x 2, x 3 - x 4⟫ := hB'.resolve_right (not_lt.2 h05)
      refine R2 (rim2a_cls _ ?_ ?_ ?_)
      · rw [g0, g1]; linarith
      · rw [g3, g2]; linarith
      · rw [g4, g3]; linarith
  · rcases lt_trichotomy ⟪x 0, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ with h05 | h05 | h05
    · have h20 : ⟪x 2, x 3 - x 4⟫ < ⟪x 0, x 3 - x 4⟫ := by
        by_contra hc
        exact hA ⟨by linarith, by linarith, by linarith [not_lt.1 hc]⟩
      refine R1 (rim1_A _ ?_ ?_ ?_)
      · rw [e3, e4]; linarith
      · rw [e2, e1]; linarith
      · rw [e1, e0]; linarith
    · rcases le_total ⟪x 0, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ with h02 | h02
      · exact hA ⟨by linarith, by linarith, by linarith⟩
      · exact hB ⟨by linarith, by linarith, by linarith⟩
    · have h02 : ⟪x 0, x 3 - x 4⟫ < ⟪x 2, x 3 - x 4⟫ := by
        by_contra hc
        exact hB ⟨by linarith, by linarith [not_lt.1 hc], by linarith⟩
      refine R2 (rim2b_cls _ ?_ ?_ ?_)
      · rw [g0, g1]; linarith
      · rw [g1, g2]; linarith
      · rw [g4, g3]; linarith
  · rcases lt_or_ge ⟪x 5, x 3 - x 4⟫ ⟪x 0, x 3 - x 4⟫ with h05 | h05
    · refine R1 (rim1_cls _ ?_ ?_ ?_)
      · rw [e1, e2]; linarith
      · rw [e2, e3]; linarith
      · rw [e3, e4]; linarith
    · have h20 : ⟪x 2, x 3 - x 4⟫ < ⟪x 0, x 3 - x 4⟫ := by
        by_contra hc
        exact hA ⟨by linarith, by linarith, by linarith [not_lt.1 hc]⟩
      refine R1 (rim1_A' _ ?_ ?_ ?_ ?_)
      · rw [e2, e3]; linarith
      · rw [e3, e4]; linarith
      · rw [e2, e1]; linarith
      · rw [e1, e0]; linarith

/-- The row of 1435 at `(a, 1 - b - h, 0)`, the common direction of 035 and 1456, for `a e ≤ n g`. -/
theorem row_flat (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hk : h ≤ k) (hn : 0 < 1 - b - h)
    (hf : a * e ≤ (1 - b - h) * (1 + c - k)) (h7 : (s - 1) * (1 - b - h) < t * a) :
    0 ≤ ⟪x 3 - x 4, Y N a (1 - b - h) 0⟫ := by
  have h1h : 0 < 1 - h := by linarith [H.hb]
  have p0 := mul_pos H.hh H.x2F3
  have p0' := mul_nonneg (sub_nonneg.2 hk) H.ha.le
  have p1 := mul_pos H.hh H.ha
  have p2 := mul_pos h1h H.x2F3
  have p4 := mul_pos H.hk hn
  have p8 := H.x0F8
  refine row_gen N hN ha2 hb0 L 2 (v := ![a, 1 - b - h, 0]) (d := ![0, 0, -1]) (fun i => ?_) 2
  rw [sg_eq]
  fin_cases i
  · left; simp [sg1435, ffp]; linarith
  · left; simp [sg1435, ffp]; linarith
  · left; simp [sg1435, ffp]; linarith
  · right; constructor
    · refine le_of_eq ?_; simp [sg1435, ffp]; ring
    · simp [sg1435, ffp]; exact H.ha
  · left; simp [sg1435, ffp]; linarith
  · right; constructor <;> simp [sg1435, ffp]
  · right; constructor
    · simp [sg1435, ffp]; linarith
    · simp [sg1435, ffp]; exact H.he
  · left; simp [sg1435, ffp]; linarith
  · left; simp [sg1435, ffp]; linarith

/-- `corner_false` with `q ≤ 0`. -/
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


/-- `caseA_neg` with `q ≤ 0`. -/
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

/-- The row of 1435 at `x6 - x4 = (s - 1, t, 0)`: impossible by itself. -/
theorem corner_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hs1 : 1 < s) (hn : 0 < 1 - b - h)
    (hq : a * (1 - k) - c * (1 - h) < 0) (h7 : t * a ≤ (s - 1) * (1 - b - h)) : False :=
  corner_false0 N hN hOB ha2 hb0 L H hs1 hn hq.le h7

/-- **Case A is impossible for `a (k - 1) < h c`.** -/
theorem caseA_neg (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hJ : a * (k - 1) < h * c) (hL : h < a) (hk : h ≤ k) (hs1 : 1 ≤ s)
    (hq : a * (1 - k) - c * (1 - h) < 0) (h1 : h ≤ 1) (hD : (1 - b) * (1 + c - k) ≠ (a - h) * e)
    (hZh : (1 - b) * (1 + c - k) < (a - h) * e → h < k * a - h * c) (hF4 : k * b + h * e - k + h < k * a - h * c)
    (hC : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫) (h05 : ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0) (h02 : ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0) : False :=
  caseA_neg0 N hN hOB ha2 hb0 L H hJ hL hk hs1 hq.le h1 hD hZh hF4 hC h05 h02

/-- **Case B is impossible when the sum of its two rows separates 3 and 4.** -/
theorem caseB_K (N : NF29 x) (hOB : OB6 x) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hk : h ≤ k)
    (h8 : s * (k * b + h * e - k + h) < (1 - t) * (k * a - h * c)) (h7 : 0 ≤ (s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c))
    (hC : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0) (h20 : ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0) (h50 : ⟪x 5 - x 0, x 3 - x 4⟫ ≤ 0) : False := by
  have r1 : 0 ≤ ⟪x 3 - x 4, Y N a (1 - b) (-h)⟫ := by
    have d1 := diff_Y N L 5 0
    simp [rimCpt] at d1
    rw [← neg_sub (x 5) (x 0)] at d1
    rw [d1, inner_neg_right, real_inner_comm]; linarith
  have r2 : 0 ≤ ⟪x 3 - x 4, Y N (-c + a) (-e - b) (k - h)⟫ := by
    have d1 := diff_Y N L 2 0
    simp [rimCpt] at d1
    rw [← neg_sub (x 2) (x 0)] at d1
    rw [d1, inner_neg_right, real_inner_comm]; linarith
  have r : 0 ≤ ⟪x 3 - x 4, Y N (k * a - h * c) (-(k * b + h * e - k + h)) 0⟫ := by
    have e1 : Y N (k * a - h * c) (-(k * b + h * e - k + h)) 0 = (k - h) • Y N a (1 - b) (-h) + h • Y N (-c + a) (-e - b) (k - h) := by
      unfold Y; module
    rw [e1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hk) r1) (mul_nonneg H.hh.le r2)
  have f8 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e - k + h)) 0 8 =
      -((1 - t) * (k * a - h * c) - s * (k * b + h * e - k + h)) := by simp [ffp]; ring
  have f7 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e - k + h)) 0 7 =
      -((s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c)) := by simp [ffp]; ring
  refine absurd r (not_le.2 (sep N hOB L H le_rfl (by rw [f8]; linarith) (Or.inr (by rw [f8]; linarith)) ?_))
  rw [f7]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hC

/-- **Region W5**: `a (k - 1) < h c`, and the two rows of case B separate 3 and 4. -/
structure RegionW5 (a b h c e k s t : ℝ) : Prop where
  hJ : a * (k - 1) < h * c
  hL : h < a
  hM : b * k + h * e < a * e + b * c
  hq : a * (1 - k) - c * (1 - h) < 0
  hs : 1 ≤ s
  hD : (1 - b) * (1 + c - k) ≠ (a - h) * e
  h8 : s * (k * b + h * e - k + h) < (1 - t) * (k * a - h * c)
  h7 : 0 ≤ (s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c)

/-- `RegionW5` in the letters of the normal form. -/
def RegionW5N (N : NF29 x) : Prop := RegionW5 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem w5_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (h1 : N.h0 ≤ 1) (R : RegionW5N N) : False := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have H := cvx_of N ha2 hb0
  have hc := exchange2 N hN hOB R.hL (by linarith [R.hM])
  unfold RegionW5N at R
  generalize -N.a0 = a, N.b0 = b, N.h0 = h, -N.a2 = c, -N.b2 = e, N.h2 = k, N.s = s, N.t = t at L H R h1
  obtain ⟨hJ, hL, hM, hq, hs, hD, h8, h7⟩ := R
  have hk := (hk_of H h1 hq).le
  have hZ := H.x0F4
  -- `K < Z`
  have hF4 : k * b + h * e - k + h < k * a - h * c := by
    refine lt_of_mul_lt_mul_left ?_ H.hs.le
    have := mul_nonneg (by linarith [H.ht] : 0 ≤ s - (1 - t)) hZ.le
    linarith
  rcases hc with ⟨hC, h05, h02⟩ | ⟨hC, h20, h50⟩
  · refine caseA_neg N hN hOB ha2 hb0 L H hJ hL hk hs hq h1 hD (fun hD1 => ?_) hF4 hC h05 h02
    by_contra hcon
    push Not at hcon
    have hLp := sub_pos.2 hL
    have k1 : k * (a - h) ≤ h * (1 + c - k) := by linarith
    have k2 : k * (1 - b) ≤ h * e := by
      rcases le_or_gt (1 - b) 0 with hb1 | hb1
      · linarith [mul_nonneg H.hk.le (by linarith : 0 ≤ -(1 - b)), mul_pos H.hh H.he]
      · refine le_of_mul_le_mul_left ?_ hLp
        have u1 := mul_le_mul_of_nonneg_right k1 hb1.le
        have u2 := mul_lt_mul_of_pos_left hD1 H.hh
        linarith
    linarith
  · exact caseB_K N hOB L H hk h8 h7 hC h20 h50

end geom

theorem not_regionW5N_of {x : Fin 7 → ℝ³} {N : NF29 x} (hI : IsNopert (univ.image x))
    (hD : StageGDomain N) : ¬ RegionW5N N := fun R =>
  w5_false N hI hD.hOB hD.ha2 hD.hb0 (Minimality.SlabH0.h0_le_one N hI hD) R

end Minimality.H29.PRows
