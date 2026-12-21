module

public import Minimality.Type29WallP1
public import Minimality.Type29WallM1Low

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell
open Minimality.H29.Exchange Minimality.H29.PRows Minimality.H29.OrdStrict Minimality.H29.WallM1Low

namespace Minimality.H29.M1Q0

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Exact `A181.txt` (3) identity: `g * (K - κ) = (g + e) * (K - h) + k * m1`. -/
lemma kg_id (a b h c e k : ℝ) :
    (1 + c - k) * ((k * a - h * c) - (k * b + h * e - k + h)) =
      (1 + c - k + e) * ((k * a - h * c) - h) + k * ((1 - b) * (1 + c - k) - (a - h) * e) := by
  ring

/-- At the order tie `s * κ = (1 - t) * K`, `s * (K - κ) = (s + t - 1) * K`. -/
lemma tk_sub {K kap s t : ℝ} (htie : s * kap = (1 - t) * K) :
    s * (K - kap) = (s + t - 1) * K := by
  linarith only [htie]

/-- **A181.txt (1)**: at the order tie `s * κ = (1 - t) * K`, `s • Y N K (-κ) 0 = K • (x 5 - x 6)`,
    and therefore `K * (z5 - z6) = s * (k - h) * (z0 - z5) + s * h * (z0 - z2)`. -/
lemma td_id (N : NF29 x) (L : Lt N a b h c e k s t)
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


theorem ordLe_q0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hJ : a * (k - 1) < h * c) (hL : h < a) (hM : b * k + h * e < a * e + b * c)
    (hs1 : 1 ≤ s) (hk_lt : h < k)
    (hm1 : (1 - b) * (1 + c - k) = (a - h) * e)
    (hord : s * (k * b + h * e - k + h) ≤ (1 - t) * (k * a - h * c)) :
    False := by
  have hK : 0 < k * a - h * c := H.x0F4
  have hS : 0 < s + t - 1 := by linarith [H.hst]
  have hF4 : k * b + h * e - k + h < k * a - h * c := by
    have hpos : 0 < s * ((k * a - h * c) - (k * b + h * e - k + h)) := by
      have : (s + t - 1) * (k * a - h * c) ≤ s * ((k * a - h * c) - (k * b + h * e - k + h)) := by
        linarith only [hord]
      exact lt_of_lt_of_le (mul_pos hS hK) this
    linarith only [pos_of_mul_pos_right hpos H.hs.le]
  have hg : 0 < 1 + c - k := by
    have p := mul_pos H.hc (sub_pos.2 hL)
    have : a * (k - 1) < a * c := by linarith only [hJ, p]
    linarith only [lt_of_mul_lt_mul_left this H.ha.le]
  have hc := exchange2 N hN hOB (by rw [show N.a0 = -a by linarith [L.ha], ← L.hh]; linarith [hL])
    (by rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, show N.a2 = -c by linarith [L.hc],
            show N.b2 = -e by linarith [L.he], ← L.hk]; linarith [hM])
  rcases hc with ⟨hC, h05, _⟩ | ⟨hC, h20, h50⟩
  · exact m1_eq_zero_caseA_false N hN hOB ha2 hb0 L H hJ hL hm1 hF4 hC h05
  · rcases hord.lt_or_eq with hlt | htie
    · have h7 : 0 ≤ (s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c) := by
        have hgkap : (1 + c - k) * (k * b + h * e - k + h) =
            h * (1 + c - k + e) - e * (k * a - h * c) := by
          have hid := kg_id a b h c e k
          have hm0 : (1 - b) * (1 + c - k) - (a - h) * e = 0 := sub_eq_zero.2 hm1
          rw [hm0, mul_zero, add_zero] at hid
          linarith only [hid]
        have hid : (1 + c - k) * ((s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c)) =
            (s - 1) * h * (1 + c - k + e) + (k * a - h * c) * (t * (1 + c - k) - (s - 1) * e) := by
          calc (1 + c - k) * ((s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c))
              = (s - 1) * ((1 + c - k) * (k * b + h * e - k + h)) + t * (1 + c - k) * (k * a - h * c) := by ring
            _ = (s - 1) * (h * (1 + c - k + e) - e * (k * a - h * c)) + t * (1 + c - k) * (k * a - h * c) := by rw [hgkap]
            _ = (s - 1) * h * (1 + c - k + e) + (k * a - h * c) * (t * (1 + c - k) - (s - 1) * e) := by ring
        have hpos : 0 < (s - 1) * h * (1 + c - k + e) + (k * a - h * c) * (t * (1 + c - k) - (s - 1) * e) :=
          add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) H.hh.le) (add_pos hg H.he).le)
            (mul_pos hK H.x2F7)
        exact (pos_of_mul_pos_right (by rw [hid]; exact hpos) hg.le).le
      exact caseB_K N hOB L H hk_lt.le hlt h7 hC h20 h50
    · have hid := td_id N L htie
      have h05 : 0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫ := by
        rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left]; linarith only [h50]
      have h02 : 0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫ := by
        rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left]; linarith only [h20]
      have h_lhs : (k * a - h * c) * ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hK.le hC
      have h_t1 : 0 ≤ s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ :=
        mul_nonneg (mul_nonneg H.hs.le (sub_nonneg.2 hk_lt.le)) h05
      have h_t2 : 0 ≤ s * h * ⟪x 0 - x 2, x 3 - x 4⟫ :=
        mul_nonneg (mul_nonneg H.hs.le H.hh.le) h02
      have zC : ⟪x 5 - x 6, x 3 - x 4⟫ = 0 :=
        (mul_eq_zero.mp (le_antisymm h_lhs (by linarith only [hid, h_t1, h_t2]))).resolve_left hK.ne'
      have z05 : ⟪x 0 - x 5, x 3 - x 4⟫ = 0 := by
        have : s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ = 0 := by rw [zC, mul_zero] at hid; linarith only [hid, h_t1, h_t2]
        exact (mul_eq_zero.mp this).resolve_left (mul_pos H.hs (sub_pos.2 hk_lt)).ne'
      exact m1_eq_zero_caseA_false N hN hOB ha2 hb0 L H hJ hL hm1 hF4 zC.ge z05.le


/-- `Y.P > 0` (copy of the first part of `WallGN.wallGN_signs`; no `q < 0` needed). -/
theorem yP_pos_q0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (G : GuardT a b h c e k s t)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)) :
    0 < ⟪x 5 - x 1, x 3 - x 4⟫ := by
  have hS : 0 < s + t - 1 := by linarith [H.hst]
  have hs1 : 0 < s - 1 := sub_pos.2 G.hs
  have hah : 0 < a - h := sub_pos.2 G.hah
  have ⟨hYT, hPT⟩ : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
    rcases le_or_gt 0 ((1 + c - k) * (b - 1) + e * (a - h)) with hm | hm
    · obtain ⟨h0T, hXT, hPT⟩ := rowsT N hN ha2 hb0 L H G hm
      have e0 : x 0 - x 1 = h • (x 3 - x 4) - (a - h) • (x 4 - x 1) + b • (x 5 - x 1) := by
        rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have hd := congrArg (fun v => ⟪v, TT x a h c e k⟫) e0
      simp only [inner_add_left, inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at hd
      have hYT' : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
        have hby : b * ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
          nlinarith [hd, h0T, hPT, hXT, H.hh, hah]
        exact nonpos_of_mul_nonpos_right hby H.hb
      exact ⟨hYT', hPT⟩
    · obtain ⟨_, hYT', hPT⟩ := rowsT' N hN ha2 hb0 L H G hm
      exact ⟨hYT', hPT⟩
  have hQP := qP_pos N hN hOB L H G hL hPT
  have hBP : ⟪x 4 - x 6, x 3 - x 4⟫ < 0 := by
    have hP : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
    have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    rw [hP, inner_sub_right, real_inner_comm (x 3 - x 6) (x 4 - x 6)]
    linarith [hOB.1]
  have hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫ := by
    by_contra hy
    push Not at hy
    have hQeq : QQ x h k = (-(k * a - h * c)) • (x 4 - x 1) + (k * b + h * e) • (x 5 - x 1) := by
      rw [QQ_eq N L]; module
    have hd := congrArg (fun v => ⟪v, x 3 - x 4⟫) hQeq
    simp only [inner_add_left, real_inner_smul_left] at hd
    have hH : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
    have hXP : ⟪x 4 - x 1, x 3 - x 4⟫ < 0 := by
      have : 0 < (-(k * a - h * c)) * ⟪x 4 - x 1, x 3 - x 4⟫ := by nlinarith [H.x0F4]
      nlinarith [H.x0F4]
    have hB_eq : x 4 - x 6 = (-(s - 1)) • (x 4 - x 1) + (-t) • (x 5 - x 1) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hBdot := congrArg (fun v => ⟪v, x 3 - x 4⟫) hB_eq
    simp only [inner_add_left, real_inner_smul_left] at hBdot
    nlinarith [H.ht]
  exact hYP


/-- Both guards of `WallBN` hold at `m1 = 0` (else `m1 > 0`). -/
theorem guards_of_m1 (H : Cvx a b h c e k s t) (hs1 : 1 < s) (hk1 : k < 1) (hV : h * (1 + c + e) < k * (1 + a - b))
    (hm1 : (1 + c - k) * (1 - b) - e * (a - h) = 0) :
    h * (1 + c) ≤ k * a ∧ 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) := by
  have hg : 0 < 1 + c - k := by linarith [H.hc]
  have hm0 : (1 - b) * (1 + c - k) - (a - h) * e = 0 := by linarith
  constructor
  · by_contra g1
    push Not at g1
    have : 0 < k * ((1 - b) * (1 + c - k) - (a - h) * e) := by
      nlinarith [mul_pos hg (sub_pos.2 hV), mul_pos (by linarith [H.he] : 0 < e + (1 + c - k)) (sub_pos.2 g1), H.hk]
    rw [hm0] at this; linarith
  · by_contra g2
    push Not at g2
    have : 0 < s * ((1 - b) * (1 + c - k) - (a - h) * e) := by
      nlinarith [mul_pos hg H.x0F8]
    rw [hm0] at this; linarith

set_option maxHeartbeats 1600000 in
/-- **`m1q0_false`**: `q = 0`, `m1 = 0`, off `tc = se`, on the main side: impossible. -/
theorem m1q0_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hq : -N.a0 * (1 - N.h2) = -N.a2 * (1 - N.h0))
    (hm1 : (1 - N.b0) * (1 + -N.a2 - N.h2) = (-N.a0 - N.h0) * -N.b2)
    (hs : 1 < N.s) (hhk : N.h0 < N.h2) (hk1 : N.h2 < 1)
    (htcse : N.t * -N.a2 ≠ N.s * -N.b2)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N) : False := by
  have hqle : -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) := hq.le
  set a := -N.a0 with hadef
  set b := N.b0 with hbdef
  set h := N.h0 with hhdef
  set c := -N.a2 with hcdef
  set e := -N.b2 with hedef
  set k := N.h2 with hkdef
  set s := N.s with hsdef
  set t := N.t with htdef
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hha : h < a := hA.ha hqle hhk
  have hHM : k * b + h * e < a * e + b * c := by
    have := hMH hs.le hqle hhk; linarith [mul_comm b k]
  have hW := hGA hs.le hqle hhk
  have hs1 := sub_pos.2 hs
  have hck : k < c := by
    rcases hW.hga with h' | h'
    · have j : 0 < t * (c - k) := by linarith [mul_pos hs1 H.he]
      linarith [pos_of_mul_pos_right j H.ht.le]
    · linarith [mul_pos hs1 H.hk]
  have hg : 0 < 1 + c - k := by linarith
  have hh1 : h < 1 := by linarith
  have hJ : a * (k - 1) < h * c := by
    have : 0 < c * (1 - h) := mul_pos H.hc (by linarith)
    nlinarith
  have hal : 0 < h * c + a * (1 - k) := by
    have : 0 < c * (1 - h) := mul_pos H.hc (by linarith)
    nlinarith [mul_pos H.hh H.hc]
  have hV : h * (1 + c + e) < k * (1 + a - b) := by
    have := hD.hV; unfold NF29.V at this; linarith
  have hm1' : (1 + c - k) * (1 - b) - e * (a - h) = 0 := by linarith
  obtain ⟨h4', hu⟩ := guards_of_m1 H hs hk1 hV hm1'
  have hM' : b * k + h * e < a * e + b * c := by linarith [mul_comm b k]
  have hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
    by_contra hc'
    push Not at hc'
    exact ordLe_q0 N hN hD.hOB hD.ha2 hD.hb0 LtN H hJ hha hM' hs.le hhk hm1 hc'
  have hLpos : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    nlinarith [mul_pos H.hs (sub_pos.2 hhk)]
  have hG : GuardT a b h c e k s t := ⟨hs, ht, hg, hhk, hha, hHM, hck.le, h4', hal, hu⟩
  have hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
    have hbe : 0 < b * (1 - k) + e * (1 - h) := add_pos (mul_pos H.hb (by linarith)) (mul_pos H.he (by linarith))
    have : a * (1 - k) - c * (1 - h) = 0 := by linarith
    rw [this]; nlinarith [mul_pos H.hs hbe]
  have hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫ := yP_pos_q0 N hN hD.hOB hD.ha2 hD.hb0 LtN H hG hLpos
  -- D.Q ≥ 0 (row (1))
  have hDQ : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫ := by
    by_contra hlt'; push Not at hlt'
    have hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e) :=
      add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)))
    exact Transport.endgame N hN hD.hOB hD.ha2 hD.hb0
      LtN H hNn ht hg hhk hLpos hlt' (Or.inr ⟨htcse, hF8⟩)
  -- P-exchange: E.P ≥ 0 and (O - A).P ≥ 0 (copied from `coreRows_of`)
  have hw_eq : ⟪x 3 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫ = ⟪x 5 - x 1, x 3 - x 4⟫ := by
    rw [real_inner_comm (x 3 - x 4) (x 5 - x 1), ← inner_sub_left]; congr 1; abel
  have hPex : 0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫ ∧ 0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫ := by
    have h1' : N.h0 < -N.a0 := by linarith [LtN.ha, LtN.hh]
    have h2' : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0 := by
      have : N.h2 * N.b0 - N.h0 * N.b2 - (N.a0 * N.b2 - N.a2 * N.b0) = (k * b + h * e) - (a * e + b * c) := by
        rw [show N.a0 = -a by linarith [LtN.ha], show N.b0 = b by exact LtN.hb.symm,
            show N.h0 = h by exact LtN.hh.symm, show N.a2 = -c by linarith [LtN.hc],
            show N.b2 = -e by linarith [LtN.he], show N.h2 = k by exact LtN.hk.symm]
        ring
      linarith
    rcases PRows.exchange2 N hN hD.hOB h1' h2' with ⟨hcp, h05, h02⟩ | ⟨-, h20, h50⟩
    · exfalso
      set wY := ⟪x 5 - x 1, x 3 - x 4⟫ with hwY
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hd : ⟪x 5 - x 6, x 3 - x 4⟫ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY := by
        rw [hC_eq, inner_add_left, real_inner_smul_left (r := -s), real_inner_smul_left (r := 1 - t)]
      have h2_ineq : s * ⟪x 4 - x 1, x 3 - x 4⟫ ≤ (1 - t) * wY := by linarith
      have hK_eq : (k - h) • (x 0 - x 5) + h • (x 0 - x 2) =
          (-(k * a - h * c)) • (x 4 - x 1) + (k * b + h * e - k + h) • (x 5 - x 1) := by
        rw [LtN.ha, LtN.hb, LtN.hh, LtN.hc, LtN.he, LtN.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
        simp only [nfP]; module
      have hd2 : (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + h * ⟪x 0 - x 2, x 3 - x 4⟫ =
          -(k * a - h * c) * ⟪x 4 - x 1, x 3 - x 4⟫ + (k * b + h * e - k + h) * wY := by
        rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hK_eq, inner_add_left,
          real_inner_smul_left, real_inner_smul_left]
      have hlhs : (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + h * ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0 := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hhk).le h05,
                  mul_nonpos_of_nonneg_of_nonpos H.hh.le h02]
      have hKx : (k * b + h * e - k + h) * wY ≤ (k * a - h * c) * ⟪x 4 - x 1, x 3 - x 4⟫ := by linarith
      have hc1 : s * (k * b + h * e - k + h) * wY ≤ (k * a - h * c) * (s * ⟪x 4 - x 1, x 3 - x 4⟫) := by
        have := mul_le_mul_of_nonneg_left hKx H.hs.le; linarith
      have hc2 : (k * a - h * c) * (s * ⟪x 4 - x 1, x 3 - x 4⟫) ≤ (1 - t) * (k * a - h * c) * wY := by
        have := mul_le_mul_of_nonneg_left h2_ineq H.x0F4.le; linarith
      have hc3 : s * (k * b + h * e - k + h) ≤ (1 - t) * (k * a - h * c) :=
        le_of_mul_le_mul_right (by linarith) hYP
      linarith
    · constructor
      · rw [← neg_sub (x 0) (x 5), inner_neg_left] at h50; linarith
      · rw [← neg_sub (x 0) (x 2), inner_neg_left] at h20; linarith
  -- rowsT at m1 = 0: T = g (x0 - x5), hence O.E ≤ 0 and Y.E < 0
  have h0_eq : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by
    rw [LtN.ha, LtN.hb, LtN.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have h2_eq : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by
    rw [LtN.hc, LtN.he, LtN.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have hE5 : x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) := by abel
  have hP4 : x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) := by abel
  have hTE : TT x a h c e k = (1 + c - k) • (x 0 - x 5) := by
    have : TT x a h c e k = (1 + c - k) • (x 0 - x 5) + ((1 + c - k) * (1 - b) - e * (a - h)) • (x 5 - x 1) := by
      unfold TT; rw [hE5, h0_eq]; module
    rw [this, hm1', zero_smul, add_zero]
  have hOT := (Transport.rowsT N hN hD.ha2 hD.hb0 LtN H hG (by linarith)).1
  rw [hTE, real_inner_smul_right] at hOT
  have hOE : ⟪x 0 - x 1, x 0 - x 5⟫ ≤ 0 := by
    by_contra hc'; push Not at hc'; linarith [mul_pos hg hc']
  have hEE : 0 < ⟪x 0 - x 5, x 0 - x 5⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hYE : ⟪x 5 - x 1, x 0 - x 5⟫ < 0 := by
    have : ⟪x 5 - x 1, x 0 - x 5⟫ = ⟪x 0 - x 1, x 0 - x 5⟫ - ⟪x 0 - x 5, x 0 - x 5⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  -- row (aX - bY).E ≥ 0 at m1 = 0
  have hg4 : h * e ≤ k * (1 - b) := by
    have e1 : (1 + c - k) * (k * (1 - b) - h * e) =
        k * ((1 + c - k) * (1 - b) - e * (a - h)) + e * (k * a - h * c - h) := by ring
    have : 0 ≤ (1 + c - k) * (k * (1 - b) - h * e) := by
      rw [e1, hm1', mul_zero, zero_add]; exact mul_nonneg H.he.le (by linarith)
    by_contra hc'; push Not at hc'
    nlinarith [mul_pos hg (by linarith : 0 < h * e - k * (1 - b))]
  have hrowE : 0 ≤ a * ⟪x 4 - x 1, x 0 - x 5⟫ - b * ⟪x 5 - x 1, x 0 - x 5⟫ := by
    rcases rowE_tie N hN LtN H hha hg (by linarith) H.ht hg4 hm1'.ge hYE with hXE | ⟨hOE', hZE⟩
    · have h1' := mul_nonneg H.ha.le hXE
      have h2' := mul_pos H.hb (neg_pos.2 hYE)
      linarith
    · have hv : a • (x 4 - x 1) - b • (x 5 - x 1) = h • (x 3 - x 0) - (1 - h) • (x 0 - x 1) := by
        have h30 : x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) := by abel
        rw [h30, h0_eq]; module
      have hd' : a * ⟪x 4 - x 1, x 0 - x 5⟫ - b * ⟪x 5 - x 1, x 0 - x 5⟫ =
          h * ⟪x 3 - x 0, x 0 - x 5⟫ - (1 - h) * ⟪x 0 - x 1, x 0 - x 5⟫ := by
        rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_sub_left, hv, inner_sub_left,
          real_inner_smul_left, real_inner_smul_left]
      rw [hd']
      have h1' := mul_nonneg H.hh.le hZE
      have h2' := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - h) hOE'
      linarith
  -- the frame G = g X + e Y, P = x3 - x4, Y = x5 - x1
  set G := (1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) with hGdef
  have v1 : (1 + c - k) • (x 0 - x 5) = ((1 + c - k) * h) • (x 3 - x 4) - (a - h) • G := by
    have : (1 + c - k) • (x 0 - x 5) = ((1 + c - k) * h) • (x 3 - x 4) - (a - h) • G -
        ((1 + c - k) * (1 - b) - e * (a - h)) • (x 5 - x 1) := by
      rw [hGdef, hE5, h0_eq, hP4]; module
    rw [this, hm1', zero_smul, sub_zero]
  have v2 : (1 + c - k) • (x 4 - x 1) = G - e • (x 5 - x 1) := by rw [hGdef]; abel
  have v3 : x 2 - x 3 = -((1 - k) • (x 3 - x 4)) - G := by
    have : x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) := by abel
    rw [this, h2_eq, hGdef, hP4]; module
  have v4 : (1 + c - k) • QQ x h k = (-(k * a - h * c)) • G +
      ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) • (x 5 - x 1) := by
    unfold QQ; rw [hGdef, h0_eq, h2_eq]; module
  have v5 : (1 + c - k) • (x 0 - x 2) = (c - a + h - k) • (G - e • (x 5 - x 1)) +
      ((1 + c - k) * (b + e)) • (x 5 - x 1) + ((1 + c - k) * (h - k)) • (x 3 - x 4) := by
    have : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
    rw [this, h0_eq, h2_eq, hGdef, hP4]; module
  set P := x 3 - x 4 with hPdef
  set Yv := x 5 - x 1 with hYdef
  have c1 : ⟪x 3 - x 4, G⟫ = ⟪G, x 3 - x 4⟫ := real_inner_comm _ _
  have c2 : ⟪x 5 - x 1, G⟫ = ⟪G, x 5 - x 1⟫ := real_inner_comm _ _
  have c3 : ⟪x 5 - x 1, x 3 - x 4⟫ = ⟪x 3 - x 4, x 5 - x 1⟫ := real_inner_comm _ _
  -- the five rows in the frame
  have FD : (1 + c - k) * h * ⟪x 3 - x 4, x 5 - x 1⟫ - (a - h) * ⟪G, x 5 - x 1⟫ ≤ 0 := by
    have r : ⟪x 5 - x 1, (1 + c - k) • (x 0 - x 5)⟫ ≤ 0 := by
      rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos hg.le hYE.le
    rw [v1] at r
    simp only [inner_sub_right, real_inner_smul_right] at r
    rw [c2, c3] at r; linarith
  have F3 : 0 ≤ (1 + c - k) * h * ⟪x 3 - x 4, x 3 - x 4⟫ - (a - h) * ⟪G, x 3 - x 4⟫ := by
    have r : 0 ≤ ⟪(1 + c - k) • (x 0 - x 5), x 3 - x 4⟫ := by
      rw [real_inner_smul_left]; exact mul_nonneg hg.le hPex.1
    rw [v1] at r
    simp only [inner_sub_left, real_inner_smul_left] at r
    linarith
  have F4 : 0 ≤ (c - a + h - k) * (⟪G, x 3 - x 4⟫ - e * ⟪x 3 - x 4, x 5 - x 1⟫) +
      (1 + c - k) * (b + e) * ⟪x 3 - x 4, x 5 - x 1⟫ + (1 + c - k) * (h - k) * ⟪x 3 - x 4, x 3 - x 4⟫ := by
    have r : 0 ≤ ⟪(1 + c - k) • (x 0 - x 2), x 3 - x 4⟫ := by
      rw [real_inner_smul_left]; exact mul_nonneg hg.le hPex.2
    rw [v5] at r
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at r
    rw [c3] at r; linarith
  have F5 : 0 ≤ (1 - k) * (k * a - h * c) * ⟪G, x 3 - x 4⟫ + (k * a - h * c) * ⟪G, G⟫ -
      (1 - k) * ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * ⟪x 3 - x 4, x 5 - x 1⟫ -
      ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * ⟪G, x 5 - x 1⟫ := by
    have r : 0 ≤ ⟪x 2 - x 3, (1 + c - k) • QQ x h k⟫ := by
      rw [real_inner_smul_right]; exact mul_nonneg hg.le hDQ
    rw [v4, v3] at r
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right] at r
    rw [c1] at r; linarith only [r]
  have F1 : 0 ≤ a * ((1 + c - k) * h * ⟪G, x 3 - x 4⟫ - (a - h) * ⟪G, G⟫ -
      e * ((1 + c - k) * h * ⟪x 3 - x 4, x 5 - x 1⟫ - (a - h) * ⟪G, x 5 - x 1⟫)) -
      b * (1 + c - k) * ((1 + c - k) * h * ⟪x 3 - x 4, x 5 - x 1⟫ - (a - h) * ⟪G, x 5 - x 1⟫) := by
    have r : 0 ≤ a * ⟪(1 + c - k) • (x 4 - x 1), (1 + c - k) • (x 0 - x 5)⟫ -
        b * (1 + c - k) * ⟪Yv, (1 + c - k) • (x 0 - x 5)⟫ := by
      simp only [real_inner_smul_left, real_inner_smul_right]
      linarith only [mul_nonneg (mul_self_nonneg (1 + c - k)) hrowE]
    rw [v1, v2] at r
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at r
    rw [c2, c3] at r
    simp only [← hPdef, ← hYdef] at r ⊢
    linarith only [r]
  have hW : 0 < ⟪x 3 - x 4, x 5 - x 1⟫ := by rw [← c3]; exact hYP
  exact tie_alg H.ha hha H.hh H.he H.hc hk1 hhk hg H.x0F4 hm1' hW F1 FD F3 F4 F5


end Minimality.H29.M1Q0
