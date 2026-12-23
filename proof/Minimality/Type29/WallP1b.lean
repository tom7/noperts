module

public import MathlibSubset
public import Minimality.Type29.Chamber
public import Minimality.Type29.Far
public import Minimality.Type29.P1Alg
public import Minimality.Type29.P1Ord0
public import Minimality.Type29.P1PerpV0
public import Minimality.Type29.P1Row12
public import Minimality.Type29.Tie356
public import Minimality.Type29.WallA185

/-!
# Type 29, piece P1 (`q = 0`) closed by Astra A205 section 3

`openP1_full`: on `q = a (1 - k) - c (1 - h) = 0` the chamber (1) of A205 holds (section 1a), the exchange
row `DQ ≥ 0` holds (`EndgameTie.dq_nonneg`), hence `m1 > 0` (A205 2c), and the rows (12) (`row12_0`),
(13) (`Far.row_D`), (14) (`perpV0`), `(O - A) P ≥ 0` (`caseB0_rows`) contradict (`alg3c`).
Replaces `WallP1.openP1_of` (no case split on `t c = s e`, `m1 = 0`, `RegionP1A/B`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts
open Minimality.H29.Edge34 Minimality.H29.Transport

namespace Minimality.H29.P1A205

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- A205 section 3c in the frame `X = x4 - x1`, `Y = x5 - x1`, `P = x3 - x4`. -/
private theorem alg3c (X Y P : ℝ³)
    (hq0 : a * (1 - k) = c * (1 - h)) (hh : 0 < h) (hhk : h < k) (hk1 : k < 1) (hha : h < a)
    (he : 0 ≤ e) (hck : k < c)
    (r13 : ⟪k • P - (1 + c - k) • X - e • Y, -(1 - k) • P - (1 + c - k) • X - e • Y⟫ ≤ 0)
    (rOA : 0 ≤ ⟪(h - k) • P + (h - a - k + c) • X + (b + e) • Y, P⟫)
    (rDQ : 0 ≤ ⟪-(1 - k) • P - (1 + c - k) • X - e • Y, -(k * a - h * c) • X + (k * b + h * e) • Y⟫)
    (r14 : a * ⟪P + X, Y⟫ ≤ b * ⟪Y, Y⟫)
    (r12 : ⟪(h - 1) • P + (h - a - 1) • X + b • Y, Y⟫ ≤ 0)
    (rYT : ⟪Y, (h * (1 + c - k)) • P - (a - h) • ((1 + c - k) • X + e • Y)⟫ ≤ 0)
    (hYP : 0 < ⟪Y, P⟫) (hDY : ⟪-(1 - k) • P - (1 + c - k) • X - e • Y, Y⟫ < 0) (hYY : 0 < ⟪Y, Y⟫) : False := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right] at r13 rOA rDQ r14 r12 rYT hDY
  rw [real_inner_comm X Y, real_inner_comm X P, real_inner_comm Y P] at *
  exact alg3c_core (xx := ⟪X, X⟫) (xy := ⟪X, Y⟫) (xp := ⟪X, P⟫) (yy := ⟪Y, Y⟫) (yp := ⟪Y, P⟫) (pp := ⟪P, P⟫)
    hq0 hh hhk hk1 hha he hck (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hYY

/-! ### The frame `X = x4 - x1`, `Y = x5 - x1`, `P = x3 - x4` -/

private theorem fr24 (N : NF29 x) (L : Lt N a b h c e k s t) :
    x 2 - x 4 = k • (x 3 - x 4) - (1 + c - k) • (x 4 - x 1) - e • (x 5 - x 1) := by
  rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module

private theorem fr23 (N : NF29 x) (L : Lt N a b h c e k s t) :
    x 2 - x 3 = -(1 - k) • (x 3 - x 4) - (1 + c - k) • (x 4 - x 1) - e • (x 5 - x 1) := by
  rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module

private theorem fr02 (N : NF29 x) (L : Lt N a b h c e k s t) :
    x 0 - x 2 = (h - k) • (x 3 - x 4) + (h - a - k + c) • (x 4 - x 1) + (b + e) • (x 5 - x 1) := by
  rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module

private theorem fr03 (N : NF29 x) (L : Lt N a b h c e k s t) :
    x 0 - x 3 = (h - 1) • (x 3 - x 4) + (h - a - 1) • (x 4 - x 1) + b • (x 5 - x 1) := by
  rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module

private theorem fr05 (N : NF29 x) (L : Lt N a b h c e k s t) :
    x 0 - x 5 = h • (x 3 - x 4) + (h - a) • (x 4 - x 1) + (b - 1) • (x 5 - x 1) := by
  rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module

private theorem fr46 (N : NF29 x) (L : Lt N a b h c e k s t) :
    x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by
  rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module

private theorem fr56 (N : NF29 x) (L : Lt N a b h c e k s t) :
    x 5 - x 6 = -s • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
  rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module

private theorem frQ (N : NF29 x) (L : Lt N a b h c e k s t) :
    QQ x h k = -(k * a - h * c) • (x 4 - x 1) + (k * b + h * e) • (x 5 - x 1) := by
  rw [QQ_eq N L]; module

private theorem frT (x : Fin 7 → ℝ³) :
    TT x a h c e k = (h * (1 + c - k)) • (x 3 - x 4) - (a - h) • ((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1)) := by
  unfold TT
  rw [show x 3 - x 1 = (x 3 - x 4) + (x 4 - x 1) by abel]; module

/-- **Row (13)** (A205 3b): `(A - X) D ≤ 0`, via `Far.row_D`. -/
private theorem row13_0 (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hg : 0 < 1 + c - k) (hJ : a * (k - 1) - h * c < 0) (hk1 : k < 1) (hs1 : 1 < s)
    (hKh : h ≤ k * a - h * c) (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hDQ : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫) (hDY : ⟪x 2 - x 3, x 5 - x 1⟫ < 0) :
    ⟪x 2 - x 4, x 2 - x 3⟫ ≤ 0 := by
  by_contra h24
  push Not at h24
  have hK := H.x0F4
  have hHk : k * b + h * e < k := by
    have : (1 + c - k) * (k - (k * b + h * e)) = k * ((1 + c - k) * (1 - b) - e * (a - h)) + e * ((k * a - h * c) - h) := by ring
    have h1 : 0 < (1 + c - k) * (k - (k * b + h * e)) := by rw [this]; exact add_pos_of_pos_of_nonneg (mul_pos H.hk hm1) (mul_nonneg H.he.le (sub_nonneg.2 hKh))
    have := pos_of_mul_pos_right h1 hg.le
    linarith
  have eQ : ⟪x 2 - x 3, QQ x h k⟫ = -(k * a - h * c) * ⟪x 4 - x 1, x 2 - x 3⟫ + (k * b + h * e) * ⟪x 5 - x 1, x 2 - x 3⟫ := by
    rw [frQ N L, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 4 - x 1),
      real_inner_comm (x 5 - x 1)]
  have e24 : ⟪x 2 - x 4, x 2 - x 3⟫ = k * ⟪x 3 - x 4, x 2 - x 3⟫ - (1 + c - k) * ⟪x 4 - x 1, x 2 - x 3⟫ -
      e * ⟪x 5 - x 1, x 2 - x 3⟫ := by
    rw [fr24 N L, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have e46 : ⟪x 4 - x 6, x 2 - x 3⟫ = (1 - s) * ⟪x 4 - x 1, x 2 - x 3⟫ - t * ⟪x 5 - x 1, x 2 - x 3⟫ := by
    rw [fr46 N L, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have e56 : ⟪x 5 - x 6, x 2 - x 3⟫ = -s * ⟪x 4 - x 1, x 2 - x 3⟫ + (1 - t) * ⟪x 5 - x 1, x 2 - x 3⟫ := by
    rw [fr56 N L, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e05 : ⟪x 0 - x 5, x 2 - x 3⟫ = h * ⟪x 3 - x 4, x 2 - x 3⟫ + (h - a) * ⟪x 4 - x 1, x 2 - x 3⟫ +
      (b - 1) * ⟪x 5 - x 1, x 2 - x 3⟫ := by
    rw [fr05 N L, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have hDY' : ⟪x 5 - x 1, x 2 - x 3⟫ < 0 := by rw [real_inner_comm]; exact hDY
  generalize ⟪x 4 - x 1, x 2 - x 3⟫ = dX at *
  generalize ⟪x 5 - x 1, x 2 - x 3⟫ = dY at *
  generalize ⟪x 3 - x 4, x 2 - x 3⟫ = dP at *
  have hH := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hKX : (k * a - h * c) * dX ≤ (k * b + h * e) * dY := by linarith
  have hdX : dX < 0 := by
    by_contra h0
    push Not at h0
    linarith only [mul_nonneg hK.le h0, mul_pos hH (neg_pos.2 hDY'), hDQ, eQ, hK, h0, hH, hDY']
  have hBD : 0 < ⟪x 4 - x 6, x 2 - x 3⟫ := by
    rw [e46]; linarith only [mul_pos (by linarith : (0:ℝ) < s - 1) (neg_pos.2 hdX), mul_pos H.ht (neg_pos.2 hDY'), hs1, hdX, hDY']
  have hCD : 0 < ⟪x 5 - x 6, x 2 - x 3⟫ := by
    rw [e56]
    refine pos_of_mul_pos_right (a := k * a - h * c) ?_ hK.le
    linarith only [mul_le_mul_of_nonneg_left hKX H.hs.le, mul_pos hL (neg_pos.2 hDY'), hKX, hL,
      hDY']
  have hED : 0 < ⟪x 0 - x 5, x 2 - x 3⟫ := by
    rw [e05]
    refine pos_of_mul_pos_right (a := k) ?_ H.hk.le
    have e1 : k * (h * dP + (h - a) * dX + (b - 1) * dY) =
        h * (k * dP - (1 + c - k) * dX - e * dY) - ((k * a - h * c) - h) * dX + ((k * b + h * e) - k) * dY := by ring
    rw [e1]
    nlinarith only [mul_pos H.hh h24, mul_nonneg (sub_nonneg.2 hKh) (neg_pos.2 hdX).le,
      mul_pos (sub_pos.2 hHk) (neg_pos.2 hDY'), h24, hKh, hdX, hHk, hDY', e24, hK]
  have := Far.row_D N hN L hg hJ hk1 hBD hCD hED
  linarith

/-- **Piece P1 closed** (`q = 0`), A205 section 3.  Root walls: `WallsN`, `WallMHN`, `WallHAN`, `WallHKCN` (as in
`openP1_of`), `WallGAN` (`c > k`, `h s ≤ a`), `P356N` (`K ≥ h`, `u ≥ 0`), `¬ StageGCells` (the cell III of the
strict order). -/
theorem openP1_full (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hq : -N.a0 * (1 - N.h2) = -N.a2 * (1 - N.h0))
    (hWs : Chamber.WallsN N) (hWM : ChamberMH.WallMHN N) (hWA : ChamberHA.WallHAN N) (hHKC : WallA185.WallHKCN N)
    (hWG : ChamberGA.WallGAN N) (hP : Planes.P356N N) (hC : ¬ StageGCells N) : False := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have H := cvx_of N hD.ha2 hD.hb0
  have ER := edgeTieResid N hN hD
  have hqle : -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) := hq.le
  have hhk : N.h0 < N.h2 := by
    by_contra hk
    push Not at hk
    rcases ER.h20 hk with ⟨hg, -⟩ | hh
    · unfold g5 at hg; linarith
    · exact hHKC hh
  have hha : N.h0 < -N.a0 := hWA.ha hqle hhk
  have hMM : N.b0 * N.h2 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    by_cases hs1 : N.s < 1
    · exact hWA.hM hs1 hqle hhk
    · exact hWM (le_of_not_gt hs1) hqle hhk
  have hJ0 : -N.a0 * (N.h2 - 1) ≤ N.h0 * -N.a2 := by linarith [hq, hD.ha2]
  have hs : 1 < N.s := hWs.hs hha hMM (by linarith only [hJ0]) hqle
  have hh1 := Minimality.SlabH0.h0_le_one N hN hD
  have hk1 : N.h2 < 1 := by
    have hq' := hq
    rcases hh1.lt_or_eq with hlt | heq
    · have h1 : 0 < -N.a2 * (1 - N.h0) := mul_pos H.hc (sub_pos.2 hlt)
      by_contra hk
      push Not at hk
      linarith only [mul_nonneg H.ha.le (sub_nonneg.2 hk), hq, h1, hk]
    · rw [heq] at hhk
      rw [heq, sub_self, mul_zero] at hq'
      nlinarith [mul_pos H.ha (sub_pos.2 hhk)]
  have hV : N.h0 * (1 + -N.a2 + -N.b2) < N.h2 * (1 + -N.a0 - N.b0) := by
    have := hD.hV
    unfold NF29.V at this
    linarith
  -- K ≥ h (A205 1a; the tie branch of `WallH4U.wallH4U_of`, which uses no strict q)
  have h4 : N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 := by
    by_cases hb : N.b0 < 1
    · have hE : ¬ Minimality.EdgeTie.LiveE24a2 N := (Minimality.EdgeStrata.no_edge_cell_live_of_nopert N hN hD).2.2.2.2.1
      have hE' : -N.a0 * N.h2 < N.h0 * (1 + -N.a2) → 0 < (1 - N.b0 - N.h0) * (1 + -N.a2) + -N.a0 * (N.h2 - -N.b2) →
          (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≤ N.s * N.h2 := by
        intro h4 hn
        by_contra hc
        push Not at hc
        refine hE ⟨?_, ?_, ?_⟩
        · rw [Minimality.EdgeTie.facing_eq, slk_015, slk_015]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
        · rw [Minimality.EdgeTie.facing_eq, slk_035, slk_035]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
        · rw [Minimality.EdgeTie.facing_eq, slk_356, slk_356]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) (by simp; linarith)
      rcases WallH4.h4_or_tie H.ha H.hh hb hha H.hst (by linarith) hE' (fun h => hP hs (by rw [← mul_assoc]; exact h)) with h | h
      · linarith
      · have := Tie356.tie356_h4_le N (fun h => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj h)) hD.hOB L
          H.hb H.hh H.hc H.he H.hk (by linarith only [H.x2F7, H.ht, H.he, hs, hq, hJ0, hk1]) hha hs H.ht ht (by linarith only [H.x2F7, hq, hJ0, hk1])
          (by linarith [H.x0F8]) h
        linarith
    · push Not at hb
      nlinarith only [H.hh, H.he, H.hk, hhk, hV, hb, hk1]
  have hu := WallU.u_of_h4 hha H.hst (by linarith [h4]) (fun h => hP hs (by rw [← mul_assoc]; exact h))
  have hGA := hWG hs.le hqle hhk
  -- the cell III of the strict order
  have h7 : 0 ≤ (N.s - 1) * (N.h2 * N.b0 + N.h0 * -N.b2 - N.h2 + N.h0) + N.t * (N.h2 * -N.a0 - N.h0 * -N.a2) := by
    by_contra h7
    push Not at h7
    obtain ⟨hk, hc⟩ := WallOrd.cellIII_of H hs.le (by linarith)
    have hc0 := H.hc
    have hg : 0 < gH N := by unfold gH; linarith
    refine hC (Or.inr (Or.inr (Or.inl ⟨?_, hg, hk, ?_⟩)))
    · unfold M2A; exact add_pos (mul_pos (sub_pos.2 ht) hg) (mul_pos H.hs H.he)
    · unfold gH; linarith
  set a := -N.a0 with ha_def
  set b := N.b0 with hb_def
  set h := N.h0 with hh_def
  set c := -N.a2 with hc_def
  set e := -N.b2 with he_def
  set k := N.h2 with hk_def
  set s := N.s with hs_def
  set t := N.t with ht_def
  have hq0 : a * (1 - k) = c * (1 - h) := hq
  have hF4 : k * b + h * e - k + h < k * a - h * c := by linarith
  have hHM : k * b + h * e < a * e + b * c := by linarith [mul_comm b k]
  have hck : k < c := by
    rcases hGA.hga with h1 | h1
    · by_contra hkc
      push Not at hkc
      linarith only [mul_nonneg H.ht.le (sub_nonneg.2 hkc), mul_pos (sub_pos.2 hs) H.he, h1, hkc,
        hs]
    · linarith only [mul_pos H.hk (sub_pos.2 hs), h1, hs]
  have hg : 0 < 1 + c - k := by linarith
  have hal : 0 < h * c + a * (1 - k) := by linarith only [H.hc, hq]
  have G : GuardT a b h c e k s t := ⟨hs, ht, hg, hhk, hha, hHM, hck.le, h4, hal, hu⟩
  have hord := ordS0 N hN hD.hOB hD.ha2 hD.hb0 L H hs hq0 hk1 hhk hha hF4 /- ht -/ hHM (by linarith)
  have hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by linarith only [mul_pos H.hs (sub_pos.2 hhk), hord, hhk]
  have hF0 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
    rw [hq0, sub_self, mul_zero, sub_zero]
    exact mul_pos H.hs (add_pos (mul_pos H.hb (by linarith)) (mul_pos H.he (by linarith)))
  have hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e) :=
    add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)))
  have hDQ := EndgameTie.dq_nonneg N hN hD.hOB hD.ha2 hD.hb0 L H hNn ht hg hhk hL hF0
  -- m1 > 0 (A205 2c)
  have hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h) := by
    by_contra hm
    push Not at hm
    obtain ⟨h0T, hXT, hPT⟩ := rowsT N hN hD.ha2 hD.hb0 L H G (by linarith)
    have hqP := qP_pos N hN hD.hOB L H G hL hPT
    have := below N L G hqP (qT_of N L H G h0T hXT hPT)
    linarith
  have hCP := WallGN.CP_nonpos N hN hD.hOB L H hs hhk hha hHM hord
  obtain ⟨hAC, -⟩ := rowsC N hN hD.ha2 hD.hb0 L H ht hg hL hF0
  have hUC := WallGN.UC_neg N hN hD.hOB hD.hZ L H ht hg hL hF0 hCP hAC
  have hGpos := WallGN.G_pos N L H ht hck.le hD.hOB.2.2 hUC hCP hAC
  have hJ' : a * (k - 1) - h * c < 0 := by linarith only [H.hc, hal]
  obtain ⟨hYP, hCY, hDY, hUY, hUB, hahs⟩ :=
    wallGN_signs0 N hN hD.hOB hD.ha2 hD.hb0 L H G hL (by linarith) hJ' hUC hGA.has
  obtain ⟨-, hYT, hPT⟩ := rowsT' N hN hD.ha2 hD.hb0 L H G (by linarith)
  have hQP := qP_pos N hN hD.hOB L H G hL hPT
  have hKh : h ≤ k * a - h * c := by linarith
  have hg4 : h * e < k * (1 - b) := by
    have : (1 + c - k) * (k * (1 - b) - h * e) = k * ((1 + c - k) * (1 - b) - e * (a - h)) + e * ((k * a - h * c) - h) := by ring
    have h1 : 0 < (1 + c - k) * (k * (1 - b) - h * e) := by rw [this]; exact add_pos_of_pos_of_nonneg (mul_pos H.hk hm1) (mul_nonneg H.he.le (sub_nonneg.2 hKh))
    have := pos_of_mul_pos_right h1 hg.le
    linarith
  have r14 := (PerpV0.perpV0 N hN hD.hOB L H hs hh1 hhk hha hg hHM hord hDQ hm1 hg4 hGpos hJ' hahs hCP hYP hCY hUY hYT hQP).2.2.2
  have r12 := row12_0 N hN hD.hOB L H hs ht hhk hk1 hq0 hUY hUB hUC
  obtain ⟨-, h20, -⟩ := caseB0_rows N hN hD.hOB hD.ha2 hD.hb0 L H hs hq0 hk1 hhk hha hF4 hHM
  have r13 := row13_0 N hN L H hg hJ' hk1 hs hKh hm1 hL hDQ hDY
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  rw [fr24 N L, fr23 N L] at r13
  rw [← neg_sub (x 0) (x 2), inner_neg_left, fr02 N L] at h20
  rw [fr23 N L, frQ N L] at hDQ
  rw [show x 3 - x 1 = (x 3 - x 4) + (x 4 - x 1) by abel] at r14
  rw [fr03 N L] at r12
  rw [frT] at hYT
  rw [fr23 N L] at hDY
  exact alg3c (x 4 - x 1) (x 5 - x 1) (x 3 - x 4) hq0 H.hh hhk hk1 hha H.he.le hck r13 (by linarith) hDQ r14 r12 hYT
    hYP hDY hYY

end Minimality.H29.P1A205
