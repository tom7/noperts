module

public import Minimality.Type29BranchK1

/-!
# Type 29: Negative-branch scalar wall `W16K` for `k ≥ 1` (`A186` (16), `HT486d`)

On the main side off `tc = se` and `m1 = 0`, for `k ≥ 1`:
1. `BranchK1.wallBranchK1_of` gives `⟪X, Y⟫ < 0`.
2. `Far.row_R` gives `⟪F, F⟫ ≤ k * ⟪F, P⟫`, i.e. `g * n ≤ k * d`.
3. `Wall14N.rowW` at `-X` gives `A.X ≤ 0`, hence `k * d - (g - 1) * n ≤ f * (k - (g - 1) * r)`.
4. With `N = k / g`, `Δ = k - (g - 1) * N = k / g`, `μ + f ≤ d` (`CP ≤ 0`), and `r ≥ 1 / L` (`YT ≤ 0`),
   we conclude `Δ * (μ + f) ≤ f * Z0 / L`.

Packaged as the N-level wall `Wall16KN` / `wall16K_of` using only `Q59` / `Q58` antecedents.

No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.Wall16K

variable {x : Fin 7 → ℝ³}

/-- **`Wall16KN`**: on the main side off both ties, `k ≥ 1 → Δ * (μ + f) ≤ f * Z0 / L`
    with `Δ = k - (g - 1) * (k / g)`. -/
def Wall16KN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  1 ≤ N.h2 →
    let a := -N.a0; let h := N.h0
    let c := -N.a2; let e := -N.b2; let k := N.h2
    let s := N.s; let t := N.t
    let g := 1 + c - k
    let L := (a - h) / h
    let Z0 := (k * a - h * c) / h
    let f := e / g
    let mu := (1 - t) / s
    let Del := k - (g - 1) * (k / g)
    ¬ (f * Z0 / L < Del * (mu + f))

set_option maxHeartbeats 600000 in
/-- **`wall16K_of`**: proves `Wall16KN` from `Q58` antecedents. -/
theorem wall16K_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hM : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 →
      (-N.a0 - N.h0) * -N.b2 ≤ (1 - N.b0) * (1 + -N.a2 - N.h2))
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
        (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0 ∧
          N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (hSZS : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s) :
    Wall16KN N := by
  intro hs hq hJ htcse hm1ne hk1
  dsimp only
  intro hlt
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  set g := 1 + c - k
  set K := k * a - h * c
  set H' := k * b + h * e
  set m1 := g * (1 - b) - e * (a - h)
  set L := (a - h) / h
  set Z0 := K / h
  set f := e / g
  set mu := (1 - t) / s
  set Del := k - (g - 1) * (k / g)
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith) hhk
  have hHM : H' < a * e + b * c := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm b k]
  have hordS : (1 - t) * K < s * (H' - k + h) := by
    have := hOS hs.le hq hJ; linarith
  have hLpos : 0 < s * H' - (1 - t) * K := by
    nlinarith [mul_pos H.hs (sub_pos.2 hhk)]
  have hck : k ≤ c := hCK hs hq
  have hg : 0 < g := by linarith
  have h4' : h * (1 + c) ≤ k * a := hH4 hs hq hJ
  have hu : 0 ≤ (1 - t) * (a * g) + s * (e * (a - h) - h * g) := hU hs hq hJ
  have hal : 0 < h * c + a * (1 - k) := by linarith
  have hJ' : a * (k - 1) - h * c < 0 := by linarith
  have hG : GuardT a b h c e k s t := ⟨hs, ht, hg, hhk, hha, hHM, hck, h4', hal, hu⟩
  have hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
    have := Edge34.F8_aux H ht h1 hq; linarith
  have hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
    WallGN.CP_nonpos N hN hD.hOB LtN H hs hhk hha hHM hordS
  obtain ⟨hAC, -⟩ := Transport.rowsC N hN hD.ha2 hD.hb0 LtN H ht hg hLpos hF8
  have hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0 :=
    WallGN.UC_neg N hN hD.hOB hD.hZ LtN H ht hg hLpos hF8 hCP hAC
  have hhs : h * s ≤ a := (hGA hs.le (by linarith) hhk).has
  obtain ⟨hYP, _, hDY, _, _, _⟩ :=
    WallGN.wallGN_signs N hN hD.hOB hD.ha2 hD.hb0 LtN H hG hLpos hq hJ' hUC hhs
  have hm1_le := hM hs hq hJ htcse
  have hm1_pos : 0 < m1 := by
    rcases lt_or_eq_of_le hm1_le with hlt' | heq
    · linarith
    · exfalso; exact hm1ne (by linarith)
  have hKh : h < K := (hK2S hs hq hJ htcse hm1ne).1
  have hPT : 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
    have hm : g * (b - 1) + e * (a - h) < 0 := by linarith
    exact (Transport.rowsT' N hN hD.ha2 hD.hb0 LtN H hG hm).2.2
  have hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
    have hm : g * (b - 1) + e * (a - h) < 0 := by linarith
    exact (Transport.rowsT' N hN hD.ha2 hD.hb0 LtN H hG hm).2.1
  have hDQ : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫ := by
    by_contra hlt'; push Not at hlt'
    have hNn : 0 < t * K + (s - 1) * H' :=
      add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)))
    exact Transport.endgame N hN hD.hOB (by linarith [LtN.hc, H.hc]) (by linarith [LtN.hb, H.hb])
      LtN H hNn ht hg hhk hLpos hlt' (Or.inr ⟨htcse, hF8⟩)
  -- Step 1: X.Y < 0 from BranchK1!
  have hnu_neg : ⟪x 4 - x 1, x 5 - x 1⟫ < 0 :=
    BranchK1.wallBranchK1_of N hN hD ht hMH hA hGA hOS hCK hH4 hU hM hK2S hSZS hs hq hJ htcse hm1ne hk1
  -- Shorthands:
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  set nu := ⟪x 4 - x 1, x 5 - x 1⟫
  set vY := ⟪x 3 - x 1, x 5 - x 1⟫
  set wY := vY - nu
  have hYY : 0 < YY := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hw_eq : wY = ⟪x 5 - x 1, x 3 - x 4⟫ := by
    dsimp only [wY, vY, nu]
    rw [real_inner_comm (x 3 - x 4) (x 5 - x 1)]
    have hsub : x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) := by module
    calc ⟪x 3 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫
        = ⟪(x 3 - x 1) - (x 4 - x 1), x 5 - x 1⟫ := (inner_sub_left _ _ _).symm
      _ = ⟪x 3 - x 4, x 5 - x 1⟫ := by rw [← hsub]
  have hwY_pos : 0 < wY := by rw [hw_eq]; exact hYP
  set F := g • (x 4 - x 1) + e • (x 5 - x 1)
  set fY := g * nu + e * YY
  set sig := (a - h) * fY - h * g * wY
  have hsig_nn : 0 ≤ sig := by
    have hT_eq : TT x a h c e k = (h * g) • (x 3 - x 4) - (a - h) • F := by
      unfold TT; dsimp only [F, g]; module
    have hd : ⟪x 5 - x 1, TT x a h c e k⟫ = h * g * wY - (a - h) * fY := by
      calc ⟪x 5 - x 1, TT x a h c e k⟫
          = ⟪x 5 - x 1, (h * g) • (x 3 - x 4) - (a - h) • F⟫ := by rw [hT_eq]
        _ = h * g * wY - (a - h) * fY := by
            rw [inner_sub_right, real_inner_smul_right (r := h * g),
                real_inner_smul_right (r := a - h), ← hw_eq]
            have hFY : ⟪x 5 - x 1, F⟫ = fY := by
              dsimp only [F, fY, nu, YY]; rw [inner_add_right, real_inner_smul_right (r := g),
                real_inner_smul_right (r := e), real_inner_comm (x 4 - x 1) (x 5 - x 1)]
            rw [hFY]
    linarith
  -- Step 2: Far.row_R gives ⟪F, F⟫ ≤ k * ⟪F, P⟫ (i.e. g * n ≤ k * d):
  have hfar : ⟪F, F⟫ ≤ k * ⟪F, x 3 - x 4⟫ := by
    have hQ_eq : QQ x h k = (-K) • (x 4 - x 1) + H' • (x 5 - x 1) := by
      unfold QQ; dsimp only [K, H']; rw [LtN.ha, LtN.hb, LtN.hh, LtN.hc, LtN.he, LtN.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
      simp only [nfP]; module
    have hH_pos : 0 < H' := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
    have hDX : ⟪x 2 - x 3, x 4 - x 1⟫ < 0 := by
      have hd : ⟪x 2 - x 3, QQ x h k⟫ = -K * ⟪x 2 - x 3, x 4 - x 1⟫ + H' * ⟪x 2 - x 3, x 5 - x 1⟫ := by
        rw [hQ_eq, inner_add_right, real_inner_smul_right (r := -K), real_inner_smul_right (r := H')]
      exact neg_of_mul_neg_right (by linarith [mul_neg_of_pos_of_neg hH_pos hDY]) H.x0F4.le
    have hI_eq : -F = (x 2 - x 3) - (k - 1) • (x 3 - x 4) := by
      dsimp only [F, g]; rw [LtN.hc, LtN.he, LtN.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hBR : 0 < ⟪x 4 - x 6, -F⟫ := by
      have hB_eq : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by
        rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hDB : 0 < ⟪x 2 - x 3, x 4 - x 6⟫ := by
        rw [hB_eq, inner_sub_right, real_inner_smul_right (r := 1 - s), real_inner_smul_right (r := t)]
        linarith [mul_pos_of_neg_of_neg (by linarith : 1 - s < 0) hDX, mul_neg_of_pos_of_neg H.ht hDY]
      have hBP : ⟪x 4 - x 6, x 3 - x 4⟫ < 0 := by
        have hP_eq : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
        have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
        rw [hP_eq, inner_sub_right, real_inner_comm (x 3 - x 6) (x 4 - x 6)]; linarith [hD.hOB.1]
      rw [hI_eq, inner_sub_right, real_inner_smul_right (r := k - 1), real_inner_comm (x 2 - x 3) (x 4 - x 6)]
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ k - 1) hBP.le]
    have hCR : 0 < ⟪x 5 - x 6, -F⟫ := by
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hKC : K * ⟪x 2 - x 3, x 5 - x 6⟫ =
          s * ⟪x 2 - x 3, QQ x h k⟫ - (s * H' - (1 - t) * K) * ⟪x 2 - x 3, x 5 - x 1⟫ := by
        have hdQ : ⟪x 2 - x 3, QQ x h k⟫ = -K * ⟪x 2 - x 3, x 4 - x 1⟫ + H' * ⟪x 2 - x 3, x 5 - x 1⟫ := by
          rw [hQ_eq, inner_add_right, real_inner_smul_right (r := -K), real_inner_smul_right (r := H')]
        have hdC : ⟪x 2 - x 3, x 5 - x 6⟫ = -s * ⟪x 2 - x 3, x 4 - x 1⟫ + (1 - t) * ⟪x 2 - x 3, x 5 - x 1⟫ := by
          rw [hC_eq, inner_add_right, real_inner_smul_right (r := -s), real_inner_smul_right (r := 1 - t)]
        rw [hdQ, hdC]; ring
      have hDC : 0 < ⟪x 2 - x 3, x 5 - x 6⟫ :=
        pos_of_mul_pos_right (by rw [hKC]; linarith [mul_nonneg H.hs.le hDQ, mul_neg_of_pos_of_neg hLpos hDY]) H.x0F4.le
      rw [hI_eq, inner_sub_right, real_inner_smul_right (r := k - 1), real_inner_comm (x 2 - x 3) (x 5 - x 6)]
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ k - 1) hCP]
    have h24_le : ⟪x 2 - x 4, -F⟫ ≤ 0 := by
      by_contra h24; push Not at h24
      have hXP : 0 < ⟪x 4 - x 1, x 3 - x 4⟫ := by
        have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
          rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
        have hdC : ⟪x 5 - x 6, x 3 - x 4⟫ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY := by
          rw [hC_eq, inner_add_left, real_inner_smul_left (r := -s), real_inner_smul_left (r := 1 - t), ← hw_eq]
        exact pos_of_mul_pos_right (by linarith [mul_pos (sub_pos.2 ht) hwY_pos]) H.hs.le
      have hXI : ⟪x 4 - x 1, -F⟫ < 0 := by
        rw [hI_eq, inner_sub_right, real_inner_smul_right (r := k - 1), real_inner_comm (x 2 - x 3) (x 4 - x 1)]
        linarith [mul_nonneg (by linarith : 0 ≤ k - 1) hXP.le]
      have hYI : ⟪x 5 - x 1, -F⟫ < 0 := by
        rw [hI_eq, inner_sub_right, real_inner_smul_right (r := k - 1),
            real_inner_comm (x 2 - x 3) (x 5 - x 1), ← hw_eq]
        linarith [mul_nonneg (by linarith : 0 ≤ k - 1) hwY_pos.le]
      have hH_lt_k : H' < k := by
        have : g * (k - H') = k * m1 + e * (K - h) := by dsimp only [m1, H', K, g]; ring
        have : 0 < g * (k - H') := by linarith [mul_pos H.hk hm1_pos, mul_pos H.he (sub_pos.2 hKh)]
        linarith [pos_of_mul_pos_right this hg.le]
      have hkE : k * ⟪x 0 - x 5, -F⟫ =
          h * ⟪x 2 - x 4, -F⟫ - (K - h) * ⟪x 4 - x 1, -F⟫ + (H' - k) * ⟪x 5 - x 1, -F⟫ := by
        have hv : k • (x 0 - x 5) = h • (x 2 - x 4) - (K - h) • (x 4 - x 1) + (H' - k) • (x 5 - x 1) := by
          dsimp only [K, H']; rw [LtN.ha, LtN.hb, LtN.hh, LtN.hc, LtN.he, LtN.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
          simp only [nfP]; module
        calc k * ⟪x 0 - x 5, -F⟫ = ⟪k • (x 0 - x 5), -F⟫ := (real_inner_smul_left _ _ _).symm
          _ = ⟪h • (x 2 - x 4) - (K - h) • (x 4 - x 1) + (H' - k) • (x 5 - x 1), -F⟫ := by rw [hv]
          _ = h * ⟪x 2 - x 4, -F⟫ - (K - h) * ⟪x 4 - x 1, -F⟫ + (H' - k) * ⟪x 5 - x 1, -F⟫ := by
              rw [inner_add_left, inner_sub_left, real_inner_smul_left (r := h),
                  real_inner_smul_left (r := K - h), real_inner_smul_left (r := H' - k)]
      have h05R : 0 < ⟪x 0 - x 5, -F⟫ := by
        have ht1 := mul_pos H.hh h24
        have ht2 := mul_pos (sub_pos.2 hKh) (neg_pos.2 hXI)
        have ht3 := mul_pos (sub_pos.2 hH_lt_k) (neg_pos.2 hYI)
        exact pos_of_mul_pos_right (by linarith : 0 < k * ⟪x 0 - x 5, -F⟫) H.hk.le
      have hle := Far.row_R N hN LtN H ht hg h1 hk1 hBR hCR h05R
      linarith
    have hAX : x 2 - x 4 = k • (x 3 - x 4) - F := by
      dsimp only [F, g]; rw [LtN.hc, LtN.he, LtN.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hhd : ⟪x 2 - x 4, -F⟫ = ⟪F, F⟫ - k * ⟪x 3 - x 4, F⟫ := by
      rw [hAX, inner_sub_left, real_inner_smul_left (r := k), inner_neg_right, inner_neg_right]; ring
    rw [real_inner_comm (x 3 - x 4) F]; linarith [h24_le]
  -- Step 3: Wall14N.rowW at -X gives A.X ≤ 0:
  have hAX_le : ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0 := by
    have hY_nX : 0 ≤ ⟪x 5 - x 1, (0 : ℝ) • (x 5 - x 1) - (1 : ℝ) • (x 4 - x 1)⟫ := by
      simp only [zero_smul, one_smul, zero_sub, inner_neg_right, real_inner_comm (x 4 - x 1) (x 5 - x 1)]
      linarith
    have hX_nX : ⟪x 4 - x 1, (0 : ℝ) • (x 5 - x 1) - (1 : ℝ) • (x 4 - x 1)⟫ < 0 := by
      simp only [zero_smul, one_smul, zero_sub, inner_neg_right]
      linarith [real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)) : x 4 - x 1 ≠ 0)]
    have hZ_nX : ⟪x 3 - x 1, (0 : ℝ) • (x 5 - x 1) - (1 : ℝ) • (x 4 - x 1)⟫ < 0 := by
      simp only [zero_smul, one_smul, zero_sub, inner_neg_right]
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hdC : ⟪x 5 - x 6, x 3 - x 4⟫ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY := by
        rw [hC_eq, inner_add_left, real_inner_smul_left (r := -s), real_inner_smul_left (r := 1 - t), ← hw_eq]
      have hXP : 0 < ⟪x 4 - x 1, x 3 - x 4⟫ :=
        pos_of_mul_pos_right (by linarith [mul_pos (sub_pos.2 ht) hwY_pos]) H.hs.le
      have hXX : 0 < ⟪x 4 - x 1, x 4 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
      have hZX : ⟪x 3 - x 1, x 4 - x 1⟫ = ⟪x 4 - x 1, x 3 - x 4⟫ + ⟪x 4 - x 1, x 4 - x 1⟫ := by
        have : x 3 - x 1 = (x 3 - x 4) + (x 4 - x 1) := by module
        rw [this, inner_add_left, real_inner_comm (x 4 - x 1) (x 3 - x 4)]
      linarith
    have hw := Wall14N.rowW N hN LtN H hs hg h1 hq.le hLpos one_pos le_rfl (by linarith) hY_nX hX_nX hZ_nX
    simp only [zero_smul, one_smul, zero_sub, inner_neg_right] at hw; linarith
  -- Step 4: Combine (10), (12), mu + f ≤ d, and r ≥ 1 / L → Δ(μ + f) ≤ f * Z0 / L:
  set n := ⟪F, F⟫ / (g * g * wY)
  set d := ⟪F, x 3 - x 4⟫ / (g * wY)
  set x_ := fY / (g * YY)
  set w_ := wY / YY
  set r := x_ / w_
  have hw_pos : 0 < w_ := div_pos hwY_pos hYY
  have hL_pos : 0 < L := div_pos (sub_pos.2 hha) H.hh
  have hDel_eq : Del = k / g := by dsimp only [Del]; field_simp [hg.ne']; ring
  have hDel_pos : 0 < Del := by rw [hDel_eq]; exact div_pos H.hk hg
  have hr_ge : 1 / L ≤ r := by
    rw [show 1 / L = h / (a - h) by dsimp only [L]; field_simp [H.hh.ne', (sub_pos.2 hha).ne']]
    rw [div_le_div_iff₀ (sub_pos.2 hha) hw_pos]
    dsimp only [x_, w_]
    rw [show h * (wY / YY) = h * wY / YY by ring,
        show fY / (g * YY) * (a - h) = (a - h) * fY / (g * YY) by ring,
        div_le_div_iff₀ hYY (mul_pos hg hYY)]
    have hmul := mul_le_mul_of_nonneg_right hsig_nn hYY.le
    linarith
  have hd_ge_muf : mu + f ≤ d := by
    have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
      rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hdC : ⟪x 5 - x 6, x 3 - x 4⟫ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY := by
      rw [hC_eq, inner_add_left, real_inner_smul_left (r := -s), real_inner_smul_left (r := 1 - t), ← hw_eq]
    have hdF : ⟪F, x 3 - x 4⟫ = g * ⟪x 4 - x 1, x 3 - x 4⟫ + e * wY := by
      rw [show F = g • (x 4 - x 1) + e • (x 5 - x 1) from rfl, inner_add_left,
          real_inner_smul_left (r := g), real_inner_smul_left (r := e), ← hw_eq]
    have hgC : g * (-s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY) ≤ 0 := by
      rw [← hdC]; exact mul_nonpos_of_nonneg_of_nonpos hg.le hCP
    have hsF : s * ⟪F, x 3 - x 4⟫ = s * (g * ⟪x 4 - x 1, x 3 - x 4⟫ + e * wY) := by rw [hdF]
    have hraw : (g * (1 - t) + e * s) * wY ≤ s * ⟪F, x 3 - x 4⟫ := by linarith
    dsimp only [mu, f, d]
    rw [show (1 - t) / s + e / g = (g * (1 - t) + e * s) / (s * g) by field_simp [H.hs.ne', hg.ne']]
    rw [div_le_div_iff₀ (mul_pos H.hs hg) (mul_pos hg hwY_pos)]
    have hmul := mul_le_mul_of_nonneg_right hraw hg.le; linarith
  have hnn_le : n ≤ (k / g) * d := by
    dsimp only [n, d]
    rw [show k / g * (⟪F, x 3 - x 4⟫ / (g * wY)) = k * ⟪F, x 3 - x 4⟫ / (g * g * wY) by ring_nf]
    exact div_le_div_of_nonneg_right hfar (mul_pos (mul_pos hg hg) hwY_pos).le
  have h12 : k * d - (g - 1) * n ≤ f * (k - (g - 1) * r) := by
    have hA_eq : g • (x 2 - x 1) = (k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1) := by
      dsimp only [F, g]; rw [LtN.hc, LtN.he, LtN.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hgX : g • (x 4 - x 1) = F - e • (x 5 - x 1) := by dsimp only [F]; module
    have hFY : ⟪F, x 5 - x 1⟫ = fY := by
      dsimp only [F, fY, nu, YY]; rw [inner_add_left, real_inner_smul_left (r := g),
        real_inner_smul_left (r := e)]
    have h1' : ⟪g • (x 2 - x 1), F⟫ = k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫ - e * fY := by
      rw [hA_eq, inner_sub_left, inner_sub_left, real_inner_smul_left (r := k * g),
          real_inner_smul_left (r := g - 1), real_inner_smul_left (r := e),
          real_inner_comm F (x 3 - x 4), real_inner_comm F (x 5 - x 1), hFY]
    have h2' : ⟪g • (x 2 - x 1), x 5 - x 1⟫ = k * g * wY - (g - 1) * fY - e * YY := by
      rw [hA_eq, inner_sub_left, inner_sub_left, real_inner_smul_left (r := k * g),
          real_inner_smul_left (r := g - 1), real_inner_smul_left (r := e),
          real_inner_comm (x 5 - x 1) (x 3 - x 4), ← hw_eq, hFY]
    have hd : g * g * ⟪x 2 - x 1, x 4 - x 1⟫ =
        k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫ - e * fY - e * (k * g * wY - (g - 1) * fY - e * YY) := by
      calc g * g * ⟪x 2 - x 1, x 4 - x 1⟫ = ⟪g • (x 2 - x 1), g • (x 4 - x 1)⟫ := by
            rw [real_inner_smul_left, real_inner_smul_right]; ring
        _ = ⟪g • (x 2 - x 1), F - e • (x 5 - x 1)⟫ := by rw [hgX]
        _ = ⟪g • (x 2 - x 1), F⟫ - e * ⟪g • (x 2 - x 1), x 5 - x 1⟫ := by
            rw [inner_sub_right, real_inner_smul_right (r := e)]
        _ = _ := by rw [h1', h2']
    have hnp : g * g * ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hg hg).le hAX_le
    have hfe : 0 ≤ e * (e * YY - fY) := by
      have hsub : e * YY - fY = -g * nu := by dsimp only [fY]; ring
      rw [hsub]
      exact mul_nonneg H.he.le (mul_nonneg_of_nonpos_of_nonpos (by linarith) hnu_neg.le)
    have hraw : k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫ ≤ e * (k * g * wY - (g - 1) * fY) := by linarith
    have hdn : n * (g * g * wY) = ⟪F, F⟫ := div_mul_cancel₀ _ (mul_pos (mul_pos hg hg) hwY_pos).ne'
    have hdd : d * (g * wY) = ⟪F, x 3 - x 4⟫ := div_mul_cancel₀ _ (mul_pos hg hwY_pos).ne'
    have hdr : f * (k - (g - 1) * r) = e * (k * g * wY - (g - 1) * fY) / (g * g * wY) := by
      dsimp only [f, r, x_, w_]; field_simp [hg.ne', hYY.ne', hwY_pos.ne']
    rw [hdr, le_div_iff₀ (mul_pos (mul_pos hg hg) hwY_pos)]
    rw [← hdn, ← hdd] at hraw; linarith
  have hD_le : Del * d ≤ f * (k - (g - 1) * r) := by
    have : (g - 1) * n ≤ (g - 1) * ((k / g) * d) := mul_le_mul_of_nonneg_left hnn_le (by linarith)
    dsimp only [Del]; linarith
  have hf_ub : f * (k - (g - 1) * r) ≤ f * Z0 / L := by
    have hZ_id : k - (g - 1) / L = Z0 / L := by
      have hkL : k * L = g + Z0 - 1 := by dsimp only [L, Z0, K, g]; field_simp [H.hh.ne']; ring
      field_simp [hL_pos.ne']; linarith
    have h1' : (g - 1) / L ≤ (g - 1) * r := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hr_ge (by linarith)
    have h2' : f * (k - (g - 1) * r) ≤ f * (k - (g - 1) / L) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_pos H.he hg).le
    rw [hZ_id, show f * (Z0 / L) = f * Z0 / L by ring] at h2'; exact h2'
  have hdm : Del * (mu + f) ≤ Del * d := mul_le_mul_of_nonneg_left hd_ge_muf hDel_pos.le
  linarith

end Minimality.H29.Wall16K
