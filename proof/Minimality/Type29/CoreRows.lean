module

public import Minimality.Type29.Row18
public import Minimality.Type29.PerpV
public import Minimality.Type29.Far
public import Minimality.Type29.Wall14N

/-!
# Type 29: Packaged `CoreRows` theorem (`HT486g`)

Packages the 11 core metric inequalities of Astra `A186` §3 (and `HT486e`/`HT486f`)
as a single N-level theorem `coreRows_of` returning their conjunction under `Q58` / `Q60`
antecedents (main side, off both ties `tc = se` and `m1 = 0`):

1. `Y.T ≤ 0`
2. `U.Y ≥ 0`
3. `E.P ≥ 0`
4. `(O - A).P ≥ 0`
5. `X.Y ≤ 0 → A.X ≤ 0` (and `0 ≤ X.Y → 0 ≤ ⟪A, ν • Y - YY • X⟫`)
6. `A.C ≥ 0`
7. `k < 1 → (O - Z) . (X + λ • Y) ≤ 0` (row `(18)`)
8. `D.Q ≥ 0` (row `(1)`)
9. `U.B < 0`
10. `Z.V ≤ 0 ∧ a * Z.Y ≤ b * YY` (row `(19)` and `v ≤ b/a`)
11. `(k < 1 → (A - X) . D ≤ 0) ∧ (1 ≤ k → ⟪F, F⟫ ≤ k * ⟪F, P⟫)` (row `(10)`)

-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.CoreRows

variable {x : Fin 7 → ℝ³}

/-- **`CoreRowsNT`**: conjunction of the 11 core rows of Astra `A186` §3 on the main side
    off both ties `tc = se` and `m1 = 0`. -/
def CoreRowsNT (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    let a := -N.a0; let b := N.b0; let h := N.h0
    let c := -N.a2; let e := -N.b2; let k := N.h2
    let g := 1 + c - k
    let lam := (b * (1 - k) + e * (1 - h)) / -(a * (1 - k) - c * (1 - h))
    let YY := ⟪x 5 - x 1, x 5 - x 1⟫
    let z := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
    let V := (1 / h) • ((x 0 - x 1) - z • (x 5 - x 1))
    let F := g • (x 4 - x 1) + e • (x 5 - x 1)
    let nu := ⟪x 4 - x 1, x 5 - x 1⟫
    ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 ∧
    0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫ ∧
    0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫ ∧
    0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫ ∧
    (nu ≤ 0 → ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0) ∧
    (0 ≤ nu → 0 ≤ ⟪x 2 - x 1, nu • (x 5 - x 1) - YY • (x 4 - x 1)⟫) ∧
    0 ≤ ⟪x 2 - x 1, x 5 - x 6⟫ ∧
    (k < 1 → ⟪x 0 - x 3, (x 4 - x 1) + lam • (x 5 - x 1)⟫ ≤ 0) ∧
    0 ≤ ⟪x 2 - x 3, QQ x h k⟫ ∧
    ⟪x 3 - x 6, x 4 - x 6⟫ < 0 ∧
    ⟪x 3 - x 1, V⟫ ≤ 0 ∧
    a * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ b * YY ∧
    (k < 1 → ⟪x 2 - x 4, x 2 - x 3⟫ ≤ 0) ∧
    (1 ≤ k → ⟪F, F⟫ ≤ k * ⟪F, x 3 - x 4⟫)

set_option maxHeartbeats 600000 in

/-- **`CoreRowsN`**: conjunction of the 11 core rows of Astra `A186` §3 on the main side
    off both ties `tc = se` and `m1 = 0`. -/
def CoreRowsN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    let a := -N.a0; let b := N.b0; let h := N.h0
    let c := -N.a2; let e := -N.b2; let k := N.h2
    let g := 1 + c - k
    let lam := (b * (1 - k) + e * (1 - h)) / -(a * (1 - k) - c * (1 - h))
    let YY := ⟪x 5 - x 1, x 5 - x 1⟫
    let z := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
    let V := (1 / h) • ((x 0 - x 1) - z • (x 5 - x 1))
    let F := g • (x 4 - x 1) + e • (x 5 - x 1)
    let nu := ⟪x 4 - x 1, x 5 - x 1⟫
    ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 ∧
    0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫ ∧
    0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫ ∧
    0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫ ∧
    (nu ≤ 0 → ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0) ∧
    (0 ≤ nu → 0 ≤ ⟪x 2 - x 1, nu • (x 5 - x 1) - YY • (x 4 - x 1)⟫) ∧
    0 ≤ ⟪x 2 - x 1, x 5 - x 6⟫ ∧
    (k < 1 → ⟪x 0 - x 3, (x 4 - x 1) + lam • (x 5 - x 1)⟫ ≤ 0) ∧
    0 ≤ ⟪x 2 - x 3, QQ x h k⟫ ∧
    ⟪x 3 - x 6, x 4 - x 6⟫ < 0 ∧
    ⟪x 3 - x 1, V⟫ ≤ 0 ∧
    a * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ b * YY ∧
    (k < 1 → ⟪x 2 - x 4, x 2 - x 3⟫ ≤ 0) ∧
    (1 ≤ k → ⟪F, F⟫ ≤ k * ⟪F, x 3 - x 4⟫)

set_option maxHeartbeats 600000 in
/-- **`coreRows_ofT`**: proves `CoreRowsNT` from `Q58` antecedents. -/
theorem coreRows_ofT (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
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
      (-N.a0 - N.h0) * -N.b2 ≤ (1 - N.b0) * (1 + -N.a2 - N.h2))
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
        (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0 ∧
          N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2))) :
    CoreRowsNT N := by
  intro hs hq hJ hm1ne
  dsimp only
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  set g := 1 + c - k
  set K := k * a - h * c
  set H' := k * b + h * e
  set m1 := g * (1 - b) - e * (a - h)
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  set nu := ⟪x 4 - x 1, x 5 - x 1⟫
  set vY := ⟪x 3 - x 1, x 5 - x 1⟫
  set wY := vY - nu
  set F := g • (x 4 - x 1) + e • (x 5 - x 1)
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
  obtain ⟨hYP, hCY, hDY, hUY, hUB, -⟩ :=
    WallGN.wallGN_signs N hN hD.hOB hD.ha2 hD.hb0 LtN H hG hLpos hq hJ' hUC hhs
  have hm1_le := hM hs hq hJ
  have hm1_pos : 0 < m1 := by
    rcases lt_or_eq_of_le hm1_le with hlt' | heq
    · linarith
    · exfalso; exact hm1ne (by linarith)
  have hKh : h < K := (hK2S hs hq hJ hm1ne).1
  have hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
    have hm : g * (b - 1) + e * (a - h) < 0 := by linarith
    exact (Transport.rowsT' N hN hD.ha2 hD.hb0 LtN H hG hm).2.1
  have hDQ : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫ := by
    by_contra hlt'; push Not at hlt'
    have hNn : 0 < t * K + (s - 1) * H' :=
      add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)))
    exact EndgameTie.endgame' N hN hD.hOB (by linarith [LtN.hc, H.hc]) (by linarith [LtN.hb, H.hb])
      LtN H hNn ht hg hhk hLpos hlt' (Or.inr hF8)
  have hYY : 0 < YY := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hw_eq : wY = ⟪x 5 - x 1, x 3 - x 4⟫ := by
    dsimp only [wY, vY, nu]
    rw [real_inner_comm (x 3 - x 4) (x 5 - x 1)]
    have hsub : x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) := by module
    calc ⟪x 3 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫
        = ⟪(x 3 - x 1) - (x 4 - x 1), x 5 - x 1⟫ := (inner_sub_left _ _ _).symm
      _ = ⟪x 3 - x 4, x 5 - x 1⟫ := by rw [← hsub]
  have hwY_pos : 0 < wY := by rw [hw_eq]; exact hYP
  -- P-exchange: E.P ≥ 0 and (O - A).P ≥ 0
  have hPex : 0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫ ∧ 0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫ := by
    have h1' : N.h0 < -N.a0 := by linarith [LtN.ha, LtN.hh]
    have h2' : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0 := by
      have : N.h2 * N.b0 - N.h0 * N.b2 - (N.a0 * N.b2 - N.a2 * N.b0) = H' - (a * e + b * c) := by
        rw [show N.a0 = -a by linarith [LtN.ha], show N.b0 = b by exact LtN.hb.symm,
            show N.h0 = h by exact LtN.hh.symm, show N.a2 = -c by linarith [LtN.hc],
            show N.b2 = -e by linarith [LtN.he], show N.h2 = k by exact LtN.hk.symm]
        dsimp only [H']; ring
      linarith
    rcases PRows.exchange2 N hN hD.hOB h1' h2' with ⟨hcp, h05, h02⟩ | ⟨-, h20, h50⟩
    · exfalso
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have h2_ineq : s * ⟪x 4 - x 1, x 3 - x 4⟫ ≤ (1 - t) * wY := by
        have hd : ⟪x 5 - x 6, x 3 - x 4⟫ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY := by
          calc ⟪x 5 - x 6, x 3 - x 4⟫
              = ⟪(-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1), x 3 - x 4⟫ := by rw [hC_eq]
            _ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY := by
                rw [inner_add_left, real_inner_smul_left (r := -s),
                    real_inner_smul_left (r := 1 - t), ← hw_eq]
        linarith
      have hK_eq : (k - h) • (x 0 - x 5) + h • (x 0 - x 2) =
          (-K) • (x 4 - x 1) + (H' - k + h) • (x 5 - x 1) := by
        dsimp only [K, H']; rw [LtN.ha, LtN.hb, LtN.hh, LtN.hc, LtN.he, LtN.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
        simp only [nfP]; module
      have hKx : (H' - k + h) * wY ≤ K * ⟪x 4 - x 1, x 3 - x 4⟫ := by
        have hd : (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + h * ⟪x 0 - x 2, x 3 - x 4⟫ =
            -K * ⟪x 4 - x 1, x 3 - x 4⟫ + (H' - k + h) * wY := by
          calc (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + h * ⟪x 0 - x 2, x 3 - x 4⟫
              = ⟪(k - h) • (x 0 - x 5) + h • (x 0 - x 2), x 3 - x 4⟫ := by
                  rw [inner_add_left, real_inner_smul_left (r := k - h), real_inner_smul_left (r := h)]
            _ = ⟪(-K) • (x 4 - x 1) + (H' - k + h) • (x 5 - x 1), x 3 - x 4⟫ := by rw [hK_eq]
            _ = -K * ⟪x 4 - x 1, x 3 - x 4⟫ + (H' - k + h) * wY := by
                rw [inner_add_left, real_inner_smul_left (r := -K),
                    real_inner_smul_left (r := H' - k + h), ← hw_eq]
        have hlhs : (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + h * ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0 := by
          linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hhk).le h05,
                    mul_nonpos_of_nonneg_of_nonpos H.hh.le h02]
        linarith
      have hc1 : s * (H' - k + h) * wY ≤ K * (s * ⟪x 4 - x 1, x 3 - x 4⟫) := by
        have := mul_le_mul_of_nonneg_left hKx H.hs.le; linarith
      have hc2 : K * (s * ⟪x 4 - x 1, x 3 - x 4⟫) ≤ (1 - t) * K * wY := by
        have := mul_le_mul_of_nonneg_left h2_ineq H.x0F4.le; linarith
      have hc3 : s * (H' - k + h) ≤ (1 - t) * K :=
        le_of_mul_le_mul_right (by linarith) hwY_pos
      linarith
    · constructor
      · rw [← neg_sub (x 0) (x 5), inner_neg_left] at h50; linarith
      · rw [← neg_sub (x 0) (x 2), inner_neg_left] at h20; linarith
  -- Moving row (both branches):
  have hAX_neg : nu ≤ 0 → ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0 := by
    intro hnu_le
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
  have hAX_pos : 0 ≤ nu → 0 ≤ ⟪x 2 - x 1, nu • (x 5 - x 1) - YY • (x 4 - x 1)⟫ := by
    intro hnu_ge
    set qv := nu • (x 5 - x 1) - YY • (x 4 - x 1)
    have hs_nu_lt : s * nu < (1 - t) * YY := by
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hd : ⟪x 5 - x 6, x 5 - x 1⟫ = -s * nu + (1 - t) * YY := by
        rw [hC_eq, inner_add_left, real_inner_smul_left (r := -s), real_inner_smul_left (r := 1 - t)]
      linarith
    have hY_qv : ⟪x 5 - x 1, qv⟫ = 0 := by
      dsimp only [qv]; rw [inner_sub_right, real_inner_smul_right (r := nu),
        real_inner_smul_right (r := YY), real_inner_comm (x 4 - x 1) (x 5 - x 1)]; ring
    have hX_qv : ⟪x 4 - x 1, qv⟫ < 0 := by
      have hli : (x 4 - x 1) ≠ (nu / YY) • (x 5 - x 1) := by
        intro heq
        have hE : N.E₁ = (nu / YY) • N.E₂ := by
          have e1 : N.E₁ = x 4 - x 1 := by rw [N.x1, N.x4]; simp only [nfP]; module
          have e2 : N.E₂ = x 5 - x 1 := by rw [N.x1, N.x5]; simp only [nfP]; module
          rw [e1, e2, heq]
        apply N.hD; show det3 N.E₁ N.E₂ N.E₃ = 0
        rw [hE]; unfold det3 cross
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
      have hnn : 0 < ⟪(x 4 - x 1) - (nu / YY) • (x 5 - x 1), (x 4 - x 1) - (nu / YY) • (x 5 - x 1)⟫ :=
        real_inner_self_pos.2 (sub_ne_zero.2 hli)
      have hexp : ⟪(x 4 - x 1) - (nu / YY) • (x 5 - x 1), (x 4 - x 1) - (nu / YY) • (x 5 - x 1)⟫ =
          (⟪x 4 - x 1, x 4 - x 1⟫ * YY - nu * nu) / YY := by
        have h1' : ⟪x 4 - x 1, (x 4 - x 1) - (nu / YY) • (x 5 - x 1)⟫ =
            ⟪x 4 - x 1, x 4 - x 1⟫ - (nu / YY) * nu := by
          rw [inner_sub_right, real_inner_smul_right (r := nu / YY)]
        have h2' : ⟪x 5 - x 1, (x 4 - x 1) - (nu / YY) • (x 5 - x 1)⟫ =
            nu - (nu / YY) * YY := by
          rw [inner_sub_right, real_inner_smul_right (r := nu / YY),
              real_inner_comm (x 4 - x 1) (x 5 - x 1)]
        rw [inner_sub_left, real_inner_smul_left (r := nu / YY), h1', h2']
        field_simp [hYY.ne']; ring
      rw [hexp] at hnn
      have hpos : 0 < ⟪x 4 - x 1, x 4 - x 1⟫ * YY - nu * nu := (div_pos_iff_of_pos_right hYY).1 hnn
      have hd : ⟪x 4 - x 1, qv⟫ = nu * nu - ⟪x 4 - x 1, x 4 - x 1⟫ * YY := by
        dsimp only [qv]; rw [inner_sub_right, real_inner_smul_right (r := nu),
          real_inner_smul_right (r := YY)]; ring
      linarith
    have hU_qv : ⟪x 3 - x 6, qv⟫ < 0 := by
      have hqC : s • qv = YY • (x 5 - x 6) - ((1 - t) * YY - s * nu) • (x 5 - x 1) := by
        have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
          rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
        dsimp only [qv]; rw [hC_eq]; module
      have hd : s * ⟪x 3 - x 6, qv⟫ =
          YY * ⟪x 3 - x 6, x 5 - x 6⟫ - ((1 - t) * YY - s * nu) * ⟪x 3 - x 6, x 5 - x 1⟫ := by
        calc s * ⟪x 3 - x 6, qv⟫ = ⟪x 3 - x 6, s • qv⟫ := (real_inner_smul_right _ _ _).symm
          _ = ⟪x 3 - x 6, YY • (x 5 - x 6) - ((1 - t) * YY - s * nu) • (x 5 - x 1)⟫ := by rw [hqC]
          _ = YY * ⟪x 3 - x 6, x 5 - x 6⟫ - ((1 - t) * YY - s * nu) * ⟪x 3 - x 6, x 5 - x 1⟫ := by
              rw [inner_sub_right, real_inner_smul_right (r := YY),
                  real_inner_smul_right (r := (1 - t) * YY - s * nu)]
      have ht1 := mul_neg_of_pos_of_neg hYY hUC
      have ht2 := mul_nonneg (by linarith : 0 ≤ (1 - t) * YY - s * nu) hUY
      exact neg_of_mul_neg_right (by linarith : s * ⟪x 3 - x 6, qv⟫ < 0) H.hs.le
    have hZ_qv : ⟪x 3 - x 1, qv⟫ < 0 := by
      have hZ_eq : x 3 - x 1 = (x 3 - x 6) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
        rw [LtN.hs, LtN.ht, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
      rw [hZ_eq, inner_add_left, inner_add_left, real_inner_smul_left (r := s),
          real_inner_smul_left (r := t), hY_qv]
      linarith [mul_neg_of_pos_of_neg H.hs hX_qv]
    exact Wall14N.rowW N hN LtN H hs hg h1 hq.le hLpos hYY hnu_ge hs_nu_lt (by rw [hY_qv]) hX_qv hZ_qv
  -- Row (18) for k < 1:
  have h18 : k < 1 → ⟪x 0 - x 3, (x 4 - x 1) +
      ((b * (1 - k) + e * (1 - h)) / -(a * (1 - k) - c * (1 - h))) • (x 5 - x 1)⟫ ≤ 0 :=
    fun hk1 => Row18.wall18_of N hN hD ht hMH hA hGA hOS hCK hH4 hU hs hq hJ hk1
  -- PerpV: Z.V ≤ 0 and a * Z.Y ≤ b * YY
  have hPerp := PerpV.wallPerpV_ofT N hN hD ht hMH hA hGA hOS hCK hH4 hU hM hK2S hs hq hJ hm1ne
  -- Far rows (10):
  have hfar_lt : k < 1 → ⟪x 2 - x 4, x 2 - x 3⟫ ≤ 0 := by
    intro hk1
    have hQ_eq : QQ x h k = (-K) • (x 4 - x 1) + H' • (x 5 - x 1) := by
      unfold QQ; dsimp only [K, H']; rw [LtN.ha, LtN.hb, LtN.hh, LtN.hc, LtN.he, LtN.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
      simp only [nfP]; module
    have hH_pos : 0 < H' := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
    have hDX : ⟪x 2 - x 3, x 4 - x 1⟫ < 0 := by
      have hd : ⟪x 2 - x 3, QQ x h k⟫ = -K * ⟪x 2 - x 3, x 4 - x 1⟫ + H' * ⟪x 2 - x 3, x 5 - x 1⟫ := by
        rw [hQ_eq, inner_add_right, real_inner_smul_right (r := -K), real_inner_smul_right (r := H')]
      exact neg_of_mul_neg_right (by linarith [mul_neg_of_pos_of_neg hH_pos hDY]) H.x0F4.le
    have hBD : 0 < ⟪x 4 - x 6, x 2 - x 3⟫ := by
      have hB_eq : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by
        rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      rw [real_inner_comm (x 2 - x 3) (x 4 - x 6), hB_eq, inner_sub_right,
          real_inner_smul_right (r := 1 - s), real_inner_smul_right (r := t)]
      linarith [mul_pos_of_neg_of_neg (by linarith : 1 - s < 0) hDX, mul_neg_of_pos_of_neg H.ht hDY]
    have hCD : 0 < ⟪x 5 - x 6, x 2 - x 3⟫ := by
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hKC : K * ⟪x 2 - x 3, x 5 - x 6⟫ =
          s * ⟪x 2 - x 3, QQ x h k⟫ - (s * H' - (1 - t) * K) * ⟪x 2 - x 3, x 5 - x 1⟫ := by
        have hdQ : ⟪x 2 - x 3, QQ x h k⟫ = -K * ⟪x 2 - x 3, x 4 - x 1⟫ + H' * ⟪x 2 - x 3, x 5 - x 1⟫ := by
          rw [hQ_eq, inner_add_right, real_inner_smul_right (r := -K), real_inner_smul_right (r := H')]
        have hdC : ⟪x 2 - x 3, x 5 - x 6⟫ = -s * ⟪x 2 - x 3, x 4 - x 1⟫ + (1 - t) * ⟪x 2 - x 3, x 5 - x 1⟫ := by
          rw [hC_eq, inner_add_right, real_inner_smul_right (r := -s), real_inner_smul_right (r := 1 - t)]
        rw [hdQ, hdC]; ring
      rw [real_inner_comm (x 2 - x 3) (x 5 - x 6)]
      exact pos_of_mul_pos_right (by rw [hKC]; linarith [mul_nonneg H.hs.le hDQ, mul_neg_of_pos_of_neg hLpos hDY]) H.x0F4.le
    by_contra h24; push Not at h24
    have hH_lt_k : H' < k := by
      have : g * (k - H') = k * m1 + e * (K - h) := by dsimp only [m1, H', K, g]; ring
      have : 0 < g * (k - H') := by linarith [mul_pos H.hk hm1_pos, mul_pos H.he (sub_pos.2 hKh)]
      linarith [pos_of_mul_pos_right this hg.le]
    have hDX' : ⟪x 4 - x 1, x 2 - x 3⟫ < 0 := by rw [real_inner_comm (x 2 - x 3) (x 4 - x 1)]; exact hDX
    have hDY' : ⟪x 5 - x 1, x 2 - x 3⟫ < 0 := by rw [real_inner_comm (x 2 - x 3) (x 5 - x 1)]; exact hDY
    have hkE : k * ⟪x 0 - x 5, x 2 - x 3⟫ =
        h * ⟪x 2 - x 4, x 2 - x 3⟫ - (K - h) * ⟪x 4 - x 1, x 2 - x 3⟫ + (H' - k) * ⟪x 5 - x 1, x 2 - x 3⟫ := by
      have hv : k • (x 0 - x 5) = h • (x 2 - x 4) - (K - h) • (x 4 - x 1) + (H' - k) • (x 5 - x 1) := by
        dsimp only [K, H']; rw [LtN.ha, LtN.hb, LtN.hh, LtN.hc, LtN.he, LtN.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
        simp only [nfP]; module
      calc k * ⟪x 0 - x 5, x 2 - x 3⟫ = ⟪k • (x 0 - x 5), x 2 - x 3⟫ := (real_inner_smul_left _ _ _).symm
        _ = ⟪h • (x 2 - x 4) - (K - h) • (x 4 - x 1) + (H' - k) • (x 5 - x 1), x 2 - x 3⟫ := by rw [hv]
        _ = h * ⟪x 2 - x 4, x 2 - x 3⟫ - (K - h) * ⟪x 4 - x 1, x 2 - x 3⟫ + (H' - k) * ⟪x 5 - x 1, x 2 - x 3⟫ := by
            rw [inner_add_left, inner_sub_left, real_inner_smul_left (r := h),
                real_inner_smul_left (r := K - h), real_inner_smul_left (r := H' - k)]
    have h05D : 0 < ⟪x 0 - x 5, x 2 - x 3⟫ := by
      have ht1 := mul_pos H.hh h24
      have ht2 := mul_pos (sub_pos.2 hKh) (neg_pos.2 hDX')
      have ht3 := mul_pos (sub_pos.2 hH_lt_k) (neg_pos.2 hDY')
      exact pos_of_mul_pos_right (by linarith : 0 < k * ⟪x 0 - x 5, x 2 - x 3⟫) H.hk.le
    exact not_le_of_gt h24 (Far.row_D N hN LtN hg hJ' hk1 hBD hCD h05D)
  have hfar_ge : 1 ≤ k → ⟪F, F⟫ ≤ k * ⟪F, x 3 - x 4⟫ := by
    intro hk1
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
      exact not_le_of_gt h24 (Far.row_R N hN LtN H ht hg h1 hk1 hBR hCR h05R)
    have hAX : x 2 - x 4 = k • (x 3 - x 4) - F := by
      dsimp only [F, g]; rw [LtN.hc, LtN.he, LtN.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hhd : ⟪x 2 - x 4, -F⟫ = ⟪F, F⟫ - k * ⟪x 3 - x 4, F⟫ := by
      rw [hAX, inner_sub_left, real_inner_smul_left (r := k), inner_neg_right, inner_neg_right]; ring
    rw [real_inner_comm (x 3 - x 4) F]; linarith [h24_le]
  exact ⟨hYT, hUY, hPex.1, hPex.2, hAX_neg, hAX_pos, hAC, h18, hDQ, hUB,
         hPerp.2.2.1, hPerp.2.2.2, hfar_lt, hfar_ge⟩

/-- **`coreRows_of`**: proves `CoreRowsN` from `Q58` antecedents. -/
theorem coreRows_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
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
          N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2))) :
    CoreRowsN N := by
  intro hs hq hJ htcse hm1ne
  exact coreRows_ofT N hN hD ht hMH hA hGA hOS hCK hH4 hU (fun h1 h2 h3 => hM h1 h2 h3 htcse)
    (fun h1 h2 h3 => hK2S h1 h2 h3 htcse) hs hq hJ hm1ne

end Minimality.H29.CoreRows
