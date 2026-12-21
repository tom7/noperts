module

public import Minimality.Type29WallGN
public import Minimality.Type29WallHKClose
public import Minimality.Type29Wall14N
public import Minimality.Type29ChamberMH
public import Minimality.Type29ChamberHA
public import Minimality.Type29ChamberGA
public import Minimality.Type29SlabH0

/-!
# Type 29: N-level walls from Astra `A185` (`HT484b`)

Provides the three N-level walls matching the `Consolidate.wallSZS_of` /
`WallM1K.wallM1K_of` convention for wiring into `WallM1K.StageGOpen29Q57`:

1. `WallGNN`  / `wallGN_of`  : main side → `0 < t*(c - k) - (s - 1)*e ∧ h*s < a`.
2. `WallHKCN` / `wallHKC_of` : `¬ (N.h0 = 1 ∧ N.h2 = 1)` (unconditional under `hD`, `ht`).
3. `Wall14NN` / `wall14N_of` : main side, `c ≤ k*s` → `0 < e*(a - h) - h*t*g ∧ (14)`.

Every wall antecedent (`WallMHN`, `WallHAN`, `WallGAN`, and the verbatim `Prop` types
of `OrdStrict.WallOrdSN`, `WallCK.WallCKN`, `WallH4U.WallH4UN`, `WallH4U.WallUUN`)
is already present in `WallM1K.StageGOpen29Q57`.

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

namespace Minimality.H29.WallA185

variable {x : Fin 7 → ℝ³}

/-- **Wall `WallGNN`**: on the main side, `G = t(c - k) - (s - 1)e > 0` and `h * s < a`. -/
def WallGNN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    0 < N.t * (-N.a2 - N.h2) - (N.s - 1) * -N.b2 ∧ N.h0 * N.s < -N.a0

/-- **Wall `WallHKCN`**: complete closure of the `h = k = 1` tie. -/
def WallHKCN (N : NF29 x) : Prop :=
  ¬ (N.h0 = 1 ∧ N.h2 = 1)

/-- **Wall `Wall14NN`**: on the main side with `c ≤ k * s`, the quadratic wall `(14)` holds. -/
def Wall14NN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  -N.a2 ≤ N.h2 * N.s →
    0 < -N.b2 * (-N.a0 - N.h0) - N.h0 * N.t * (1 + -N.a2 - N.h2) ∧
    (N.h2 * N.s - -N.a2) * (1 - N.t) * (-N.a0 - N.h0) * (N.t * (1 + -N.a2 - N.h2) - (N.s - 1) * -N.b2) <
      N.s * (N.t * (-N.a2 - N.h2) - (N.s - 1) * -N.b2) * (-N.b2 * (-N.a0 - N.h0) - N.h0 * N.t * (1 + -N.a2 - N.h2))

/-- Helper: derive the common `A185` §2 sign bundle from `Q57` antecedents. -/
private theorem main_bundle (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hs : 1 < N.s)
    (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0)
    (hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2) :
    let a := -N.a0; let b := N.b0; let h := N.h0
    let c := -N.a2; let e := -N.b2; let k := N.h2
    let s := N.s; let t := N.t
    Cvx a b h c e k s t ∧
    h ≤ 1 ∧ h < k ∧ h < a ∧ 0 < 1 + c - k ∧
    0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) ∧
    0 < t * (c - k) - (s - 1) * e ∧
    ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧
    0 < ⟪x 5 - x 1, x 3 - x 4⟫ ∧
    0 < ⟪x 5 - x 6, x 5 - x 1⟫ ∧
    ⟪x 3 - x 6, x 5 - x 6⟫ < 0 ∧
    0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫ ∧
    ⟪x 3 - x 6, x 4 - x 6⟫ < 0 ∧
    h * s < a ∧
    ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
  intro a b h c e k s t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have L : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith) hhk
  have hHM : k * b + h * e < a * e + b * c := by
    have := hMH hs.le (by linarith) hhk
    linarith [mul_comm b k]
  have hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
    have := hOS hs.le hq hJ
    linarith
  have hLpos : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    nlinarith [mul_pos H.hs (sub_pos.2 hhk)]
  have hck : k ≤ c := hCK hs hq
  have hg : 0 < 1 + c - k := by linarith
  have h4' : h * (1 + c) ≤ k * a := hH4 hs hq hJ
  have hu : 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) := hU hs hq hJ
  have hal : 0 < h * c + a * (1 - k) := by linarith
  have hJ' : a * (k - 1) - h * c < 0 := by linarith
  have hG : GuardT a b h c e k s t := ⟨hs, ht, hg, hhk, hha, hHM, hck, h4', hal, hu⟩
  have hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
    have := Edge34.F8_aux H ht h1 hq
    linarith
  have hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
    WallGN.CP_nonpos N hN hD.hOB L H hs ht hhk hha hHM hordS
  obtain ⟨hAC, -⟩ := Transport.rowsC N hN hD.ha2 hD.hb0 L H ht hg hLpos hF8
  have hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0 :=
    WallGN.UC_neg N hN hD.hOB hD.hZ L H ht hg hLpos hF8 hCP hAC
  have hGpos : 0 < t * (c - k) - (s - 1) * e :=
    WallGN.G_pos N L H ht hck hD.hOB.2.2 hUC hCP hAC
  have hhs : h * s ≤ a := (hGA hs.le (by linarith) hhk).has
  obtain ⟨hYP, hCY, -, hUY, hUB, hahs⟩ :=
    WallGN.wallGN_signs N hN hD.hOB hD.ha2 hD.hb0 L H hG hLpos hq hJ' hUC hhs
  have hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
    rcases le_or_gt 0 ((1 + c - k) * (b - 1) + e * (a - h)) with hm | hm
    · obtain ⟨h0T, hXT, hPT⟩ := Transport.rowsT N hN hD.ha2 hD.hb0 L H hG hm
      have e0 : x 0 - x 1 = h • (x 3 - x 4) - (a - h) • (x 4 - x 1) + b • (x 5 - x 1) := by
        rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have hd := congrArg (fun v => ⟪v, TT x a h c e k⟫) e0
      simp only [inner_add_left, inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at hd
      have hby : b * ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
        nlinarith [hd, h0T, hPT, hXT, H.hh, sub_pos.2 hha]
      exact nonpos_of_mul_nonpos_right hby H.hb
    · exact (Transport.rowsT' N hN hD.ha2 hD.hb0 L H hG hm).2.1
  exact ⟨H, h1, hhk, hha, hg, hLpos, hGpos, hCP, hYP, hCY, hUC, hUY, hUB, hahs, hYT⟩

/-- **`wallGN_of`**: proves `WallGNN` from `Q57` antecedents. -/
theorem wallGN_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2))) :
    WallGNN N := by
  intro hs hq hJ
  obtain ⟨_, _, _, _, _, _, hGpos, _, _, _, _, _, _, hahs, _⟩ :=
    main_bundle N hN hD ht hMH hA hGA hOS hCK hH4 hU hs hq hJ
  exact ⟨hGpos, hahs⟩

/-- **`wallHKC_of`**: proves `WallHKCN` (`¬ (N.h0 = 1 ∧ N.h2 = 1)`) using only `hD` and `ht`. -/
theorem wallHKC_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) : WallHKCN N := by
  rintro ⟨hh1, hk1⟩
  have H := cvx_of N hD.ha2 hD.hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnnz : ⟪x 3 - x 6, x 4 - x 6⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 5 - x 6⟫ ≠ 0 ∨ ⟪x 4 - x 6, x 5 - x 6⟫ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hD.hZ hall
  exact WallHKClose.wallHK_false N hN hD.hOB L H hh1 hk1 ht hnnz

/-- **`wall14N_of`**: proves `Wall14NN` from `Q57` antecedents. -/
theorem wall14N_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2))) :
    Wall14NN N := by
  intro hs hq hJ hcks
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨H, h1, _, hha, hg, hLpos, hGpos, hCP, hYP, hCY, hUC, hUY, hUB, hahs, hYT⟩ :=
    main_bundle N hN hD ht hMH hA hGA hOS hCK hH4 hU hs hq hJ
  exact Wall14N.wall14 N hN L H hs ht hg h1 hha hahs hq.le hLpos hGpos hcks hCP hYP hCY hUC hUY hUB hYT

end Minimality.H29.WallA185
