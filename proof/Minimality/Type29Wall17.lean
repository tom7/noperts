module

public import Minimality.Type29PerpV
public import Minimality.Type29Far
public import Minimality.Type29Wall14N

/-!
# Type 29: Scalar wall `(17)` for `k < 1` (`A186` §2, `HT486a` (d))

On the main side off `tc = se` and `m1 = 0`, for `k < 1` define:
- `g = 1 + c - k`, `L = (a - h) / h`, `Z0 = (k a - h c) / h`,
- `f = e / g`, `μ = (1 - t) / s`, `β = b / a + f`,
- `N0 = g^2 - k(1 - k) L`, `N1 = (2k - 1) g + k(1 - k)(L - 1)`,
- `N = N1 / N0`, `Δ = k - (g - 1) N`.

We prove that a Nopert cannot satisfy all of:
  `0 < N0 ∧ 0 < Δ ∧ f * Z0 / L < Δ * (μ + f) ∧ (c ≤ k * s ∨ β * k^2 < 4 * (g - 1) * Δ * (μ + f))`.

Packaged as the N-level wall `Wall17N` / `wall17_of` using only `Q58` antecedents.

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

namespace Minimality.H29.Wall17

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **`Wall17N`**: on the main side off both ties with `k < 1`, condition `(17)` fails. -/
def Wall17N (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  N.h2 < 1 →
    let a := -N.a0; let b := N.b0; let h := N.h0
    let c := -N.a2; let e := -N.b2; let k := N.h2
    let s := N.s; let t := N.t
    let g := 1 + c - k
    let L := (a - h) / h
    let Z0 := (k * a - h * c) / h
    let f := e / g
    let mu := (1 - t) / s
    let beta := b / a + f
    let N0 := g ^ 2 - k * (1 - k) * L
    let N1 := (2 * k - 1) * g + k * (1 - k) * (L - 1)
    let NN := N1 / N0
    let Del := k - (g - 1) * NN
    ¬ (0 < N0 ∧ 0 < Del ∧ f * Z0 / L < Del * (mu + f) ∧
        (c ≤ k * s ∨ beta * k ^ 2 < 4 * (g - 1) * Del * (mu + f)))

set_option maxHeartbeats 800000 in
/-- **`wall17_of`**: proves `Wall17N` from `Q58` antecedents. -/
theorem wall17_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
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
    Wall17N N := by
  intro hs hq hJ htcse hm1ne hk1
  dsimp only
  rintro ⟨hN0_pos, hDel_pos, hneg_test, hpos_test⟩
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
  set beta := b / a + f
  set N0 := g ^ 2 - k * (1 - k) * L
  set N1 := (2 * k - 1) * g + k * (1 - k) * (L - 1)
  set NN := N1 / N0
  set Del := k - (g - 1) * NN
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith only [hq]) hhk
  have hHM : H' < a * e + b * c := by
    have := hMH hs.le (by linarith only [hq]) hhk; linarith [mul_comm b k]
  have hordS : (1 - t) * K < s * (H' - k + h) := by
    have := hOS hs.le hq hJ; linarith only [this]
  have hLpos : 0 < s * H' - (1 - t) * K := by
    linarith only [hordS, mul_pos H.hs (sub_pos.2 hhk)]
  have hck : k ≤ c := hCK hs hq
  have hg : 0 < g := by linarith only [hk1, hq, hJ]
  have h4' : h * (1 + c) ≤ k * a := hH4 hs hq hJ
  have hu : 0 ≤ (1 - t) * (a * g) + s * (e * (a - h) - h * g) := hU hs hq hJ
  have hal : 0 < h * c + a * (1 - k) := by linarith only [hJ]
  have hJ' : a * (k - 1) - h * c < 0 := by linarith only [hJ]
  have hG : GuardT a b h c e k s t := ⟨hs, ht, hg, hhk, hha, hHM, hck, h4', hal, hu⟩
  have hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
    have := Edge34.F8_aux H ht h1 hq; linarith only [this]
  have hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
    WallGN.CP_nonpos N hN hD.hOB LtN H hs hhk hha hHM hordS
  obtain ⟨hAC, -⟩ := Transport.rowsC N hN hD.ha2 hD.hb0 LtN H ht hg hLpos hF8
  have hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0 :=
    WallGN.UC_neg N hN hD.hOB hD.hZ LtN H ht hg hLpos hF8 hCP hAC
  have hhs : h * s ≤ a := (hGA hs.le (by linarith only [hq]) hhk).has
  obtain ⟨hYP, hCY, hDY, hUY, -, -⟩ :=
    WallGN.wallGN_signs N hN hD.hOB hD.ha2 hD.hb0 LtN H hG hLpos hq hJ' hUC hhs
  have hm1_le := hM hs hq hJ htcse
  have hm1_pos : 0 < m1 := by
    rcases lt_or_eq_of_le hm1_le with hlt | heq
    · linarith only [hlt]
    · exfalso; exact hm1ne (by linarith only [hm1_le, heq])
  have hKh : h < K := (hK2S hs hq hJ htcse hm1ne).1
  have hPT : 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
    have hm : g * (b - 1) + e * (a - h) < 0 := by linarith only [hm1_pos]
    exact (Transport.rowsT' N hN hD.ha2 hD.hb0 LtN H hG hm).2.2
  have hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
    have hm : g * (b - 1) + e * (a - h) < 0 := by linarith only [hm1_pos]
    exact (Transport.rowsT' N hN hD.ha2 hD.hb0 LtN H hG hm).2.1
  have hQP : 0 < ⟪QQ x h k, x 3 - x 4⟫ :=
    Transport.qP_pos N hN hD.hOB LtN H hG hLpos hPT
  have hDQ : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫ := by
    by_contra hlt; push Not at hlt
    have hNn : 0 < t * K + (s - 1) * H' :=
      add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)))
    exact Transport.endgame N hN hD.hOB (by linarith [LtN.hc, H.hc]) (by linarith [LtN.hb, H.hb])
      LtN H hNn ht hg hhk hLpos hlt (Or.inr ⟨htcse, hF8⟩)
  -- PerpV gives Z.V ≤ 0 and v ≤ b/a:
  have hPerp := PerpV.wallPerpV_of N hN hD ht hMH hA hGA hOS hCK hH4 hU hM hK2S hs hq hJ htcse hm1ne
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  set z := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
  set V := (1 / h) • ((x 0 - x 1) - z • (x 5 - x 1))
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
  have hZV : ⟪x 3 - x 1, V⟫ ≤ 0 := hPerp.2.2.1
  have hv_le : a * vY ≤ b * YY := hPerp.2.2.2
  have hhV_eq : h • V = (x 0 - x 1) - z • (x 5 - x 1) := by
    dsimp only [V]; rw [smul_smul, mul_one_div_cancel H.hh.ne', one_smul]
  have hVY : ⟪V, x 5 - x 1⟫ = 0 := by
    have hz_mul : z * YY = ⟪x 0 - x 1, x 5 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
    have hd : h * ⟪V, x 5 - x 1⟫ = ⟪x 0 - x 1, x 5 - x 1⟫ - z * YY := by
      rw [← real_inner_smul_left, hhV_eq, inner_sub_left, real_inner_smul_left (r := z)]
    exact (mul_eq_zero.1 (by linarith : h * ⟪V, x 5 - x 1⟫ = 0)).resolve_left H.hh.ne'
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
    linarith only [hYT, hd]
  have hfY_pos : 0 < fY := by
    have : 0 < (a - h) * fY := by linarith [mul_pos (mul_pos H.hh hg) hwY_pos]
    exact pos_of_mul_pos_right this (sub_pos.2 hha).le
  -- Equation (9): p2 ≤ (L - 1) d + L n - σ (1 + r)
  have h9 : g * g * h * YY * ⟪x 3 - x 4, x 3 - x 4⟫ ≤
      (a - 2 * h) * g * YY * ⟪F, x 3 - x 4⟫ + (a - h) * YY * ⟪F, F⟫ -
      sig * (g * wY + fY) := by
    have h0_eq : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by
      rw [LtN.ha, LtN.hb, LtN.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hz_eq : g * (z * YY) = (g * b + e * (a - h)) * YY - sig := by
      have hz_mul : z * YY = ⟪x 0 - x 1, x 5 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
      have hd : ⟪x 0 - x 1, x 5 - x 1⟫ = -a * nu + b * YY + h * vY := by
        calc ⟪x 0 - x 1, x 5 - x 1⟫
            = ⟪(-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1), x 5 - x 1⟫ := by rw [h0_eq]
          _ = -a * nu + b * YY + h * vY := by
              rw [inner_add_left, inner_add_left, real_inner_smul_left (r := -a),
                  real_inner_smul_left (r := b), real_inner_smul_left (r := h)]
      rw [hz_mul, hd]; dsimp only [sig, fY, wY]; ring
    have hcoef : g * (b - z) + e * (a - h) = sig / YY := by
      rw [eq_div_iff hYY.ne']; linarith [hz_eq]
    have hgVh : g • (h • V) =
        (h * g) • (x 3 - x 4) - (a - h) • F + (sig / YY) • (x 5 - x 1) := by
      rw [hhV_eq, h0_eq, ← hcoef]; dsimp only [F]; module
    have hFY' : ⟪F, x 5 - x 1⟫ = fY := by
      dsimp only [F, fY, nu, YY]; rw [inner_add_left, real_inner_smul_left (r := g),
        real_inner_smul_left (r := e)]
    have hVP_le : ⟪x 3 - x 4, V⟫ ≤ -⟪x 4 - x 1, V⟫ := by
      have : x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) := by module
      rw [this, inner_sub_left]; linarith only [hZV]
    have hgXV : g * ⟪x 4 - x 1, V⟫ = ⟪F, V⟫ := by
      rw [show F = g • (x 4 - x 1) + e • (x 5 - x 1) from rfl, inner_add_left,
          real_inner_smul_left (r := g), real_inner_smul_left (r := e),
          real_inner_comm V (x 5 - x 1), hVY]; ring
    have h1' : g * h * ⟪x 3 - x 4, V⟫ =
        h * g * ⟪x 3 - x 4, x 3 - x 4⟫ - (a - h) * ⟪F, x 3 - x 4⟫ + (sig / YY) * wY := by
      have hstep : g * h * ⟪x 3 - x 4, V⟫ = ⟪x 3 - x 4, g • (h • V)⟫ := by
        rw [real_inner_smul_right (r := g), real_inner_smul_right (r := h)]; ring
      rw [hstep, hgVh, inner_add_right, inner_sub_right,
          real_inner_smul_right (r := h * g), real_inner_smul_right (r := a - h),
          real_inner_smul_right (r := sig / YY),
          real_inner_comm F (x 3 - x 4), real_inner_comm (x 5 - x 1) (x 3 - x 4), ← hw_eq]
    have h2' : g * h * ⟪F, V⟫ =
        h * g * ⟪F, x 3 - x 4⟫ - (a - h) * ⟪F, F⟫ + (sig / YY) * fY := by
      have hstep : g * h * ⟪F, V⟫ = ⟪F, g • (h • V)⟫ := by
        rw [real_inner_smul_right (r := g), real_inner_smul_right (r := h)]; ring
      rw [hstep, hgVh, inner_add_right, inner_sub_right,
          real_inner_smul_right (r := h * g), real_inner_smul_right (r := a - h),
          real_inner_smul_right (r := sig / YY), hFY']
    have h3' : g * h * ⟪x 3 - x 4, V⟫ ≤ -h * ⟪F, V⟫ := by
      rw [← hgXV]
      have := mul_le_mul_of_nonneg_left hVP_le (mul_pos hg H.hh).le; linarith only [this]
    have h4' : g * (g * h * ⟪x 3 - x 4, V⟫) ≤ -(g * h * ⟪F, V⟫) := by
      have := mul_le_mul_of_nonneg_left h3' hg.le; linarith only [this]
    have h5' := mul_le_mul_of_nonneg_right h4' hYY.le
    rw [h1', h2'] at h5'
    have hcan1 : sig / YY * wY * YY = sig * wY := by field_simp [hYY.ne']
    have hcan2 : sig / YY * fY * YY = sig * fY := by field_simp [hYY.ne']
    have h5'' : g * (g * h * YY * ⟪x 3 - x 4, x 3 - x 4⟫) -
        g * (a - h) * YY * ⟪F, x 3 - x 4⟫ + g * sig * wY ≤
        -(h * g * YY * ⟪F, x 3 - x 4⟫) + (a - h) * YY * ⟪F, F⟫ - sig * fY := by
      simp only [add_mul, sub_mul, mul_add, mul_sub] at h5'
      have hc1 : g * (sig / YY * wY * YY) = g * sig * wY := by rw [hcan1]; ring
      linarith only [hcan2, h5', hc1]
    linarith only [h5'']
  -- Far.row_D gives (10) for k < 1: ⟪F, F⟫ ≤ (2k-1) ⟪F, P⟫ + k(1-k) ⟪P, P⟫
  have h10' : ⟪F, F⟫ ≤ (2 * k - 1) * ⟪F, x 3 - x 4⟫ + k * (1 - k) * ⟪x 3 - x 4, x 3 - x 4⟫ := by
    have hBD : 0 < ⟪x 4 - x 6, x 2 - x 3⟫ := by
      have hQ_eq : QQ x h k = (-K) • (x 4 - x 1) + H' • (x 5 - x 1) := by
        unfold QQ; dsimp only [K, H']; rw [LtN.ha, LtN.hb, LtN.hh, LtN.hc, LtN.he, LtN.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
        simp only [nfP]; module
      have hd : ⟪x 2 - x 3, QQ x h k⟫ = -K * ⟪x 2 - x 3, x 4 - x 1⟫ + H' * ⟪x 2 - x 3, x 5 - x 1⟫ := by
        rw [hQ_eq, inner_add_right, real_inner_smul_right (r := -K), real_inner_smul_right (r := H')]
      have hH_pos : 0 < H' := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
      have hDX : ⟪x 2 - x 3, x 4 - x 1⟫ < 0 :=
        neg_of_mul_neg_right (by linarith [mul_neg_of_pos_of_neg hH_pos hDY]) H.x0F4.le
      have hB_eq : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by
        rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      rw [real_inner_comm (x 2 - x 3) (x 4 - x 6), hB_eq, inner_sub_right,
          real_inner_smul_right (r := 1 - s), real_inner_smul_right (r := t)]
      linarith [mul_pos_of_neg_of_neg (by linarith : 1 - s < 0) hDX, mul_neg_of_pos_of_neg H.ht hDY]
    have hCD : 0 < ⟪x 5 - x 6, x 2 - x 3⟫ := by
      have hQ_eq : QQ x h k = (-K) • (x 4 - x 1) + H' • (x 5 - x 1) := by
        unfold QQ; dsimp only [K, H']; rw [LtN.ha, LtN.hb, LtN.hh, LtN.hc, LtN.he, LtN.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
        simp only [nfP]; module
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
    have h24_le : ⟪x 2 - x 4, x 2 - x 3⟫ ≤ 0 := by
      by_contra h24; push Not at h24
      have hQ_eq : QQ x h k = (-K) • (x 4 - x 1) + H' • (x 5 - x 1) := by
        unfold QQ; dsimp only [K, H']; rw [LtN.ha, LtN.hb, LtN.hh, LtN.hc, LtN.he, LtN.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
        simp only [nfP]; module
      have hd : ⟪x 2 - x 3, QQ x h k⟫ = -K * ⟪x 2 - x 3, x 4 - x 1⟫ + H' * ⟪x 2 - x 3, x 5 - x 1⟫ := by
        rw [hQ_eq, inner_add_right, real_inner_smul_right (r := -K), real_inner_smul_right (r := H')]
      have hH_pos : 0 < H' := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
      have hDX : ⟪x 4 - x 1, x 2 - x 3⟫ < 0 := by
        rw [real_inner_comm (x 2 - x 3) (x 4 - x 1)]
        exact neg_of_mul_neg_right (by linarith [mul_neg_of_pos_of_neg hH_pos hDY]) H.x0F4.le
      have hYI : ⟪x 5 - x 1, x 2 - x 3⟫ < 0 := by
        rw [real_inner_comm (x 2 - x 3) (x 5 - x 1)]; exact hDY
      have hH_lt_k : H' < k := by
        have : g * (k - H') = k * m1 + e * (K - h) := by dsimp only [m1, H', K, g]; ring
        have : 0 < g * (k - H') := by linarith [mul_pos H.hk hm1_pos, mul_pos H.he (sub_pos.2 hKh)]
        linarith [pos_of_mul_pos_right this hg.le]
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
        have ht2 := mul_pos (sub_pos.2 hKh) (neg_pos.2 hDX)
        have ht3 := mul_pos (sub_pos.2 hH_lt_k) (neg_pos.2 hYI)
        exact pos_of_mul_pos_right (by linarith : 0 < k * ⟪x 0 - x 5, x 2 - x 3⟫) H.hk.le
      have hle := Far.row_D N hN LtN hg hJ' hk1 hBD hCD h05D
      linarith only [h24, hle]
    have hD_eq : x 2 - x 3 = -F - (1 - k) • (x 3 - x 4) := by
      dsimp only [F, g]; rw [LtN.hc, LtN.he, LtN.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hAX : x 2 - x 4 = k • (x 3 - x 4) - F := by
      dsimp only [F, g]; rw [LtN.hc, LtN.he, LtN.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hhd : ⟪x 2 - x 4, x 2 - x 3⟫ =
        ⟪F, F⟫ - (2 * k - 1) * ⟪F, x 3 - x 4⟫ - k * (1 - k) * ⟪x 3 - x 4, x 3 - x 4⟫ := by
      rw [hAX, hD_eq, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_neg_right, inner_neg_right,
          real_inner_smul_left (r := k), real_inner_smul_right (r := 1 - k),
          real_inner_smul_right (r := 1 - k), real_inner_smul_left (r := k),
          real_inner_comm F (x 3 - x 4)]; ring
    rw [hhd] at h24_le; linarith only [h24_le]
  -- Combine (9) and (10) → (11): N0 * n ≤ N1 * d
  set n := ⟪F, F⟫ / (g * g * wY)
  set d := ⟪F, x 3 - x 4⟫ / (g * wY)
  set x_ := fY / (g * YY)
  set w_ := wY / YY
  set r := x_ / w_
  have hw_pos : 0 < w_ := div_pos hwY_pos hYY
  have hx_pos : 0 < x_ := div_pos hfY_pos (mul_pos hg hYY)
  have hr_eq : r * w_ = x_ := div_mul_cancel₀ _ hw_pos.ne'
  have hnn_le : n ≤ NN * d := by
    have h9' : h * YY * g * g * ⟪x 3 - x 4, x 3 - x 4⟫ ≤
        (a - 2 * h) * g * YY * ⟪F, x 3 - x 4⟫ + (a - h) * YY * ⟪F, F⟫ := by
      have : 0 ≤ sig * (g * wY + fY) := mul_nonneg hsig_nn (add_pos (mul_pos hg hwY_pos) hfY_pos).le
      linarith [h9]
    have hk1k : 0 ≤ k * (1 - k) := mul_nonneg H.hk.le (sub_pos.2 hk1).le
    have hcomb : h * g * g * YY * N0 * n ≤ h * g * g * YY * N1 * d := by
      have h10m := mul_le_mul_of_nonneg_left h10' (mul_pos (mul_pos H.hh hg) (mul_pos hg hYY)).le
      have h9m := mul_le_mul_of_nonneg_left h9' hk1k
      have hdn : n * (g * g * wY) = ⟪F, F⟫ := div_mul_cancel₀ _ (mul_pos (mul_pos hg hg) hwY_pos).ne'
      have hdd : d * (g * wY) = ⟪F, x 3 - x 4⟫ := div_mul_cancel₀ _ (mul_pos hg hwY_pos).ne'
      have hN0_eq : h * N0 = h * g * g - k * (1 - k) * (a - h) := by
        dsimp only [N0, L]; field_simp [H.hh.ne']
      have hN1_eq : h * N1 = h * (2 * k - 1) * g + k * (1 - k) * (a - 2 * h) := by
        dsimp only [N1, L]; field_simp [H.hh.ne']; ring
      have hfinal : h * N0 * ⟪F, F⟫ ≤ h * N1 * g * ⟪F, x 3 - x 4⟫ := by
        rw [hN0_eq, hN1_eq]
        have hstep : h * g * g * YY * ⟪F, F⟫ ≤
            h * g * g * YY * (2 * k - 1) * ⟪F, x 3 - x 4⟫ +
            k * (1 - k) * ((a - 2 * h) * g * YY * ⟪F, x 3 - x 4⟫ + (a - h) * YY * ⟪F, F⟫) := by
          linarith only [h10m, h9m]
        exact le_of_mul_le_mul_left (by linarith only [h10m, h9m]) hYY
      have hmul := mul_le_mul_of_nonneg_left hfinal hYY.le
      rw [← hdn, ← hdd] at hmul
      exact le_of_mul_le_mul_right (by linarith : h * g * g * YY * N0 * n * wY ≤
        h * g * g * YY * N1 * d * wY) hwY_pos
    have hfac : 0 < h * g * g * YY := mul_pos (mul_pos (mul_pos H.hh hg) hg) hYY
    rw [show NN * d = N1 * d / N0 by dsimp only [NN]; ring, le_div_iff₀ hN0_pos]
    have hfac2 : h * g * g * YY * (n * N0) ≤ h * g * g * YY * (N1 * d) := by linarith only [hcomb]
    exact le_of_mul_le_mul_left hfac2 hfac
  -- Common bounds: r ≥ 1/L, mu + f ≤ d, x_ + w_ ≤ beta:
  have hL_pos : 0 < L := div_pos (sub_pos.2 hha) H.hh
  have hr_ge : 1 / L ≤ r := by
    rw [show 1 / L = h / (a - h) by dsimp only [L]; field_simp [H.hh.ne', (sub_pos.2 hha).ne']]
    rw [div_le_div_iff₀ (sub_pos.2 hha) hw_pos]
    dsimp only [x_, w_]
    rw [show h * (wY / YY) = h * wY / YY by ring,
        show fY / (g * YY) * (a - h) = (a - h) * fY / (g * YY) by ring,
        div_le_div_iff₀ hYY (mul_pos hg hYY)]
    have hmul := mul_le_mul_of_nonneg_right hsig_nn hYY.le
    linarith only [hmul]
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
    have hraw : (g * (1 - t) + e * s) * wY ≤ s * ⟪F, x 3 - x 4⟫ := by linarith only [hgC, hsF]
    dsimp only [mu, f, d]
    rw [show (1 - t) / s + e / g = (g * (1 - t) + e * s) / (s * g) by field_simp [H.hs.ne', hg.ne']]
    rw [div_le_div_iff₀ (mul_pos H.hs hg) (mul_pos hg hwY_pos)]
    have hmul := mul_le_mul_of_nonneg_right hraw hg.le; linarith only [hmul]
  have h8 : x_ + w_ ≤ beta := by
    dsimp only [x_, w_, beta, fY, wY, f]
    have : (g * nu + e * YY) / (g * YY) + (vY - nu) / YY = vY / YY + e / g := by
      field_simp [hg.ne', hYY.ne']; ring
    rw [this]
    have hvb : vY / YY ≤ b / a := by rw [div_le_div_iff₀ hYY H.ha]; linarith only [hv_le]
    linarith only [hvb]
  -- Split on nu ≤ 0 vs nu > 0:
  rcases le_or_gt nu 0 with hnu_le | hnu_gt
  · -- Negative branch: rowW at -X gives Δ(μ+f) ≤ f * Z0 / L
    have hY_nX : 0 ≤ ⟪x 5 - x 1, (0 : ℝ) • (x 5 - x 1) - (1 : ℝ) • (x 4 - x 1)⟫ := by
      simp only [zero_smul, one_smul, zero_sub, inner_neg_right, real_inner_comm (x 4 - x 1) (x 5 - x 1)]
      linarith only [hnu_le]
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
      linarith only [hXP, hXX, hZX]
    have hAX_le : ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0 := by
      have hw := Wall14N.rowW N hN LtN H hs hg h1 hq.le hLpos one_pos le_rfl (by linarith only [ht]) hY_nX hX_nX hZ_nX
      simp only [zero_smul, one_smul, zero_sub, inner_neg_right] at hw; linarith only [hw]
    have h12 : k * d - (g - 1) * n ≤ f * (k - (g - 1) * r) := by
      have hA_eq : g • (x 2 - x 1) = (k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1) := by
        dsimp only [F, g]; rw [LtN.hc, LtN.he, LtN.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have hgX : g • (x 4 - x 1) = F - e • (x 5 - x 1) := by dsimp only [F]; module
      have hd : g * g * ⟪x 2 - x 1, x 4 - x 1⟫ =
          k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫ - e * fY - e * (k * g * wY - (g - 1) * fY - e * YY) := by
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
        exact mul_nonneg H.he.le (mul_nonneg_of_nonpos_of_nonpos (by linarith only [hk1, hq, hJ]) hnu_le)
      have hraw : k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫ ≤ e * (k * g * wY - (g - 1) * fY) := by
        linarith only [hd, hnp, hfe]
      have hdn : n * (g * g * wY) = ⟪F, F⟫ := div_mul_cancel₀ _ (mul_pos (mul_pos hg hg) hwY_pos).ne'
      have hdd : d * (g * wY) = ⟪F, x 3 - x 4⟫ := div_mul_cancel₀ _ (mul_pos hg hwY_pos).ne'
      have hdr : f * (k - (g - 1) * r) = e * (k * g * wY - (g - 1) * fY) / (g * g * wY) := by
        dsimp only [f, r, x_, w_]; field_simp [hg.ne', hYY.ne', hwY_pos.ne']
      rw [hdr, le_div_iff₀ (mul_pos (mul_pos hg hg) hwY_pos)]
      rw [← hdn, ← hdd] at hraw; linarith only [hraw]
    have hD_le : Del * d ≤ f * (k - (g - 1) * r) := by
      have : (g - 1) * n ≤ (g - 1) * (NN * d) := mul_le_mul_of_nonneg_left hnn_le (by linarith only [hck])
      dsimp only [Del]; linarith only [h12, this]
    have hf_ub : f * (k - (g - 1) * r) ≤ f * Z0 / L := by
      have hZ_id : k - (g - 1) / L = Z0 / L := by
        have hkL : k * L = g + Z0 - 1 := by dsimp only [L, Z0, K, g]; field_simp [H.hh.ne']; ring
        field_simp [hL_pos.ne']; linarith only [hkL]
      have h1' : (g - 1) / L ≤ (g - 1) * r := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hr_ge (by linarith only [hck])
      have h2' : f * (k - (g - 1) * r) ≤ f * (k - (g - 1) / L) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1']) (div_pos H.he hg).le
      rw [hZ_id, show f * (Z0 / L) = f * Z0 / L by ring] at h2'; exact h2'
    have hdm : Del * (mu + f) ≤ Del * d := mul_le_mul_of_nonneg_left hd_ge_muf hDel_pos.le
    linarith only [hneg_test, hD_le, hf_ub, hdm]
  · -- Positive branch: rowW gives c > k * s and 4(g-1) Δ (μ+f) ≤ β k^2
    set qv := nu • (x 5 - x 1) - YY • (x 4 - x 1)
    have hs_nu_lt : s * nu < (1 - t) * YY := by
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [LtN.hs, LtN.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hd : ⟪x 5 - x 6, x 5 - x 1⟫ = -s * nu + (1 - t) * YY := by
        rw [hC_eq, inner_add_left, real_inner_smul_left (r := -s), real_inner_smul_left (r := 1 - t)]
      linarith only [hCY, hd]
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
      linarith only [hpos, hd]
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
    have hrowW : 0 ≤ ⟪x 2 - x 1, qv⟫ :=
      Wall14N.rowW N hN LtN H hs hg h1 hq.le hLpos hYY hnu_gt.le hs_nu_lt (by rw [hY_qv]) hX_qv hZ_qv
    have hcks : k * s < c := by
      by_contra hle; push Not at hle
      have hA_eq : x 2 - x 1 = k • (x 3 - x 6) + (k * s - c) • (x 4 - x 1) + (k * t - e) • (x 5 - x 1) := by
        rw [LtN.hc, LtN.he, LtN.hk, LtN.hs, LtN.ht, N.x1, N.x2, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hd : ⟪x 2 - x 1, qv⟫ =
          k * ⟪x 3 - x 6, qv⟫ + (k * s - c) * ⟪x 4 - x 1, qv⟫ + (k * t - e) * ⟪x 5 - x 1, qv⟫ := by
        rw [hA_eq, inner_add_left, inner_add_left, real_inner_smul_left (r := k),
            real_inner_smul_left (r := k * s - c), real_inner_smul_left (r := k * t - e)]
      rw [hd, hY_qv] at hrowW
      linarith [mul_neg_of_pos_of_neg H.hk hU_qv, mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ k * s - c) hX_qv.le]
    have hbeta_ineq : beta * k ^ 2 < 4 * (g - 1) * Del * (mu + f) := by
      rcases hpos_test with hle | hlt
      · exfalso; linarith only [hcks, hle]
      · exact hlt
    have hg1_pos : 0 < g - 1 := by
      have : k < k * s := lt_mul_of_one_lt_right H.hk hs
      dsimp only [g]; linarith only [hcks, this]
    have h12 : Del * d ≤ (k - (g - 1) * r) * x_ := by
      have hA_eq : g • (x 2 - x 1) = (k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1) := by
        dsimp only [F, g]; rw [LtN.hc, LtN.he, LtN.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have hgqv : g • qv = fY • (x 5 - x 1) - YY • F := by dsimp only [qv, fY, F]; module
      have hFY : ⟪F, x 5 - x 1⟫ = fY := by
        dsimp only [F, fY, nu, YY]; rw [inner_add_left, real_inner_smul_left (r := g),
          real_inner_smul_left (r := e)]
      have hl : ⟪(k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1), x 5 - x 1⟫ =
          k * g * wY - (g - 1) * fY - e * YY := by
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left (r := k * g),
            real_inner_smul_left (r := g - 1), real_inner_smul_left (r := e),
            real_inner_comm (x 5 - x 1) (x 3 - x 4), ← hw_eq, hFY]
      have hr : ⟪(k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1), F⟫ =
          k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫ - e * fY := by
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left (r := k * g),
            real_inner_smul_left (r := g - 1), real_inner_smul_left (r := e),
            real_inner_comm F (x 3 - x 4), real_inner_comm F (x 5 - x 1), hFY]
      have hd : g * g * ⟪x 2 - x 1, qv⟫ =
          fY * (k * g * wY - (g - 1) * fY - e * YY) - YY * (k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫ - e * fY) := by
        calc g * g * ⟪x 2 - x 1, qv⟫ = ⟪g • (x 2 - x 1), g • qv⟫ := by
              rw [real_inner_smul_left, real_inner_smul_right]; ring
          _ = ⟪(k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1), fY • (x 5 - x 1) - YY • F⟫ := by
              rw [hA_eq, hgqv]
          _ = fY * ⟪(k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1), x 5 - x 1⟫ -
                YY * ⟪(k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1), F⟫ := by
              rw [inner_sub_right, real_inner_smul_right (r := fY), real_inner_smul_right (r := YY)]
          _ = _ := by rw [hl, hr]
      have hnn : 0 ≤ g * g * ⟪x 2 - x 1, qv⟫ := mul_nonneg (mul_pos hg hg).le hrowW
      have hraw : YY * (k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫) ≤
          fY * (k * g * wY - (g - 1) * fY) := by linarith only [hd, hnn]
      have hdn : n * (g * g * wY) = ⟪F, F⟫ := div_mul_cancel₀ _ (mul_pos (mul_pos hg hg) hwY_pos).ne'
      have hdd : d * (g * wY) = ⟪F, x 3 - x 4⟫ := div_mul_cancel₀ _ (mul_pos hg hwY_pos).ne'
      have hlin : k * d - (g - 1) * n ≤ (k - (g - 1) * r) * x_ := by
        have hreq : (k - (g - 1) * r) * x_ = fY * (k * g * wY - (g - 1) * fY) / (g * g * YY * wY) := by
          dsimp only [r, x_, w_]; field_simp [hg.ne', hYY.ne', hwY_pos.ne']
        rw [hreq, le_div_iff₀ (mul_pos (mul_pos (mul_pos hg hg) hYY) hwY_pos)]
        rw [← hdn, ← hdd] at hraw
        calc (k * d - (g - 1) * n) * (g * g * YY * wY)
            = YY * (k * g * (d * (g * wY)) - (g - 1) * (n * (g * g * wY))) := by ring
          _ ≤ fY * (k * g * wY - (g - 1) * fY) := hraw
      have : (g - 1) * n ≤ (g - 1) * (NN * d) := mul_le_mul_of_nonneg_left hnn_le hg1_pos.le
      dsimp only [Del]; linarith only [hlin, this]
    have hr_pos : 0 < r := div_pos hx_pos hw_pos
    have hkr_pos : 0 < k - (g - 1) * r := by
      have : 0 < Del * d := mul_pos hDel_pos (lt_of_lt_of_le (add_pos (div_pos (sub_pos.2 ht) H.hs) (div_pos H.he hg)) hd_ge_muf)
      exact pos_of_mul_pos_left (lt_of_lt_of_le this h12) hx_pos.le
    have hx_ub : (1 + r) * x_ ≤ beta * r := by
      have h1' : (1 + r) * w_ ≤ beta := by
        have : (1 + r) * w_ = x_ + w_ := by linarith [hr_eq]
        linarith only [hr_eq, h8]
      have h2' := mul_le_mul_of_nonneg_right h1' hr_pos.le
      have h3' : (1 + r) * w_ * r = (1 + r) * x_ := by rw [← hr_eq]; ring
      linarith only [h2', h3']
    have hx_le : x_ ≤ beta * r := by
      have : x_ ≤ (1 + r) * x_ := by linarith [mul_pos hr_pos hx_pos]
      linarith only [hx_ub, this]
    have hquad : 4 * (g - 1) * (r * (k - (g - 1) * r)) ≤ k ^ 2 := by
      have : k ^ 2 - 4 * (g - 1) * (r * (k - (g - 1) * r)) = (2 * (g - 1) * r - k) ^ 2 := by ring
      linarith [sq_nonneg (2 * (g - 1) * r - k)]
    have hbeta_pos : 0 < beta := add_pos (div_pos H.hb H.ha) (div_pos H.he hg)
    have h1' : 4 * (g - 1) * (Del * (mu + f)) ≤ 4 * (g - 1) * ((k - (g - 1) * r) * x_) := by
      have hdm : Del * (mu + f) ≤ Del * d := mul_le_mul_of_nonneg_left hd_ge_muf hDel_pos.le
      exact mul_le_mul_of_nonneg_left (by linarith only [h12, hdm]) (by linarith only [hck])
    have h2' : 4 * (g - 1) * ((k - (g - 1) * r) * x_) ≤
        4 * (g - 1) * (r * (k - (g - 1) * r)) * beta := by
      have := mul_le_mul_of_nonneg_left hx_le (mul_pos (by linarith : 0 < 4 * (g - 1)) hkr_pos).le
      linarith only [this]
    have h3' : 4 * (g - 1) * (r * (k - (g - 1) * r)) * beta ≤ beta * k ^ 2 := by
      have := mul_le_mul_of_nonneg_right hquad hbeta_pos.le; linarith only [hbeta_ineq, h1', h2', this]
    linarith only [hbeta_ineq, h1', h2', h3']

end Minimality.H29.Wall17
