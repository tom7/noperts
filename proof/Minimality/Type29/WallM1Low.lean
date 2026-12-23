module

public import Minimality.Type29.PerpV

/-!
# Type 29: the tie `m1 = 0` with `k < 1` on the main side (off-main audit piece P4, 12-21)

On `m1 = (1+c-k)(1-b) - (a-h)e = 0` (so `delta = tau = 0` in Astra `A202`'s letters) five rows hold
without any `m1 ≠ 0` guard:

* `rowsT` (rim 0143 at `T`; its guard is `m1 ≤ 0`): at `m1 = 0`, `T = g (x0 - x5)`, so `Y.E < 0`
  for `E = x0 - x5`, `Y = x5 - x1`;
* `rowE_tie` (`(aX - bY).E ≥ 0`): `PerpV.rowE_local` with a lex tilt `x4 - x0` for the facets 4, 6
  (edge-on at `m1 = 0`, resp. at `K = h`);
* `E.P ≥ 0`, `(O-A).P ≥ 0` (the P-exchange of `CoreRows`) and `D.Q ≥ 0` (`Transport.endgame`).

In the frame `G = g X + e Y`, `P = x3 - x4`, `Y` these are five linear inequalities in the Gram
entries `G.G, G.P, G.Y, P.Y, P.P`, and the exact identity (`tie_alg`)

  `K F1 + a(a-h) F5 + a(gh+(a-h)(1-k)) (h F4 + (k-h) F3) - h(ae(1-k)+cg+hce) FD
     = -g a (k-h)(hc + a(1-k)) P.Y + m1 Z`

with `P.Y > 0` gives the contradiction.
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

namespace Minimality.H29.WallM1Low

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **`WallM1LowN`**: no main-side point off `tc = se` on the tie `m1 = 0` with `k < 1`. -/
def WallM1LowN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) = (-N.a0 - N.h0) * -N.b2 →
  N.h2 < 1 → False

/-- The scalar core: five linear rows in the Gram entries of `G, P, Y` are infeasible. -/
theorem tie_alg {a b h c e k NN MM XG W LL : ℝ} (ha : 0 < a) (hha : h < a) (hh : 0 < h) (he : 0 < e)
    (hc : 0 < c) (hk1 : k < 1) (hhk : h < k) (hg : 0 < 1 + c - k) (hK : 0 < k * a - h * c)
    (hm1 : (1 + c - k) * (1 - b) - e * (a - h) = 0) (hW : 0 < W)
    (F1 : 0 ≤ a * ((1 + c - k) * h * MM - (a - h) * NN - e * ((1 + c - k) * h * W - (a - h) * XG)) -
      b * (1 + c - k) * ((1 + c - k) * h * W - (a - h) * XG))
    (FD : (1 + c - k) * h * W - (a - h) * XG ≤ 0)
    (F3 : 0 ≤ (1 + c - k) * h * LL - (a - h) * MM)
    (F4 : 0 ≤ (c - a + h - k) * (MM - e * W) + (1 + c - k) * (b + e) * W + (1 + c - k) * (h - k) * LL)
    (F5 : 0 ≤ (1 - k) * (k * a - h * c) * MM + (k * a - h * c) * NN -
      (1 - k) * ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * W -
      ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * XG) : False := by
  have hlp : 0 ≤ a * (a - h) := mul_nonneg ha.le (sub_pos.2 hha).le
  have hcc : 0 ≤ a * ((1 + c - k) * h + (a - h) * (1 - k)) :=
    mul_nonneg ha.le (add_nonneg (mul_pos hg hh).le (mul_nonneg (sub_pos.2 hha).le (by linarith)))
  have hmu : 0 ≤ h * (a * e * (1 - k) + c * (1 + c - k) + h * c * e) := by
    have : 0 ≤ a * e * (1 - k) := mul_nonneg (mul_pos ha he).le (by linarith)
    have : 0 ≤ c * (1 + c - k) := (mul_pos hc hg).le
    have : 0 ≤ h * c * e := (mul_pos (mul_pos hh hc) he).le
    exact mul_nonneg hh.le (by linarith)
  have hpos : 0 < (1 + c - k) * a * (k - h) * (h * c + a * (1 - k)) * W :=
    mul_pos (mul_pos (mul_pos (mul_pos hg ha) (sub_pos.2 hhk))
      (add_pos (mul_pos hh hc) (mul_pos ha (by linarith)))) hW
  have hz := mul_eq_zero_of_left hm1
    ((k * a - h * c) * ((1 + c - k) * h * W - (a - h) * XG) + a * (a - h) * k * ((1 - k) * W + XG) -
      a * ((1 + c - k) * h + (a - h) * (1 - k)) * h * W)
  linarith only [hz, hpos, mul_nonneg hK.le F1, mul_nonneg hlp F5, mul_nonneg (mul_nonneg hcc hh.le) F4,
    mul_nonneg (mul_nonneg hcc (sub_pos.2 hhk).le) F3, mul_nonneg hmu (neg_nonneg.2 FD)]

/-- Copy of `PerpV.rimM0143_local` (private there). -/
theorem rimM0143_tie (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (hU : ∀ t ∈ ({0, 2, 4, 6} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v1⟫)
    (hDn : ∀ t ∈ ({1, 3, 5, 7, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v1⟫)
    (z41 : ⟪x 4, v0⟫ < ⟪x 1, v0⟫)
    (hz : ⟪x 1, v0⟫ < ⟪x 0, v0⟫ ∨ ⟪x 3, v0⟫ < ⟪x 0, v0⟫) : False := by
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr4, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 4) (by norm_num)
    (c := (![0, 1, 4, 3] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 3] : Fin 4 → Fin 7) := by decide
        exact h) (U := {0, 2, 4, 6}) (Dn := {1, 3, 5, 7, 8})
    (by unfold S0xCycUD; decide) v0 v1 0
    (fun m hm => (hU m hm).imp id (fun ⟨h0, h1⟩ => ⟨h0, Or.inl h1⟩))
    (fun m hm => (hDn m hm).imp id (fun ⟨h0, h1⟩ => ⟨h0, Or.inl h1⟩))
  have hcase : i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3 := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
    simp at b1 b2 b3 b4
    rcases hz with h01 | h03 <;> linarith

/-- Copy of `PerpV.rimM01463_local` (private there). -/
theorem rimM01463_tie (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (hU : ∀ t ∈ ({0, 2, 4, 6, 7} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v1⟫)
    (hDn : ∀ t ∈ ({1, 3, 5, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v1⟫)
    (z41 : ⟪x 4, v0⟫ < ⟪x 1, v0⟫)
    (z64 : ⟪x 6, v0⟫ < ⟪x 4, v0⟫)
    (hz : ⟪x 1, v0⟫ < ⟪x 0, v0⟫ ∨ ⟪x 3, v0⟫ < ⟪x 0, v0⟫) : False := by
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 5) (by norm_num)
    (c := (![0, 1, 4, 6, 3] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 6, 3] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 2, 4, 6, 7}) (Dn := {1, 3, 5, 8})
    (by unfold S0xCycUD; decide) v0 v1 0
    (fun m hm => (hU m hm).imp id (fun ⟨h0, h1⟩ => ⟨h0, Or.inl h1⟩))
    (fun m hm => (hDn m hm).imp id (fun ⟨h0, h1⟩ => ⟨h0, Or.inl h1⟩))
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
      simp at b1 b2 b3 b4
      rcases hz with h01 | h03 <;> linarith

/-- `PerpV.rowE_local` with the closed guards `h e ≤ k (1-b)` and `0 ≤ m1`: the facets 4 and 6 may be
    edge-on at the view `x0 - x5`; the secondary direction `x4 - x0` faces them strictly. -/
theorem rowE_tie (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hha : h < a) (hg : 0 < 1 + c - k)
    (hs : 0 ≤ s - 1) (ht : 0 < t)
    (g4 : h * e ≤ k * (1 - b)) (g6 : 0 ≤ (1 + c - k) * (1 - b) - e * (a - h))
    (h5 : ⟪x 5 - x 1, x 0 - x 5⟫ < 0) :
    0 ≤ ⟪x 4 - x 1, x 0 - x 5⟫ ∨ ⟪x 0 - x 1, x 0 - x 5⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 0, x 0 - x 5⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h4, h03⟩ := hcon
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun hlex => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj hlex)
  have hD : 0 < N.D ^ 2 := stageG_D2pos N
  have eW : x 0 - x 5 = Y N a (1 - b) (-h) := by
    simp only [Y]; rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have eV : x 4 - x 0 = Y N (-(1 + a)) b h := by
    simp only [Y]; rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have F := fun i => inner_N_Y L a (1 - b) (-h) i
  rw [← eW] at F
  have F' := fun i => inner_N_Y L (-(1 + a)) b h i
  rw [← eV] at F'
  have q4 : 0 < ⟪(s0x_fac29 N.facets).N 4, x 0 - x 5⟫ ∨
      ⟪(s0x_fac29 N.facets).N 4, x 0 - x 5⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 4, x 4 - x 0⟫ := by
    rcases g4.lt_or_eq with g | g
    · left; rw [F 4, ffp_4]; exact mul_pos hD (by linarith)
    · right; constructor
      · rw [F 4, ffp_4]; have : (1 - b) * k - -h * -e = 0 := by linarith
        rw [this, mul_zero]
      · rw [F' 4, ffp_4]; exact mul_pos hD (by nlinarith only [mul_pos H.hb H.hk, mul_pos H.hh H.he])
  have q6 : 0 < ⟪(s0x_fac29 N.facets).N 6, x 0 - x 5⟫ ∨
      ⟪(s0x_fac29 N.facets).N 6, x 0 - x 5⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 6, x 4 - x 0⟫ := by
    rcases g6.lt_or_eq with g | g
    · left; rw [F 6, ffp_6]; exact mul_pos hD (by linarith)
    · right; constructor
      · rw [F 6, ffp_6]; have : (a + -h) * -e + (1 - b) * (1 - -c - k) = 0 := by linarith
        rw [this, mul_zero]
      · rw [F' 6, ffp_6]
        have h1 : 0 < e * (1 + a - h) := mul_pos H.he (by linarith [H.ha])
        have h2 : 0 < b * (1 + c - k) := mul_pos H.hb hg
        exact mul_pos hD (by nlinarith)
  have z41 : ⟪x 4, x 0 - x 5⟫ < ⟪x 1, x 0 - x 5⟫ := by rw [inner_sub_left] at h4; linarith
  have hz : ⟪x 1, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ ∨ ⟪x 3, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ := by
    simp only [inner_sub_left (x _) (x _) (x 0 - x 5)] at h03
    rcases le_or_gt ⟪x 0, x 0 - x 5⟫ ⟪x 1, x 0 - x 5⟫ with h' | h'
    · right; linarith only [h03 (by linarith)]
    · exact Or.inl h'
  rcases lt_or_ge ⟪(s0x_fac29 N.facets).N 7, x 0 - x 5⟫ 0 with n7 | p7
  · exact rimM0143_tie N hn (v0 := x 0 - x 5) (v1 := x 4 - x 0)
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact q4
          | exact q6
          | exact Or.inl (edge_pos _ _ (by decide) (by decide))
          | exact Or.inr ⟨edge_zero _ _ (by decide) (by decide), edge_pos _ _ (by decide) (by decide)⟩)
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl (neg_pos.2 n7)
          | exact Or.inl (neg_pos.2 (edge_neg _ _ (by decide) (by decide)))
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact edge_zero _ _ (by decide) (by decide),
              neg_pos.2 (edge_neg _ _ (by decide) (by decide))⟩) z41 hz
  · have z64 : ⟪x 6, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫ := by
      have e6 : x 6 - x 4 = (s - 1) • (x 4 - x 1) + t • (x 5 - x 1) := by
        rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have f : ⟪x 6 - x 4, x 0 - x 5⟫ =
          (s - 1) * ⟪x 4 - x 1, x 0 - x 5⟫ + t * ⟪x 5 - x 1, x 0 - x 5⟫ := by
        rw [e6, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rw [inner_sub_left (x 6) (x 4)] at f
      linarith [mul_nonneg hs (neg_pos.2 h4).le, mul_pos ht (neg_pos.2 h5)]
    exact rimM01463_tie N hn (v0 := x 0 - x 5) (v1 := x 4 - x 0)
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact q4
          | exact q6
          | exact p7.lt_or_eq.imp id fun h => ⟨h.symm, edge_pos _ _ (by decide) (by decide)⟩
          | exact Or.inl (edge_pos _ _ (by decide) (by decide))
          | exact Or.inr ⟨edge_zero _ _ (by decide) (by decide), edge_pos _ _ (by decide) (by decide)⟩)
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl (neg_pos.2 (edge_neg _ _ (by decide) (by decide)))
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact edge_zero _ _ (by decide) (by decide),
              neg_pos.2 (edge_neg _ _ (by decide) (by decide))⟩) z41 z64 hz

set_option maxHeartbeats 1600000 in
/-- **`wallM1Low_of`**: the tie `m1 = 0` with `k < 1` is empty on the main side off `tc = se`. -/
theorem wallM1Low_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2))) :
    WallM1LowN N := by
  intro hs hq hJ htcse hm1eq hk1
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
  have hordS0 := hOS hs.le hq hJ
  have hck : k ≤ c := hCK hs hq
  have h4' : h * (1 + c) ≤ k * a := hH4 hs hq hJ
  have hu : 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) := hU hs hq hJ
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith) hhk
  have hHM : k * b + h * e < a * e + b * c := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm b k]
  have hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by linarith
  have hLpos : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    nlinarith [mul_pos H.hs (sub_pos.2 hhk)]
  have hg : 0 < 1 + c - k := by linarith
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
  obtain ⟨hYP, -, -, -, -, -⟩ :=
    WallGN.wallGN_signs N hN hD.hOB hD.ha2 hD.hb0 LtN H hG hLpos hq hJ' hUC hhs
  have hm1 : (1 + c - k) * (1 - b) - e * (a - h) = 0 := by linarith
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
        rw [show N.a0 = -a by linarith only [LtN.ha], show N.b0 = b by exact LtN.hb.symm,
            show N.h0 = h by exact LtN.hh.symm, show N.a2 = -c by linarith only [LtN.hc],
            show N.b2 = -e by linarith only [LtN.he], show N.h2 = k by exact LtN.hk.symm]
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
        linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hhk).le h05,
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
    rw [this, hm1, zero_smul, add_zero]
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
      rw [e1, hm1, mul_zero, zero_add]; exact mul_nonneg H.he.le (by linarith)
    by_contra hc'; push Not at hc'
    linarith only [this, mul_pos hg (by linarith only [hc'] : 0 < h * e - k * (1 - b))]
  have hrowE : 0 ≤ a * ⟪x 4 - x 1, x 0 - x 5⟫ - b * ⟪x 5 - x 1, x 0 - x 5⟫ := by
    rcases rowE_tie N hN LtN H hha hg (by linarith) H.ht hg4 hm1.ge hYE with hXE | ⟨hOE', hZE⟩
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
    rw [this, hm1, zero_smul, sub_zero]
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
    rw [c1] at r; linarith
  have F1 : 0 ≤ a * ((1 + c - k) * h * ⟪G, x 3 - x 4⟫ - (a - h) * ⟪G, G⟫ -
      e * ((1 + c - k) * h * ⟪x 3 - x 4, x 5 - x 1⟫ - (a - h) * ⟪G, x 5 - x 1⟫)) -
      b * (1 + c - k) * ((1 + c - k) * h * ⟪x 3 - x 4, x 5 - x 1⟫ - (a - h) * ⟪G, x 5 - x 1⟫) := by
    have r : 0 ≤ a * ⟪(1 + c - k) • (x 4 - x 1), (1 + c - k) • (x 0 - x 5)⟫ -
        b * (1 + c - k) * ⟪Yv, (1 + c - k) • (x 0 - x 5)⟫ := by
      simp only [real_inner_smul_left, real_inner_smul_right]
      nlinarith only [mul_nonneg (mul_self_nonneg (1 + c - k)) hrowE]
    rw [v1, v2] at r
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at r
    rw [c2, c3] at r
    simp only [← hPdef, ← hYdef] at r ⊢
    linarith
  have hW : 0 < ⟪x 3 - x 4, x 5 - x 1⟫ := by rw [← c3]; exact hYP
  exact tie_alg H.ha hha H.hh H.he H.hc hk1 hhk hg H.x0F4 hm1 hW F1 FD F3 F4 F5

end Minimality.H29.WallM1Low
