module

public import Minimality.Type29.Arc6
public import Minimality.Type29.CoreRows
public import Minimality.Type29.WallA185
public import Minimality.Type29.WallH4U
public import Minimality.Type29.Consolidate
public import Minimality.Type29.OrdStrict

/-!
# Type 29: `tau < 1 + f` on the main side with `k < 1` (`WallTauN`, A199 section 1c, referee item G1)

Suppose `vDG3 ≤ 0`.  Along the view `W(u) = (a-h) (g X + e Y) - u P` (`X = x4-x1`, `Y = x5-x1`,
`P = x3-x4`, `g = 1+c-k`, `0 < u < h g`), the nine facets of the `1435` quadrilateral row
have the required signs, so `P . W(u) ≤ 0`; but `u = d m / (m + d L + d)` gives `P . W(u) > 0`.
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

namespace Minimality.H29.WallTau

def V1 (a h c k u : ℝ) : ℝ := -((a - h) * (1 + c - k) + u)
def V2 (a h e : ℝ) : ℝ := -((a - h) * e)

section facets
variable {a b h c e k s t u : ℝ}

lemma fac0 (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk : 0 < k)
    (hha : h < a) (hg : 0 < 1 + c - k) (hK : h < k * a - h * c)
    (hu0 : 0 < u) (hu1 : u < h * (1 + c - k)) :
    ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 0 < 0 := by
  have hid : h * (1 + c - k) * (-(ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 0)) =
      (h * (1 + c - k) - u) * ((a - h) * ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c))) +
      u * ((k * a - h * c) * (b * (1 + c - k) + (a - h) * e)) := by
    rw [ffp_0]; unfold V1 V2; ring
  have p1 : 0 < (h * (1 + c - k) - u) * ((a - h) * ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c))) :=
    mul_pos (sub_pos.mpr hu1) (mul_pos (sub_pos.mpr hha)
      (add_pos (mul_pos hg (add_pos (mul_pos hk hb) (mul_pos hh he)))
        (mul_pos he (hh.trans hK))))
  have p2 : 0 < u * ((k * a - h * c) * (b * (1 + c - k) + (a - h) * e)) :=
    mul_pos hu0 (mul_pos (hh.trans hK) (add_pos (mul_pos hb hg) (mul_pos (sub_pos.mpr hha) he)))
  have : 0 < h * (1 + c - k) * (-(ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 0)) := by rw [hid]; linarith
  have := pos_of_mul_pos_right this (mul_pos hh hg).le
  linarith

lemma fac1 (hh : 0 < h) (hha : h < a) (hu1 : u < h * (1 + c - k)) :
    ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 1 < 0 := by
  have : ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 1 = -((a - h) * (h * (1 + c - k) - u)) := by
    rw [ffp_1]; unfold V1; ring
  rw [this]; have := mul_pos (sub_pos.2 hha) (sub_pos.2 hu1); linarith

lemma fac2 (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e)
    (hha : h < a) (hg : 0 < 1 + c - k) (hk1 : k < 1) (hh1 : h < 1) (hu0 : 0 < u) :
    ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 2 < 0 := by
  have hid : -(ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 2) =
      (a - h) * ((1 - k) * ((1 + c - k) * b + e * (1 - h) + e * a)) +
      u * (b * (1 - k) + e * (1 - h) + a * e + b * c) := by
    rw [ffp_2]; unfold V1 V2; ring
  have p1 : 0 < (a - h) * ((1 - k) * ((1 + c - k) * b + e * (1 - h) + e * a)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by
      have := mul_pos hg hb; have := mul_pos he (sub_pos.2 hh1); have := mul_pos he ha; linarith))
  have p2 : 0 < u * (b * (1 - k) + e * (1 - h) + a * e + b * c) :=
    mul_pos hu0 (by
      have := mul_pos hb (sub_pos.2 hk1); have := mul_pos he (sub_pos.2 hh1)
      have := mul_pos ha he; have := mul_pos hb hc; linarith)
  linarith

lemma fac3 (ha : 0 < a) (hh : 0 < h) (hha : h < a) (hb1 : 0 < 1 - b - h + a) (hu0 : 0 < u)
    (hv : a * e + b * c - b * k + b + c * h - c - h * k + h + k - 1 ≤ 0) :
    ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 3 < 0 := by
  have hid : ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 3 =
      (a - h) * (a * e + b * c - b * k + b + c * h - c - h * k + h + k - 1) - u * (1 - b - h + a) := by
    rw [ffp_3]; unfold V1 V2; ring
  rw [hid]
  nlinarith [mul_nonneg (neg_nonneg.2 hv) (sub_pos.2 hha).le, mul_pos hu0 hb1]

lemma fac4 (he : 0 < e) (hg : 0 < 1 + c - k) (hK : h < k * a - h * c) (hu1 : u < h * (1 + c - k)) :
    ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 4 < 0 := by
  have : ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 4 =
      -(e * ((a - h) * k - u)) := by rw [ffp_4]; unfold V2; ring
  rw [this]
  have : 0 < (a - h) * k - u := by nlinarith
  have := mul_pos he this; linarith

lemma fac6 : ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 6 = 0 := by
  rw [ffp_6]; unfold V1 V2; ring

lemma fac7 (hs1 : 1 < s) (he : 0 < e) (hht : 0 < t) (hha : h < a)
    (hgn1 : 0 < t * (c - k) - (s - 1) * e) :
    0 < ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 7 := by
  have : ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 7 =
      (a - h) * (t * (c - k) - (s - 1) * e + t) := by rw [ffp_7]; unfold V1 V2; ring
  rw [this]; exact mul_pos (by linarith) (by linarith)

lemma fac8 (hs1 : 1 < s) (ht1 : t < 1) (ht0 : 0 < t)
    (hUU : 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)))
    (hu1 : u < h * (1 + c - k)) :
    0 < ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 8 := by
  have : ffp a b h c e k s t (V1 a h c k u) (V2 a h e) u 8 =
      ((1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k))) +
        (h * (1 + c - k) - u) * (s + t - 1) := by rw [ffp_8]; unfold V1 V2; ring
  rw [this]
  have := mul_pos (sub_pos.2 hu1) (by linarith : 0 < s + t - 1)
  linarith

lemma pick_u {m d L : ℝ} (hm : 0 < m) (hd : 0 < d) (hL : 0 ≤ L) :
    ∃ u : ℝ, 0 < u ∧ u < d ∧ d * (m - u * L) = u * (m + d) := by
  have hden : 0 < m + d * L + d := by nlinarith [mul_nonneg hd.le hL]
  refine ⟨d * m / (m + d * L + d), div_pos (mul_pos hd hm) hden, ?_, ?_⟩
  · rw [div_lt_iff₀ hden]; nlinarith [mul_nonneg hd.le hL, mul_pos hd hm]
  · field_simp; ring

end facets

/-- `WallTauN`: `0 < vDG3` on the main side with `k < 1`. -/
def WallTauN {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  N.h2 < 1 →
    0 < vDG3 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2

variable {x : Fin 7 → ℝ³}

/-- `WallTauNT`: `0 < vDG3` on the main side with `k < 1`. -/
def WallTauNT {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  N.h2 < 1 →
    0 < vDG3 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2

set_option maxHeartbeats 1600000 in
theorem wallTau_ofT (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N)
    (hUU : WallH4U.WallUUN N)
    (hK2S : Consolidate.WallK2SNT N) :
    WallTauNT N := by
  intro hs hq hJ hm1ne hk1
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith only [hq]) hhk
  obtain ⟨hgn1, hgn2⟩ := hGN hs hq hJ
  have hK : h < k * a - h * c := (hK2S hs hq hJ hm1ne).1
  have hUU' : 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) := hUU hs hq hJ
  have hck : k < c := by
    have h1' : 0 < (s - 1) * e := mul_pos (sub_pos.2 hs) H.he
    have h2' : 0 < t * (c - k) := by linarith only [hgn1, h1']
    linarith only [pos_of_mul_pos_right h2' H.ht.le]
  have hg : 0 < 1 + c - k := by linarith only [hck]
  by_contra hv
  push Not at hv
  -- glue as in coreRows_ofT
  have hHM : k * b + h * e < a * e + b * c := by
    have := hMH hs.le (by linarith only [hq]) hhk; linarith [mul_comm b k]
  have hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
    have := hOS hs.le hq hJ; linarith
  have hLpos : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    linarith only [hordS, mul_pos H.hs (sub_pos.2 hhk)]
  have h4' : h * (1 + c) ≤ k * a := by linarith only [hK, H.hh]
  have hal : 0 < h * c + a * (1 - k) := add_pos (mul_pos H.hh H.hc) (mul_pos H.ha (sub_pos.2 hk1))
  have hJ' : a * (k - 1) - h * c < 0 := by linarith only [hJ]
  have hG : GuardT a b h c e k s t := ⟨hs, ht, hg, hhk, hha, hHM, hck.le, h4', hal, hUU'⟩
  have hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
    have := Edge34.F8_aux H ht h1 hq; linarith
  have hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
    WallGN.CP_nonpos N hN hD.hOB LtN H hs hhk hha hHM hordS
  obtain ⟨hAC, -⟩ := Transport.rowsC N hN hD.ha2 hD.hb0 LtN H ht hg hLpos hF8
  have hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0 :=
    WallGN.UC_neg N hN hD.hOB hD.hZ LtN H ht hg hLpos hF8 hCP hAC
  obtain ⟨hYP, -⟩ :=
    WallGN.wallGN_signs N hN hD.hOB hD.ha2 hD.hb0 LtN H hG hLpos hq hJ' hUC hgn2.le
  -- M > 0
  have h56 : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by nf29_vec N
  obtain ⟨xP, hxP⟩ : ∃ r, r = ⟪x 4 - x 1, x 3 - x 4⟫ := ⟨_, rfl⟩
  obtain ⟨yP, hyP⟩ : ∃ r, r = ⟪x 5 - x 1, x 3 - x 4⟫ := ⟨_, rfl⟩
  rw [← hyP] at hYP
  have hcp : -s * xP + (1 - t) * yP ≤ 0 := by
    rw [h56, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hxP, ← hyP] at hCP; simpa using hCP
  have hMc : 0 < (1 + c - k) * xP + e * yP := by
    have hs0 : 0 < s := H.hs
    have h1t : 0 < 1 - t := sub_pos.2 ht
    have key : 0 < s * ((1 + c - k) * xP + e * yP) := by
      linarith only [mul_nonneg hg.le (by linarith only [hcp] : 0 ≤ s * xP - (1 - t) * yP),
        mul_pos (mul_pos hg h1t) hYP, mul_pos (mul_pos hs0 H.he) hYP]
    exact pos_of_mul_pos_right key hs0.le
  obtain ⟨u, hu0, hu1, hfin⟩ := pick_u (m := (a - h) * ((1 + c - k) * xP + e * yP)) (d := h * (1 + c - k))
    (L := ⟪x 3 - x 4, x 3 - x 4⟫) (mul_pos (by linarith only [hha]) hMc) (mul_pos H.hh hg) real_inner_self_nonneg
  have hb1 : 0 < 1 - b - h + a := by have := N.t345_0; simp only [a, b, h]; linarith
  -- the view
  have hh1 : h < 1 := hhk.trans hk1
  have hrows := rows1435 N hN (v1 := V1 a h c k u) (v2 := V2 a h e) (v3 := u) (x 1 - x 3) hu0
    (Dn_of_p LtN (Or.inl (fac0 H.ha H.hb H.hh H.hc H.he H.hk hha hg hK hu0 hu1)))
    (Dn_of_p LtN (Or.inl (fac1 H.hh hha hu1)))
    (Dn_of_p LtN (Or.inl (fac2 H.ha H.hb H.hh H.hc H.he hha hg hk1 hh1 hu0)))
    (Dn_of_p LtN (Or.inl (fac3 H.ha H.hh hha hb1 hu0 hv)))
    (Dn_of_p LtN (Or.inl (fac4 H.he hg hK hu1)))
    (Dn_edge (by rw [ff_eq LtN]; exact fac6) (facet_lt (by decide) (by decide)))
    (Up_of_p LtN (Or.inl (fac7 hs H.he H.ht hha hgn1)))
    (Up_of_p LtN (Or.inl (fac8 hs ht H.ht hUU' hu1)))
  obtain ⟨-, -, h34, -⟩ := hrows
  have hW : Y N (V1 a h c k u) (V2 a h e) u =
      (a - h) • ((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1)) - u • (x 3 - x 4) := by
    unfold Y V1 V2; module
  rw [hW] at h34
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right] at h34
  have c34 := real_inner_comm (x 3) (x 4)
  have c14 := real_inner_comm (x 1) (x 4)
  have c13 := real_inner_comm (x 1) (x 3)
  have c15 := real_inner_comm (x 1) (x 5)
  have c35 := real_inner_comm (x 3) (x 5)
  have c45 := real_inner_comm (x 4) (x 5)
  have e1 : (⟪x 3, x 4⟫ - ⟪x 3, x 1⟫) - (⟪x 4, x 4⟫ - ⟪x 4, x 1⟫) = xP := by
    rw [hxP]; simp only [inner_sub_left, inner_sub_right]; linarith
  have e2 : (⟪x 3, x 5⟫ - ⟪x 3, x 1⟫) - (⟪x 4, x 5⟫ - ⟪x 4, x 1⟫) = yP := by
    rw [hyP]; simp only [inner_sub_left, inner_sub_right]; linarith
  have e3 : (⟪x 3, x 3⟫ - ⟪x 3, x 4⟫) - (⟪x 4, x 3⟫ - ⟪x 4, x 4⟫) = ⟪x 3 - x 4, x 3 - x 4⟫ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have hG : (a - h) * ((1 + c - k) * xP + e * yP) - u * ⟪x 3 - x 4, x 3 - x 4⟫ ≤ 0 := by
    linear_combination h34 - ((a - h) * (1 + c - k)) * e1 - ((a - h) * e) * e2 + u * e3
  have hm0 : 0 < (a - h) * ((1 + c - k) * xP + e * yP) := mul_pos (by linarith only [hha]) hMc
  have hd0 : 0 < h * (1 + c - k) := mul_pos H.hh hg
  have hpos : 0 < u * ((a - h) * ((1 + c - k) * xP + e * yP) + h * (1 + c - k)) := mul_pos hu0 (by linarith only [hm0, hd0])
  have : 0 < h * (1 + c - k) * ((a - h) * ((1 + c - k) * xP + e * yP) - u * ⟪x 3 - x 4, x 3 - x 4⟫) := by
    rw [hfin]; exact hpos
  have := pos_of_mul_pos_right this hd0.le
  linarith only [hG, this]


theorem wallTau_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N)
    (hUU : WallH4U.WallUUN N)
    (hK2S : Consolidate.WallK2SN N) :
    WallTauN N := by
  intro hs hq hJ htcse hm1ne hk1
  exact wallTau_ofT N hN hD ht hMH hA hOS hGN hUU (fun a b c => hK2S a b c htcse) hs hq hJ hm1ne hk1

end Minimality.H29.WallTau
