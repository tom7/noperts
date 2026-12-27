module

public import MathlibSubset
public import Minimality.Type29.ChamberHA
public import Minimality.Type29.EndgameTie
public import Minimality.Type29.SlabAH

/-!
# Type 29: the wall `J < 0`

Letters as in `Type29.Transport`; `J = a (k - 1) - h c`, `N = t (k a - h c) + (s - 1) (k b + h e)`.  `N ≤ 0` contradicts `ChamberHA.y2_le`.
Suppose `0 ≤ J`.  The rim 0143 is available at `D = x2 - x3` itself (`rowsD`): `z0 ≤ z1`, `z4 ≤ z1`, `z4 ≤ z3` there.  With
`b Q = H (x0 - x1) + h (M - H) (x4 - x1) - h H (x3 - x4)` this gives `⟪D, Q⟫ < 0` (`belowJ`), and `EndgameTie.endgame` closes the shape if `0 < L`.
If `L ≤ 0`, the rim 1235 is available at `Q` (`rowsQ`) and gives `0 ≤ ⟪D, Q⟫`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.ChamberJ
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- The rim 0143 at `D = x2 - x3`, for `0 ≤ J`. -/
theorem rowsD (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hg : 0 < 1 + c - k) (hah : h < a) (hJ : h * c ≤ a * (k - 1)) :
    ⟪x 0 - x 1, x 2 - x 3⟫ ≤ 0 ∧ ⟪x 4 - x 1, x 2 - x 3⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 4, x 2 - x 3⟫ := by
  have hk1 : 0 < k - 1 := pos_of_mul_pos_right ((mul_pos H.hh H.hc).trans_le hJ) H.ha.le
  have hMp := H.x4F2
  have hah' := sub_pos.2 hah
  have hY : Y N c e (-(k - 1)) = x 2 - x 3 := by
    simp only [Y]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have key := row_gen N hN ha2 hb0 L 0 (v := ![c, e, -(k - 1)]) (d := ![1, 0, -2]) (by
    facing_lex [rimSgn] [H.ha, H.he, H.x2F3, H.x4F2, H.x2F7, H.x2F8, mul_pos H.ha H.he, mul_pos H.hb H.hc])
  have r0 := key 0
  have r1 := key 1
  have r3 := key 3
  simp only [rimPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hY] at r0 r1 r3
  refine ⟨?_, ?_, r3⟩
  · rw [← neg_sub (x 1) (x 0), inner_neg_left]; linarith
  · rw [← neg_sub (x 1) (x 4), inner_neg_left]; linarith

/-- `b Q` in the depths of the rim 0143. -/
private theorem QQ_b (N : NF29 x) (L : Lt N a b h c e k s t) : b • QQ x h k = (k * b + h * e) • (x 0 - x 1) +
    (h * ((a * e + b * c) - (k * b + h * e))) • (x 4 - x 1) - (h * (k * b + h * e)) • (x 3 - x 4) := by
  unfold QQ
  rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x3, N.x4]; simp only [nfP]; module

/-- **`x2` is below `x3` at `Q`**, for `0 ≤ J`. -/
theorem belowJ (N : NF29 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hM : k * b + h * e < a * e + b * c)
    (h0 : ⟪x 0 - x 1, x 2 - x 3⟫ ≤ 0) (h4 : ⟪x 4 - x 1, x 2 - x 3⟫ ≤ 0) (h34 : 0 ≤ ⟪x 3 - x 4, x 2 - x 3⟫) :
    ⟪x 2 - x 3, QQ x h k⟫ < 0 := by
  have hJ : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have c4 := mul_pos H.hh (sub_pos.2 hM)
  have c3 := mul_pos H.hh hJ
  have f := congrArg (fun y => ⟪y, x 2 - x 3⟫) (QQ_b N L)
  simp only [inner_add_left, inner_sub_left (_ • _ + _ • _) (_ • _), real_inner_smul_left] at f
  rw [real_inner_comm]
  by_contra hn
  push Not at hn
  have i0 := mul_nonneg hJ.le (neg_nonneg.2 h0)
  have i4 := mul_nonneg c4.le (neg_nonneg.2 h4)
  have i3 := mul_nonneg c3.le h34
  have iq := mul_nonneg H.hb.le hn
  have z0 := (mul_eq_zero.1 (show (k * b + h * e) * -⟪x 0 - x 1, x 2 - x 3⟫ = 0 by linarith)).resolve_left hJ.ne'
  have z4 := (mul_eq_zero.1 (show (h * ((a * e + b * c) - (k * b + h * e))) * -⟪x 4 - x 1, x 2 - x 3⟫ = 0 by linarith)).resolve_left c4.ne'
  have z3 := (mul_eq_zero.1 (show (h * (k * b + h * e)) * ⟪x 3 - x 4, x 2 - x 3⟫ = 0 by linarith)).resolve_left c3.ne'
  have r0 : x 0 - x 1 = h • (x 3 - x 4) - (a - h) • (x 4 - x 1) + b • (x 5 - x 1) := by
    rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have r2 : x 2 - x 3 = (k - 1) • (x 3 - x 4) + (k - 1 - c) • (x 4 - x 1) - e • (x 5 - x 1) := by
    rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have g0 := congrArg (fun y => ⟪y, x 2 - x 3⟫) r0
  have g2 := congrArg (fun y => ⟪y, x 2 - x 3⟫) r2
  simp only [inner_add_left, inner_sub_left (_ • _) (_ • _), inner_sub_left (_ • _ + _ • _) (_ • _), real_inner_smul_left] at g0 g2
  have z4' : ⟪x 4 - x 1, x 2 - x 3⟫ = 0 := by linarith
  have z0' : ⟪x 0 - x 1, x 2 - x 3⟫ = 0 := by linarith
  rw [z3, z4', z0'] at g0
  have z5 := (mul_eq_zero.1 (show b * ⟪x 5 - x 1, x 2 - x 3⟫ = 0 by linarith)).resolve_left H.hb.ne'
  rw [z3, z4', z5] at g2
  have := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (show (2 : Fin 7) ≠ 3 by decide)))
  linarith

/-- The rim 1235 at `Q`, for `L ≤ 0`. -/
theorem rowsQ (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hg : 0 < 1 + c - k) (hhk : h < k)
    (hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e)) (hL : s * (k * b + h * e) - (1 - t) * (k * a - h * c) ≤ 0) :
    0 ≤ ⟪x 2 - x 3, QQ x h k⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hK := H.x0F4
  have hJ : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hkh := sub_pos.2 hhk
  have hF3 : 0 < (k * a - h * c) * (1 - b - h) + (k * b + h * e) * a := by linarith [mul_pos H.hh H.x2F3, mul_pos hkh H.ha]
  have hY : Y N (k * a - h * c) (-(k * b + h * e)) 0 = QQ x h k := by
    rw [QQ_eq N L]; simp only [Y]; module
  have key := row_gen N hN ha2 hb0 L 1 (v := ![k * a - h * c, -(k * b + h * e), 0]) (d := ![0, (a * e + b * c) + (k * a - h * c), -(k * a - h * c)]) (by
    facing_lex [rimSgn] [mul_pos H.hh hK, mul_pos hkh hM, mul_pos H.hk hJ, mul_pos hK H.he, mul_pos hJ hg, mul_pos hK hK, mul_pos H.hs hM])
  have r1 := key 1
  simp only [rimPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hY] at r1
  exact r1

/-- **`Nj ≤ 0` forces `F0 < 0`** (for `h < k`, `H < M`). -/
private theorem f0_neg_of_nj (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk : 0 < k) (ht : 0 < t)
    (hhk : h < k) (hM : k * b + h * e < a * e + b * c)
    (hNj : t * (k * a - h * c) + (s - 1) * (k * b + h * e) ≤ 0) :
    t * (a - h - c + k) + (s - 1) * (b + e) < 0 := by
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk hb) (mul_pos hh he)
  have e1 : (k * b + h * e) * (t * (c - k) + (1 - s) * e) =
      t * k * ((a * e + b * c) - (k * b + h * e)) - e * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) := by ring
  have p1 := mul_pos (mul_pos ht hk) (sub_pos.2 hM)
  have p2 := mul_nonpos_iff.2 (Or.inl ⟨he.le, hNj⟩)
  have hG : 0 < t * (c - k) + (1 - s) * e := by
    have : 0 < (k * b + h * e) * (t * (c - k) + (1 - s) * e) := by rw [e1]; linarith
    exact pos_of_mul_pos_right this hH.le
  have e2 : k * (t * (a - h - c + k) + (s - 1) * (b + e)) =
      (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) - (k - h) * (t * (c - k) + (1 - s) * e) := by ring
  have p3 := mul_pos (sub_pos.2 hhk) hG
  have : k * (t * (a - h - c + k) + (s - 1) * (b + e)) < 0 := by rw [e2]; linarith
  exact neg_of_mul_neg_right this hk.le

/-- **The wall `J < 0`.** -/
def WallJN (N : NF29 x) : Prop :=
  -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) → N.h0 < N.h2 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2

theorem wallJ_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht1 : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) : WallJN N := by
  intro hq hhk
  by_contra! hJ
  have h1 := Minimality.EdgeStrata.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hah := hA.ha hq hhk
  have hM : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    rcases lt_or_ge N.s 1 with hs | hs
    · linarith [hA.hM hs hq hhk]
    · linarith [hMH hs hq hhk]
  have hq' : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 := by linarith
  have hg : 0 < 1 + -N.a2 - N.h2 := by linarith [(Minimality.SlabAH.slab N hN hD).2 hah]
  have hNn : 0 < N.t * (N.h2 * -N.a0 - N.h0 * -N.a2) + (N.s - 1) * (N.h2 * N.b0 + N.h0 * -N.b2) := by
    by_contra! hNn
    linarith [f0_neg_of_nj H.hb H.hh H.he H.hk H.ht hhk hM hNn, ChamberHA.y2_le N hN hD hhk]
  obtain ⟨r0, r4, r34⟩ := rowsD N hN hD.ha2 hD.hb0 L H hg hah hJ
  have hb := belowJ N L H hM r0 r4 r34
  rcases lt_or_ge 0 (N.s * (N.h2 * N.b0 + N.h0 * -N.b2) - (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2)) with hL | hL
  · exact EndgameTie.endgame N hN hD.hOB hD.ha2 hD.hb0 L H hNn ht1 hg hhk hL hb (F0_pos H ht1 h1 hhk hq')
  · exact absurd (rowsQ N hN hD.ha2 hD.hb0 L H hg hhk hNn hL) (not_le.2 hb)

end geom

end Minimality.H29.ChamberJ
