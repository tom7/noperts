module

public import Minimality.Type29.Transport
public import Minimality.Type29.TieMotion
public import Minimality.Type29.EdgeStrata

/-!
# Type 29: the endgame

`endgame`: if `x2` is below `x3` at `Q`, the pentagons on the segment from `C` to `Q` (`Transport.moving`) lead to a view
where `x1`, `x2`, `x3`, `x6` have equal depth.  Off the tie `t c = s e` all seven depths are then equal.  On the tie, let
`R = x6 - x1`, and `W` and `U` the components of `x3 - x1` and `x5 - x1` orthogonal to `R`.  Then `W` and `U` are orthogonal,
`x1`, `x2`, `x3`, `x6` are in the plane of `R` and `W`, and `x4`, `x5` are above and below an edge of this quadrilateral.
`TieMotion.hasInwardMotion_of_coplanar` gives an inward motion.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29K1 Minimality.H29 Minimality.H29.QuadView

namespace Minimality.H29.EndgameTie
open Minimality.H29.Edge34 Minimality.H29.Transport Minimality.H29.TieMotion

/-- A nonzero vector is a positive multiple of a vector of a given length. -/
private theorem exists_scaled {v : ℝ³} (hv : v ≠ 0) {G : ℝ} (hG : 0 < G) :
    ∃ (j : ℝ) (e : ℝ³), 0 < j ∧ v = j • e ∧ ⟪e, e⟫ = G := by
  have h := real_inner_self_pos.2 hv
  have hj : 0 < √(⟪v, v⟫ / G) := Real.sqrt_pos.2 (div_pos h hG)
  refine ⟨_, (√(⟪v, v⟫ / G))⁻¹ • v, hj, by rw [smul_smul, mul_inv_cancel₀ hj.ne', one_smul], ?_⟩
  have h2 := Real.sq_sqrt (div_pos h hG).le
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp
  rw [h2]; field_simp

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

set_option maxHeartbeats 500000 in
/-- **The endgame**: `x2` is below `x3` at `Q`; the pentagons on the segment from `C` to `Q` lead to a view where `x1`, `x2`, `x3`, `x6` have equal depth. -/
theorem endgame (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e))
    (ht1 : t < 1) (hg : 0 < 1 + c - k) (hhk : h < k)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)) (h23 : ⟪x 2 - x 3, QQ x h k⟫ < 0)
    (hF0 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) : False := by
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) :=
    fun hX => hN.2 (Minimality.Gen.lexAny_hasInwardMotion (s0x_fac29 N.facets) N.inj hX)
  have hh1 : h ≤ 1 := by rw [L.hh]; exact not_lt.1 fun h => EdgeStrata.not_liveE03a N ha2 hn ((EdgeTie.liveE03a_iff N hb0).2 h)
  have hsg : 0 < s + t - 1 := by linarith only [H.hst]
  have hK := H.x0F4
  have hJ : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  obtain ⟨lam, hlam⟩ : ∃ l, l = (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) /
      (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) := ⟨_, rfl⟩
  have hl0 : 0 < lam := by rw [hlam]; exact div_pos hL hNn
  have hlN : lam * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) =
      s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by rw [hlam]; exact div_mul_cancel₀ _ hNn.ne'
  have af : ∀ (y : ℝ³) (l : ℝ), ⟪y, WW x l⟫ = ⟪y, x 5 - x 6⟫ - l * ⟪y, x 4 - x 6⟫ := by
    intro y l; unfold WW; rw [inner_sub_right, real_inner_smul_right]
  have hQW : (s + t - 1) • QQ x h k = (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) • WW x lam := by
    have e1 : k * (s * (b + h) - (1 - t) * a) - h * (s * k - (1 - t) * c - s * e) =
        lam * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) := by rw [hlN]; ring
    rw [frameQ N L, e1]; unfold WW; module
  have hDl : ⟪x 2 - x 3, WW x lam⟫ < 0 := by
    have f := congrArg (fun y => ⟪x 2 - x 3, y⟫) hQW
    simp only [real_inner_smul_right] at f
    refine neg_of_mul_neg_right (a := t * (k * a - h * c) + (s - 1) * (k * b + h * e)) ?_ hNn.le
    rw [← f]; exact mul_neg_of_pos_of_neg hsg h23
  have hFl : 0 < (s - lam * (s - 1)) * (b * (1 - k) + e * (1 - h)) -
      (1 - t + lam * t) * (a * (1 - k) - c * (1 - h)) := by
    refine pos_of_mul_pos_right (a := t * (k * a - h * c) + (s - 1) * (k * b + h * e)) ?_ hNn.le
    have j := mul_pos hsg (mul_pos (sub_pos.2 hhk) (add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)))
    refine lt_of_lt_of_eq j ?_
    linear_combination ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) * hlN
  have hin : ∀ l, l < lam → l * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) <
      s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    intro l hl; rw [← hlN]; exact mul_lt_mul_of_pos_right hl hNn
  -- Moving pentagons to get the equal-depth view WW x l0
  obtain ⟨c21, c23⟩ := rowsC N hN ha2 hb0 L H ht1 hg hL hF0
  have hF : ∀ l, 0 < l → l < lam →
      0 < (s - l * (s - 1)) * (b * (1 - k) + e * (1 - h)) -
        (1 - t + l * t) * (a * (1 - k) - c * (1 - h)) := by
    intro l h0 h1
    refine pos_of_mul_pos_right (a := lam) ?_ hl0.le
    linarith only [mul_pos (sub_pos.2 h1) hF0, mul_pos h0 hFl]
  have mv := fun l h0 h1 => moving N hn hOB L H hNn ht1 hg hhk h0 (hin l h1) (hF l h0 h1)
  rw [af] at hDl
  have hD1 : 0 < ⟪x 2 - x 3, x 4 - x 6⟫ := pos_of_mul_pos_right (a := lam) (by linarith only [c23, hDl]) hl0.le
  obtain ⟨l0, hl0_eq⟩ : ∃ l, l = ⟪x 2 - x 3, x 5 - x 6⟫ / ⟪x 2 - x 3, x 4 - x 6⟫ := ⟨_, rfl⟩
  have hlD : l0 * ⟪x 2 - x 3, x 4 - x 6⟫ = ⟪x 2 - x 3, x 5 - x 6⟫ := by
    rw [hl0_eq]; exact div_mul_cancel₀ _ hD1.ne'
  have hlnn : 0 ≤ l0 := by rw [hl0_eq]; exact div_nonneg c23 hD1.le
  have hll : l0 < lam := lt_of_mul_lt_mul_right (by linarith only [hDl, hlD]) hD1.le
  have right : ∀ y : ℝ³, (∀ l', l0 < l' → l' < lam → 0 ≤ ⟪y, WW x l'⟫) → 0 ≤ ⟪y, WW x l0⟫ := by
    intro y hy; by_contra hc; push Not at hc
    obtain ⟨τ, h0, h1, e1, -⟩ := aff_near (B := -((lam - l0) * ⟪y, x 4 - x 6⟫)) (D := 0) hc (by norm_num : (-1 : ℝ) < 0)
    have p := mul_pos h0 (sub_pos.2 hll)
    have p' := mul_pos (sub_pos.2 h1) (sub_pos.2 hll)
    have := hy (l0 + τ * (lam - l0)) (by linarith only [p]) (by linarith only [p'])
    rw [af] at this e1; linarith only [e1, this]
  have left : 0 < l0 → ∀ y : ℝ³, (∀ l', 0 < l' → l' < l0 → 0 ≤ ⟪y, WW x l'⟫) → 0 ≤ ⟪y, WW x l0⟫ := by
    intro hlp y hy; by_contra hc; push Not at hc
    obtain ⟨τ, h0, h1, e1, -⟩ := aff_near (B := l0 * ⟪y, x 4 - x 6⟫) (D := 0) hc (by norm_num : (-1 : ℝ) < 0)
    have p := mul_pos h0 hlp
    have p' := mul_pos (sub_pos.2 h1) hlp
    have := hy (l0 - τ * l0) (by linarith only [p']) (by linarith only [p])
    rw [af] at this e1; linarith only [e1, this]
  have neg1 : ∀ l', l0 < l' → ⟪x 2 - x 3, WW x l'⟫ < 0 := fun l' h => by
    rw [af]; linarith only [mul_pos (sub_pos.2 h) hD1, hlD]
  have pos1 : ∀ l', l' < l0 → 0 < ⟪x 2 - x 3, WW x l'⟫ := fun l' h => by
    rw [af]; linarith only [mul_pos (sub_pos.2 h) hD1, hlD]
  have hD0 : ⟪x 2 - x 3, WW x l0⟫ = 0 := by rw [af]; linarith only [hlD]
  have u1 := right (x 3 - x 6) fun l' h h' => ((mv l' (lt_of_le_of_lt hlnn h) h').2 (neg1 l' h)).1
  have v1 := right (x 1 - x 2) fun l' h h' => by
    have := ((mv l' (lt_of_le_of_lt hlnn h) h').2 (neg1 l' h)).2
    rw [← neg_sub (x 2) (x 1), inner_neg_left]; linarith only [this]
  have u2 : 0 ≤ ⟪x 6 - x 3, WW x l0⟫ := by
    rcases hlnn.lt_or_eq with hp | hp
    · refine left hp _ fun l' h h' => ?_
      have := ((mv l' h (h'.trans hll)).1 (pos1 l' h')).1
      rw [← neg_sub (x 3) (x 6), inner_neg_left]; linarith only [this]
    · rw [af, ← hp, ← neg_sub (x 3) (x 6), inner_neg_left]; linarith only [hOB.2.1]
  have v2 : 0 ≤ ⟪x 2 - x 1, WW x l0⟫ := by
    rcases hlnn.lt_or_eq with hp | hp
    · exact left hp _ fun l' h h' => ((mv l' h (h'.trans hll)).1 (pos1 l' h')).2
    · rw [af, ← hp]; linarith only [c21]
  have hcc : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hγ : 0 < ⟪x 5 - x 6, WW x l0⟫ := by
    rw [af, real_inner_comm (x 4 - x 6) (x 5 - x 6)]; linarith only [mul_nonneg hlnn (neg_nonneg.2 hOB.2.2), hcc]
  by_cases htie : t * c ≠ s * e
  · -- off the tie, the seven depths are equal
    have r6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by
      rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have r2 : x 2 - x 1 = k • (x 3 - x 1) - c • (x 4 - x 1) - e • (x 5 - x 1) := by
      rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have g6 := congrArg (fun y => ⟪y, WW x l0⟫) r6
    have g2 := congrArg (fun y => ⟪y, WW x l0⟫) r2
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at g6 g2 hD0 u1 v1 u2 v2 hγ
    set z1 := ⟪x 1, WW x l0⟫
    set z2 := ⟪x 2, WW x l0⟫
    set z3 := ⟪x 3, WW x l0⟫
    set z4 := ⟪x 4, WW x l0⟫
    set z5 := ⟪x 5, WW x l0⟫
    set z6 := ⟪x 6, WW x l0⟫
    have q3 : z3 - z1 = 0 := by linarith only [v1, v2, hD0]
    have q6 : z6 - z1 = 0 := by linarith only [v1, v2, hD0, u1, u2]
    have q2 : z2 - z1 = 0 := by linarith only [v1, v2]
    have j : (t * c - s * e) * (z5 - z1) = 0 := by linear_combination (-c) * g6 - s * g2 + c * q6 + s * q2 - s * k * q3
    have q5 := (mul_eq_zero.1 j).resolve_left (sub_ne_zero.2 htie)
    linarith
  rw [not_not] at htie
  have x4 : x 4 = x 1 + N.E₁ := by rw [N.x4, N.x1]; simp only [nfP]; module
  have x5 : x 5 = x 1 + N.E₂ := by rw [N.x5, N.x1]; simp only [nfP]; module
  have x3 : x 3 = x 1 - N.E₃ := by rw [N.x3, N.x1]; simp only [nfP]; module
  obtain ⟨R, hR⟩ : ∃ R, R = s • N.E₁ + t • N.E₂ := ⟨_, rfl⟩
  have x6 : x 6 = x 1 + R := by rw [hR, L.hs, L.ht, N.x6, N.x1]; simp only [nfP]; module
  obtain ⟨m, hm⟩ : ∃ m, m * s = c := ⟨c / s, div_mul_cancel₀ c H.hs.ne'⟩
  have hmt : m * t = e := mul_right_cancel₀ H.hs.ne' (by linear_combination t * hm + htie)
  have x2 : x 2 = x 1 - k • N.E₃ - m • R := by
    rw [hR, show m • (s • N.E₁ + t • N.E₂) = (m * s) • N.E₁ + (m * t) • N.E₂ by module, hm, hmt, L.hc, L.he, L.hk, N.x2, N.x1]
    simp only [nfP]; module
  have x0 : x 0 = x 1 - a • N.E₁ + b • N.E₂ - h • N.E₃ := by
    rw [L.ha, L.hb, L.hh, N.x0, N.x1]; simp only [nfP]; module
  have hG : 0 < ⟪R, R⟫ := real_inner_self_pos.2 fun h0 => N.inj.ne (show (6 : Fin 7) ≠ 1 by decide) (by rw [x6, h0, add_zero])
  -- the frame
  obtain ⟨v, hv⟩ : ∃ v, v * ⟪R, R⟫ = -⟪N.E₃, R⟫ := ⟨_, div_mul_cancel₀ _ hG.ne'⟩
  obtain ⟨p, hp⟩ : ∃ p, p * ⟪R, R⟫ = ⟪N.E₂, R⟫ := ⟨_, div_mul_cancel₀ _ hG.ne'⟩
  obtain ⟨q, hq⟩ : ∃ q, q * ⟪R, R⟫ = ⟪N.E₁, R⟫ := ⟨_, div_mul_cancel₀ _ hG.ne'⟩
  obtain ⟨W, hW⟩ : ∃ W, W = -N.E₃ - v • R := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = N.E₂ - p • R := ⟨_, rfl⟩
  have hpq : s * q + t * p = 1 := by
    refine mul_right_cancel₀ hG.ne' ?_
    have := congrArg (fun y => ⟪y, R⟫) hR
    simp only [inner_add_left, real_inner_smul_left] at this
    linear_combination s * hq + t * hp - this
  have hRW : ⟪R, W⟫ = 0 := by
    rw [hW, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_comm N.E₃ R]; linarith only [hv]
  have hRU : ⟪R, U⟫ = 0 := by
    rw [hU, inner_sub_right, real_inner_smul_right, real_inner_comm N.E₂ R]; linarith only [hp]
  have hE1 : N.E₁ = q • R - (t / s) • U := by
    have hs := H.hs.ne'
    refine smul_right_injective _ hs (show s • N.E₁ = s • (q • R - (t / s) • U) from ?_)
    rw [smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hs, show s * q = 1 - t * p by linarith only [hpq], hU,
      show s • N.E₁ = R - t • N.E₂ by rw [hR]; module]
    module
  have hdet : det3 R W U ≠ 0 := by
    have : det3 R W U = s * det3 N.E₁ N.E₂ N.E₃ := by
      rw [hU, hW, hR]
      simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_ne_zero H.hs.ne' N.hD
  -- `W` is orthogonal to `U`, since both are orthogonal to `R` and `W` is orthogonal to the view
  have w3 : ⟪-N.E₃, WW x l0⟫ = 0 ∧ ⟪R, WW x l0⟫ = 0 := by
    rw [x3, x6] at u1 u2
    rw [x2] at v1 v2
    rw [x2, x3] at hD0
    simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left] at u1 u2 v1 v2 hD0 ⊢
    constructor <;> linarith only [u1, u2, v1, v2, hD0]
  have vR : ∀ l, WW x l = (p - 1 - l * (q - 1)) • R + (1 + l * (t / s)) • U := by
    intro l; unfold WW; rw [x4, x5, x6, hE1, show N.E₂ = p • R + U by rw [hU]; module]; module
  have hts : 0 < t / s := div_pos H.ht H.hs
  have hWU : ⟪W, U⟫ = 0 := by
    have h1 : ⟪W, WW x l0⟫ = 0 := by rw [hW, inner_sub_left, real_inner_smul_left, w3.1, w3.2]; ring
    rw [vR, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm R W, hRW, mul_zero, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)
  have hl0 : p - 1 = l0 * (q - 1) := by
    have h1 := w3.2
    rw [vR, inner_add_right, real_inner_smul_right, real_inner_smul_right, hRU, mul_zero, add_zero] at h1
    linarith only [(mul_eq_zero.1 h1).resolve_right hG.ne']
  -- `q < 1`, `p ≤ 1`, and the point `x0`
  have hst0 : 0 < s + t * l0 := add_pos_of_pos_of_nonneg H.hs (mul_nonneg H.ht.le hlnn)
  have hβ : (1 - q) * (s + t * l0) = s + t - 1 := by linear_combination t * hl0 - hpq
  have hq1 : 0 < 1 - q := pos_of_mul_pos_left (by rw [hβ]; exact hsg) hst0.le
  have hp1 : 0 ≤ 1 - p := by linarith only [mul_nonneg hlnn hq1.le, hl0]
  have hq0 : 0 < q := pos_of_mul_pos_right (a := s) (by linarith only [hpq, ht1, mul_nonneg H.ht.le hp1]) H.hs.le
  have hKJ : 0 < (k * b + h * e) * p - (k * a - h * c) * q := by
    refine pos_of_mul_pos_left (b := s + t * l0) (lt_of_lt_of_eq (sub_pos.2 (hin l0 hll)) ?_) hst0.le
    linear_combination ((k * b + h * e) * l0 - (k * a - h * c)) * hβ - (k * b + h * e) * (s + t * l0) * hl0
  have hp0 : 0 < p := pos_of_mul_pos_right (a := k * b + h * e) (by linarith only [hKJ, mul_pos hK hq0]) hJ.le
  have h06 : 0 < 1 - h + a * q - b * p := by
    have hd := N.d035
    rw [← L.hb, ← L.hh, ← L.hs, ← L.ht, show N.a0 = -a by linarith only [L.ha]] at hd
    refine pos_of_mul_pos_right (a := s) ?_ H.hs.le
    linarith only [hd, mul_nonneg (add_pos (mul_pos H.hs H.hb) (mul_pos H.ha H.ht)).le hp1, congrArg (a * ·) hpq]
  -- a view between `l0` and `lam`
  obtain ⟨u, hu⟩ : ∃ u, u = m - k * v := ⟨_, rfl⟩
  have hl1 : l0 < (l0 + lam) / 2 := by linarith only [hll]
  have hv1u : 1 ≤ v ∧ 0 ≤ u := by
    obtain ⟨g1, g2⟩ := (mv ((l0 + lam) / 2) (by linarith only [hll, hlnn]) (by linarith only [hll])).2 (neg1 _ hl1)
    have hg : 0 < (p - 1 - (l0 + lam) / 2 * (q - 1)) * ⟪R, R⟫ :=
      mul_pos (by linarith only [hl0, mul_pos (sub_pos.2 hl1) hq1]) hG
    rw [vR, show x 3 - x 6 = (v - 1) • R + W by rw [x3, x6, hW]; module] at g1
    rw [vR, show x 2 - x 1 = (-u) • R + k • W by rw [x2, hW, hu]; module] at g2
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm R W, hRW, hRU, hWU]
      at g1 g2
    constructor
    · exact sub_nonneg.1 (nonneg_of_mul_nonneg_left (by linarith only [g1]) hg)
    · exact nonneg_of_mul_nonneg_left (by linarith only [g2]) hg
  obtain ⟨hv1, hu0⟩ := hv1u
  -- vectors of equal length
  obtain ⟨j, e₂, hj, hWj, h22⟩ := exists_scaled (v := W) (by rintro rfl; exact hdet (by simp [det3_expand])) hG
  obtain ⟨z, e₃, hz, hUz, h33⟩ := exists_scaled (v := U) (by rintro rfl; exact hdet (by simp [det3_expand])) hG
  have h12 : ⟪R, e₂⟫ = 0 := by
    rw [hWj, real_inner_smul_right] at hRW; exact (mul_eq_zero.1 hRW).resolve_left hj.ne'
  have h13 : ⟪R, e₃⟫ = 0 := by
    rw [hUz, real_inner_smul_right] at hRU; exact (mul_eq_zero.1 hRU).resolve_left hz.ne'
  have h23 : ⟪e₂, e₃⟫ = 0 := by
    rw [hWj, hUz, real_inner_smul_left, real_inner_smul_right] at hWU
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hWU).resolve_left hj.ne')).resolve_left hz.ne'
  have hdet' : det3 R e₂ e₃ ≠ 0 := fun h0 => hdet (by
    rw [hWj, hUz, show det3 R (j • e₂) (z • e₃) = j * z * det3 R e₂ e₃ by
      simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring, h0, mul_zero])
  have E3 : N.E₃ = -(v • R + j • e₂) := by rw [← hWj, hW]; module
  have E2 : N.E₂ = p • R + z • e₃ := by rw [← hUz, hU]; module
  rw [hUz] at hE1
  have hO : 0 < (b + a * (t / s)) * z := mul_pos (add_pos H.hb (mul_pos H.ha hts)) hz
  have close : ∀ T : Finset ℝ³, HasInwardMotion T → (∀ i, x i ∈ T) → (∀ y ∈ T, ∃ i, x i = y) → False := fun T hT h1 h2 => by
    have : univ.image x = T := by
      ext y; exact ⟨fun hy => by obtain ⟨i, -, rfl⟩ := mem_image.1 hy; exact h1 i, fun hy => by simpa using h2 y hy⟩
    exact hN.2 (this ▸ hT)
  rcases le_or_gt 1 k with hk1 | hk1
  · have M := hasInwardMotion_of_coplanar (o := x 1) hG rfl h22 h33 h12 h13 h23 hdet' (u := u) (v := v) (w := k * j) (j := j)
      (p := p) (q := q) (z := z) (z' := t / s * z) (ox := h * v - a * q + b * p) (oy := h * j) (oz := (b + a * (t / s)) * z)
      hu0 hv1 (le_mul_of_one_le_left hj.le hk1) hj hp0 (sub_nonneg.1 hp1) hq0.le (sub_pos.1 hq1) hz (mul_pos hts hz)
      (mul_pos H.hh hj) (mul_le_of_le_one_left hj.le hh1) (mul_lt_mul_of_pos_right hhk hj)
      (lt_of_lt_of_eq (mul_pos hj hKJ) (by rw [hu, ← hm, ← hmt]; linear_combination (h * m * j) * hpq))
      (lt_of_lt_of_eq (mul_pos hj h06) (by ring)) hO.ne'
    rw [show fp (x 1) R e₂ e₃ 0 0 0 = x 1 by unfold fp; module, show fp (x 1) R e₂ e₃ 1 0 0 = x 6 by unfold fp; rw [x6]; module,
      show fp (x 1) R e₂ e₃ v j 0 = x 3 by unfold fp; rw [x3, E3]; module,
      show fp (x 1) R e₂ e₃ (-u) (k * j) 0 = x 2 by unfold fp; rw [x2, E3, hu]; module,
      show fp (x 1) R e₂ e₃ p 0 z = x 5 by unfold fp; rw [x5, E2]; module,
      show fp (x 1) R e₂ e₃ q 0 (-(t / s * z)) = x 4 by unfold fp; rw [x4, hE1]; module,
      show fp (x 1) R e₂ e₃ (h * v - a * q + b * p) (h * j) ((b + a * (t / s)) * z) = x 0 by
        unfold fp; rw [x0, hE1, E2, E3]; module] at M
    exact close _ M (by intro i; fin_cases i <;> simp) (by simp)
  · have M := hasInwardMotion_of_coplanar (o := x 1 + R) (e₁ := -R) (e₂ := e₂) (e₃ := -e₃) hG (by rw [inner_neg_neg]) h22
      (by rw [inner_neg_neg, h33]) (by rw [inner_neg_left, h12, neg_zero]) (by rw [inner_neg_neg, h13])
      (by rw [inner_neg_right, h23, neg_zero])
      (by rwa [show det3 (-R) e₂ (-e₃) = det3 R e₂ e₃ by simp only [det3_expand, PiLp.neg_apply]; ring])
      (u := v - 1) (v := 1 + u) (w := j) (j := k * j) (p := 1 - q) (q := 1 - p) (z := t / s * z) (z' := z)
      (ox := 1 - (h * v - a * q + b * p)) (oy := h * j) (oz := -((b + a * (t / s)) * z))
      (sub_nonneg.2 hv1) (by linarith only [hu0]) (mul_le_of_le_one_left hj.le hk1.le) (mul_pos H.hk hj) hq1
      (by linarith only [hq0]) hp1 (by linarith only [hp0]) (mul_pos hts hz) hz (mul_pos H.hh hj)
      (mul_le_mul_of_nonneg_right hhk.le hj.le) (mul_lt_of_lt_one_left hj (hhk.trans hk1))
      (lt_of_lt_of_eq (mul_pos hj h06) (by ring))
      (lt_of_lt_of_eq (mul_pos hj hKJ) (by rw [hu, ← hm, ← hmt]; linear_combination (h * m * j) * hpq))
      (neg_ne_zero.2 hO.ne')
    rw [show fp (x 1 + R) (-R) e₂ (-e₃) 0 0 0 = x 6 by unfold fp; rw [x6]; module,
      show fp (x 1 + R) (-R) e₂ (-e₃) 1 0 0 = x 1 by unfold fp; module,
      show fp (x 1 + R) (-R) e₂ (-e₃) (1 + u) (k * j) 0 = x 2 by unfold fp; rw [x2, E3, hu]; module,
      show fp (x 1 + R) (-R) e₂ (-e₃) (-(v - 1)) j 0 = x 3 by unfold fp; rw [x3, E3]; module,
      show fp (x 1 + R) (-R) e₂ (-e₃) (1 - q) 0 (t / s * z) = x 4 by unfold fp; rw [x4, hE1]; module,
      show fp (x 1 + R) (-R) e₂ (-e₃) (1 - p) 0 (-z) = x 5 by unfold fp; rw [x5, E2]; module,
      show fp (x 1 + R) (-R) e₂ (-e₃) (1 - (h * v - a * q + b * p)) (h * j) (-((b + a * (t / s)) * z)) = x 0 by
        unfold fp; rw [x0, hE1, E2, E3]; module] at M
    exact close _ M (by intro i; fin_cases i <;> simp) (by simp)

end Minimality.H29.EndgameTie
