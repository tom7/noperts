module

public import MathlibSubset
public import Minimality.Type29.ChamberGA
public import Minimality.Type29.WallGN
public import Minimality.Type29.Rim

/-!
# Type 29: the row (18)

For `k < 1` on the main side let `p = b (1 - k) + e (1 - h)`, `r = c (1 - h) - a (1 - k) ≥ 0` and `W = r X + p Y`, the common direction of the facets
1456 and 023. The view `-W`, tilted by `-X` and then `Z`, has the rim 036415 if `r t < (s - 1) p`, and otherwise 03415. So `⟪x 0 - x 3, W⟫ ≤ 0`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.Row18

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **Row (18)**, with `r = 0` allowed. -/
theorem row18 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hOB : OB6 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs : 1 < s) (ht : t < 1) (hhk : h < k) (hk1 : k < 1) (hg : 0 < 1 + c - k) (hq : a * (1 - k) - c * (1 - h) ≤ 0) (hha : h < a)
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0) (hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫) (hUY : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ < 0) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0) (hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0) :
    ⟪x 0 - x 3, (c * (1 - h) - a * (1 - k)) • (x 4 - x 1) + (b * (1 - k) + e * (1 - h)) • (x 5 - x 1)⟫ ≤ 0 := by
  by_contra! hcon
  have h1 : 0 < 1 - h := by linarith
  have hk' : 0 < 1 - k := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hp : 0 < b * (1 - k) + e * (1 - h) := add_pos (mul_pos H.hb hk') (mul_pos H.he h1)
  have hMr := H.x5F2
  have hf6 : 0 < (1 + c - k) * (b * (1 - k) + e * (1 - h)) - e * (c * (1 - h) - a * (1 - k)) := by
    linarith [mul_pos hk' (add_pos hM hp)]
  have hf3 : (1 - b - h) * (c * (1 - h) - a * (1 - k)) - a * (b * (1 - k) + e * (1 - h)) < 0 := by linarith [mul_pos h1 hMr]
  have hr0 : 0 ≤ c * (1 - h) - a * (1 - k) := by linarith
  obtain ⟨p, hp'⟩ : ∃ p, p = b * (1 - k) + e * (1 - h) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c * (1 - h) - a * (1 - k) := ⟨_, rfl⟩
  rw [← hp', ← hr] at hcon hf6 hf3
  rw [← hp'] at hp
  rw [← hr] at hr0
  set X := x 4 - x 1 with hX
  set Y' := x 5 - x 1 with hY
  set W := r • X + p • Y' with hW
  have eB : x 4 - x 6 = (1 - s) • X - t • Y' := by rw [hX, hY, L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eC : x 5 - x 6 = (-s) • X + (1 - t) • Y' := by rw [hX, hY, L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have hYY : 0 < ⟪Y', Y'⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have iW : ∀ u, ⟪u, W⟫ = r * ⟪u, X⟫ + p * ⟪u, Y'⟫ := fun u => by rw [hW, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have iB : ∀ u, ⟪u, x 4 - x 6⟫ = (1 - s) * ⟪u, X⟫ - t * ⟪u, Y'⟫ := fun u => by
    rw [eB, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have iC : ∀ u, ⟪u, x 5 - x 6⟫ = -s * ⟪u, X⟫ + (1 - t) * ⟪u, Y'⟫ := fun u => by
    rw [eC, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hYW : 0 < ⟪Y', W⟫ := by
    have hd : ⟪Y', TT x a h c e k⟫ = (h * (1 + c - k)) * ⟪Y', x 3 - x 4⟫ - (a - h) * ((1 + c - k) * ⟪Y', X⟫ + e * ⟪Y', Y'⟫) := by
      rw [show TT x a h c e k = (h * (1 + c - k)) • (x 3 - x 4) - (a - h) • ((1 + c - k) • X + e • Y') by unfold TT; module,
        inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h2 : 0 < (1 + c - k) * ⟪Y', X⟫ + e * ⟪Y', Y'⟫ :=
      pos_of_mul_pos_right (by linarith [mul_pos (mul_pos H.hh hg) hYP]) (sub_pos.2 hha).le
    refine pos_of_mul_pos_right (a := 1 + c - k) ?_ hg.le
    rw [iW]; linarith [mul_nonneg hr0 h2.le, mul_pos hf6 hYY]
  have hPW : 0 < ⟪x 3 - x 4, W⟫ := by
    refine pos_of_mul_pos_right (a := s) ?_ H.hs.le
    have h2 := congrArg (r * ·) (iC (x 3 - x 4))
    rw [real_inner_comm] at hCP hYP
    rw [iW]
    linarith [mul_nonneg hr0 (neg_nonneg.2 hCP), mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg hr0 (sub_pos.2 ht).le) (mul_pos H.hs hp)) hYP]
  have eW : Y N r p 0 = -W := by simp only [hW, hX, hY, Y]; module
  have eX : Y N 1 0 0 = -X := by simp only [hX, Y]; module
  have z03 : ⟪x 0, Y N r p 0⟫ < ⟪x 3, Y N r p 0⟫ := by rw [eW, inner_neg_right, inner_neg_right]; rw [inner_sub_left] at hcon; linarith
  have z51 : ⟪x 5, Y N r p 0⟫ < ⟪x 1, Y N r p 0⟫ := by rw [eW, inner_neg_right, inner_neg_right]; rw [hY, inner_sub_left] at hYW; linarith
  have f0 : 0 < ffp a b h c e k s t r p 0 0 := by
    rw [ffp_0]; linarith [mul_nonneg hr0 (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)).le, mul_pos hp H.x0F4]
  have f1 : LexPos3 (ffp a b h c e k s t r p 0 1) (ffp a b h c e k s t 1 0 0 1) (ffp a b h c e k s t 0 0 (-1) 1) := by
    rw [ffp_1, ffp_1]
    rcases hr0.lt_or_eq with h0 | h0
    · exact Or.inl (by linarith [mul_pos H.hh h0])
    · exact Or.inr ⟨by rw [← h0]; ring, Or.inl (by linarith [H.hh])⟩
  have f2 : LexPos3 (ffp a b h c e k s t r p 0 2) (ffp a b h c e k s t 1 0 0 2) (ffp a b h c e k s t 0 0 (-1) 2) :=
    Or.inr ⟨by rw [ffp_2, hp', hr]; ring, Or.inl (by rw [ffp_2]; linarith)⟩
  have f3 : 0 < -ffp a b h c e k s t r p 0 3 := by rw [ffp_3]; linarith
  have f4 : 0 < ffp a b h c e k s t r p 0 4 := by rw [ffp_4]; linarith [mul_pos hp H.hk]
  have f5 : LexPos3 (-ffp a b h c e k s t r p 0 5) (-ffp a b h c e k s t 1 0 0 5) (-ffp a b h c e k s t 0 0 (-1) 5) :=
    Or.inr ⟨neg_zero, Or.inr ⟨neg_zero, by simp [ffp]⟩⟩
  have f6 : 0 < ffp a b h c e k s t r p 0 6 := by rw [ffp_6]; linarith
  have f8 : 0 < -ffp a b h c e k s t r p 0 8 := by rw [ffp_8]; linarith [mul_nonneg hr0 (sub_pos.2 ht).le, mul_pos hp H.hs]
  rcases lt_or_ge (r * t) (p * (s - 1)) with h7 | h7
  · have f7 : 0 < ffp a b h c e k s t r p 0 7 := by rw [ffp_7]; linarith
    have hBY : ⟪x 4 - x 6, Y'⟫ < 0 := by
      refine neg_of_mul_neg_right (a := s + t - 1) ?_ (by linarith [H.hst])
      have e1 := iB (x 4 - x 6)
      have e2 := iC (x 4 - x 6)
      linarith [congrArg (s * ·) e1, congrArg ((s - 1) * ·) e2, mul_pos H.hs hBB, mul_nonneg hs1.le (neg_nonneg.2 hOB.2.2)]
    have hBW : ⟪x 4 - x 6, W⟫ < 0 := by
      refine neg_of_mul_neg_right (a := s - 1) ?_ hs1.le
      have e1 := iB (x 4 - x 6)
      rw [iW]; linarith [mul_nonneg hr0 hBB.le, mul_pos (sub_pos.2 h7) (neg_pos.2 hBY), congrArg (r * ·) e1]
    have z64 : ⟪x 6, Y N r p 0⟫ < ⟪x 4, Y N r p 0⟫ := by rw [eW, inner_neg_right, inner_neg_right]; rw [inner_sub_left] at hBW; linarith
    have e1 := iB (x 3 - x 6)
    have hUX : 0 < ⟪x 3 - x 6, X⟫ := by
      refine pos_of_mul_pos_right (a := s + t - 1) ?_ (by linarith [H.hst])
      have e2 := iC (x 3 - x 6)
      linarith [congrArg ((1 - t) * ·) e1, congrArg (t * ·) e2, mul_pos (sub_pos.2 ht) (neg_pos.2 hUB), mul_pos H.ht (neg_pos.2 hUC)]
    have hUW : ⟪x 3 - x 6, W⟫ = r * ⟪x 3 - x 6, X⟫ + p * ⟪x 3 - x 6, Y'⟫ := iW _
    have z36 : lexKey (x 3) (Y N r p 0) (Y N 1 0 0) (Y N 0 0 (-1)) < lexKey (x 6) (Y N r p 0) (Y N 1 0 0) (Y N 0 0 (-1)) := by
      have h0 := mul_nonneg hp.le hUY
      rw [inner_sub_left, inner_sub_left, inner_sub_left] at hUW
      rw [inner_sub_left] at hUX h0
      rcases hr0.lt_or_eq with h2 | h2
      · refine key_lt ?_
        rw [eW, inner_neg_right, inner_neg_right]; linarith [mul_pos h2 hUX]
      · rcases h0.lt_or_eq with h3 | h3
        · refine key_lt ?_
          rw [eW, inner_neg_right, inner_neg_right]; rw [← h2, zero_mul] at hUW; linarith
        · refine key_lt' ?_ ?_
          · rw [eW, inner_neg_right, inner_neg_right]; rw [← h2, zero_mul] at hUW; linarith
          · rw [eX, inner_neg_right, inner_neg_right]; linarith
    refine rimY hn L 6 [0, 3, 6, 4] [1, 5] {0, 1, 2, 4, 6, 7} {3, 5, 8} (v0 := r) (v1 := p) (v2 := 0) (w0 := 1) (w1 := 0) (w2 := 0)
      (u0 := 0) (u1 := 0) (u2 := -1) (fun i hi => ?_) (fun i hi => ?_)
      (.cons_cons (key_lt z03) (.cons_cons z36 (.cons_cons (key_lt z64) (.singleton _)))) (.cons_cons (key_lt z51) (.singleton _))
    · fin_cases hi
      exacts [Or.inl f0, f1, f2, Or.inl f4, Or.inl f6, Or.inl f7]
    · fin_cases hi
      exacts [Or.inl f3, f5, Or.inl f8]
  · have f7 : LexPos3 (-ffp a b h c e k s t r p 0 7) (-ffp a b h c e k s t 1 0 0 7) (-ffp a b h c e k s t 0 0 (-1) 7) := by
      rw [ffp_7, ffp_7]
      rcases h7.lt_or_eq with h0 | h0
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, Or.inl (by linarith [H.ht])⟩
    have z34 : ⟪x 3, Y N r p 0⟫ < ⟪x 4, Y N r p 0⟫ := by rw [eW, inner_neg_right, inner_neg_right]; rw [inner_sub_left] at hPW; linarith
    refine rimY hn L 5 [0, 3, 4] [1, 5] {0, 1, 2, 4, 6} {3, 5, 7, 8} (v0 := r) (v1 := p) (v2 := 0) (w0 := 1) (w1 := 0) (w2 := 0)
      (u0 := 0) (u1 := 0) (u2 := -1) (fun i hi => ?_) (fun i hi => ?_)
      (.cons_cons (key_lt z03) (.cons_cons (key_lt z34) (.singleton _))) (.cons_cons (key_lt z51) (.singleton _))
    · fin_cases hi
      exacts [Or.inl f0, f1, f2, Or.inl f4, Or.inl f6]
    · fin_cases hi
      exacts [Or.inl f3, f5, f7, Or.inl f8]

end Minimality.H29.Row18
