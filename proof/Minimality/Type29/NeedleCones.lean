module

public import Minimality.Type29.NeedleFacts

@[expose] public section

set_option autoImplicit false

/-!
# Type 29, the needle motion: the corners at `Q` and `O`, and `Z` inside the triangle `A Q Y`

The lemmas are about real numbers only. The letters are those of `hasInwardMotion_of_cones`. The parameters of the motion are
`tau` (a depth between the depths of `A` and `Q`), `sig = tau w / r` and `mu` with `mu lam = sig + h r N / 10`, and `lam ^ 2` is
about `0.36 w`. `NeedleBounds.cones` shows that the bounds of a needle imply every condition of
`hasInwardMotion_of_cones` except the corner at `A`.
-/

namespace Minimality.H29.NeedleMotion

/-- The corner at `Q`. The gain is the difference `(l + r) (M + 2 N) - tau` of the depths; `e` bounds `(l + r) / r` and `ω`
bounds `w / r`. -/
theorem cone_Q {N M L lam tau mu sig l r h w y ν e ω : ℝ} (hl : 0 ≤ l) (hr : 0 < r) (hN : 0 < N)
    (hMN : M ≤ N) (hNM : 2 / 5 * N ≤ M) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hw : 0 < w) (hNw : r ^ 2 * N ≤ w)
    (hy : 0 ≤ y) (hy1 : y < 1) (hνy : ν < y) (ht : 0 ≤ tau) (hgap : tau ≤ 93 / 125 * ((l + r) * (M + 2 * N)))
    (hsig : sig * r = tau * w) (hlam : 0 < lam) (hlam1 : 35 / 100 * w ≤ lam ^ 2) (hmu : mu * lam = sig + h * r * N / 10)
    (hyl : h * y ≤ 10 * lam) (he : l + r ≤ e * r) (hω : w ≤ ω * r)
    (hnum : lam * (5 / 12 * (l + r) + (279 / 125 * e ^ 2 * ω + e / 10) * (20 / 7)) + 93 / 125 * w * (e + e ^ 2) <
      32 / 125 * (1 - y)) :
    Cone N M L lam tau mu sig (l + r) 0 y 0 0 1 l 0 ν := by
  obtain ⟨S, hS⟩ : ∃ S, S = M + 2 * N := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = l + r := ⟨_, rfl⟩
  rw [← hS] at hgap
  rw [← ha] at hgap he hnum
  have hS0 : 0 < S := by linarith only [hN, hNM, hS]
  have ha0 : 0 < a := by linarith only [hl, hr, ha]
  have hra : r ≤ a := by linarith only [hl, ha]
  have he0 : 0 < e := pos_of_mul_pos_left (lt_of_lt_of_le ha0 he) hr.le
  have hω0 : 0 < ω := pos_of_mul_pos_left (lt_of_lt_of_le hw hω) hr.le
  have hsig0 : 0 ≤ sig := nonneg_of_mul_nonneg_left (hsig ▸ mul_nonneg ht hw.le) hr
  have hhN : 0 ≤ h * r * N := by positivity
  have hmu0 : 0 ≤ mu := nonneg_of_mul_nonneg_left (by rw [hmu]; linarith only [hsig0, hhN]) hlam
  have haS : tau ≤ a * S := by have := mul_pos ha0 hS0; linarith only [hgap, this]
  -- the four terms of the second velocity coordinate, each against `S`
  have n1 : lam * (a * N) ≤ lam * (5 / 12 * a) * S := by
    have := mul_le_mul_of_nonneg_left (show N ≤ 5 / 12 * S by linarith only [hNM, hS]) (mul_pos hlam ha0).le
    linarith only [this]
  have hea : a * a ≤ e ^ 2 * r ^ 2 := by
    have := mul_le_mul he he ha0.le (mul_pos he0 hr).le
    linarith only [this]
  have haN : a * a * N ≤ e ^ 2 * w := by
    have h1 := mul_le_mul_of_nonneg_right hea hN.le
    have h2 := mul_le_mul_of_nonneg_left hNw (sq_nonneg e)
    linarith only [h1, h2]
  have n2 : tau * (a * N) ≤ 93 / 125 * w * e ^ 2 * S := by
    have h1 := mul_le_mul_of_nonneg_right hgap (mul_pos ha0 hN).le
    have h2 := mul_le_mul_of_nonneg_right haN hS0.le
    linarith only [h1, h2]
  have n3 : sig ≤ 93 / 125 * w * e * S := by
    refine le_of_mul_le_mul_right ?_ hr
    have h1 := mul_le_mul_of_nonneg_right hgap hw.le
    have h2 := mul_le_mul_of_nonneg_right he (mul_pos hS0 hw).le
    rw [hsig]; linarith only [h1, h2]
  have n4 : mu * (a * S) ≤ lam * ((279 / 125 * e ^ 2 * ω + e / 10) * (20 / 7)) * S := by
    have b1 : a * sig ≤ 279 / 125 * e ^ 2 * ω * w := by
      have h1 : a * sig ≤ e * (tau * w) := by
        have := mul_le_mul_of_nonneg_right he hsig0; rw [← hsig]; linarith only [this]
      have h2 : tau ≤ 279 / 125 * (a * N) := by
        have := mul_le_mul_of_nonneg_left (show S ≤ 3 * N by linarith only [hMN, hS]) ha0.le; linarith only [hgap, this]
      have h3 : a * N * w ≤ e * ω * w := by
        have g1 := mul_le_mul_of_nonneg_right he (mul_pos hN hw).le
        have g2 := mul_le_mul_of_nonneg_left hω (mul_pos (mul_pos he0 hr) hN).le
        have g3 := mul_le_mul_of_nonneg_left hNw (mul_pos he0 hω0).le
        linarith only [g1, g2, g3]
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hw.le) he0.le
      have h5 := mul_le_mul_of_nonneg_left h3 he0.le
      linarith only [h1, h4, h5]
    have b2 : a * (h * r * N) ≤ e * w := by
      have g1 := mul_le_mul_of_nonneg_right he hhN
      have g2 := mul_le_mul_of_nonneg_right hh1 (mul_pos (pow_pos hr 2) hN).le
      have g3 := mul_le_mul_of_nonneg_left (g2.trans (show 1 * (r ^ 2 * N) ≤ w by linarith only [hNw])) he0.le
      linarith only [g1, g3]
    have b3 : a * (mu * lam) ≤ (279 / 125 * e ^ 2 * ω + e / 10) * (20 / 7 * lam ^ 2) := by
      have hc : 0 ≤ 279 / 125 * e ^ 2 * ω + e / 10 := by positivity
      have := mul_le_mul_of_nonneg_left (show w ≤ 20 / 7 * lam ^ 2 by linarith only [hlam1]) hc
      rw [hmu]; linarith only [b1, b2, this]
    have b4 : a * mu ≤ (279 / 125 * e ^ 2 * ω + e / 10) * (20 / 7 * lam) := by
      refine le_of_mul_le_mul_right ?_ hlam
      linarith only [b3]
    have := mul_le_mul_of_nonneg_right b4 hS0.le
    linarith only [this]
  have tot : (lam + tau) * (a * N) + mu * (a * S) + sig < 32 / 125 * (1 - y) * S := by
    have := mul_lt_mul_of_pos_right hnum hS0
    linarith only [n1, n2, n3, n4, this]
  have hsy : 0 ≤ mu * lam * y := mul_nonneg (mul_nonneg hmu0 hlam.le) hy
  have hdep : 32 / 125 * (a * S) ≤ a * S - tau * (1 - y) := by have := mul_nonneg ht hy; linarith only [hgap, this]
  have hy1' : 0 < 1 - y := by linarith only [hy1]
  have e1 : l = a - r := by linarith only [ha]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sdet, velA, velB]
  · have h1 := mul_pos ha0 (sub_pos.2 hνy)
    have h2 := mul_pos hr hy1'
    subst e1; linarith only [h1, h2]
  · have h1 := mul_le_mul_of_nonneg_left hdep hy1'.le
    have h2 := mul_lt_mul_of_pos_left tot ha0
    have h3 := mul_nonneg ha0.le hsy
    rw [← hS, ← ha]; linarith only [h1, h2, h3]
  · have h1 : 0 ≤ (y - ν) * (a * S - tau * (1 - y)) :=
      mul_nonneg (by linarith only [hνy]) (le_trans (by positivity) hdep)
    have h2 := mul_nonneg hr.le (mul_nonneg hmu0 (mul_pos ha0 hS0).le)
    have h3 : 0 ≤ r * tau * (a * N) := by positivity
    have h4 := mul_nonneg (mul_nonneg hr.le hsig0) hy1'.le
    have h5 : r * (h * r * N / 10 * y) ≤ r * (lam * (r * N)) := by
      have := mul_le_mul_of_nonneg_left hyl (mul_pos (mul_pos hr hr) hN).le
      linarith only [this]
    have h6 : r * (lam * (r * N)) < r * (lam * (a * N)) + r * sig * (1 - y) + r * tau * (a * N) +
        (y - ν) * (a * S - tau * (1 - y)) := by
      have g1 : r * (lam * (r * N)) ≤ r * (lam * (a * N)) := by
        have := mul_le_mul_of_nonneg_left hra (mul_pos (mul_pos hr hlam) hN).le
        linarith only [this]
      have g2 : 0 < (y - ν) * (a * S - tau * (1 - y)) :=
        mul_pos (by linarith only [hνy]) (lt_of_lt_of_le (by positivity) hdep)
      linarith only [h3, h4, g1, g2]
    have h7 : r * (mu * lam * y) = r * (sig * y) + r * (h * r * N / 10 * y) := by rw [hmu]; ring
    rw [← hS, ← ha]; subst e1; linarith only [h2, h5, h6, h7]

/-- The corner at `O`. -/
theorem cone_O {N M L lam tau mu sig l r q h k w η z : ℝ} (hl : l ≤ 1 / 10) (hr : 0 < r) (hr1 : r ≤ 1)
    (hN : 0 < N) (hMN : M ≤ N) (hML : M ≤ L) (hL : L ≤ M + l * (N - M)) (hh : 1 / 5 ≤ h) (hhk : h ≤ k)
    (hqk : 0 ≤ q + 2 * k) (hqk3 : q + 2 * k ≤ 25 / 8) (hkq : k - q ≤ 3 / 5) (hAC : (k - q) * N ≤ 2 * (N - M))
    (hz : 9 / 10 ≤ z) (hz1 : z < 1) (hη : η + lam * k ≤ 1 / 4) (hw6 : w ≤ r / 6) (hlam : 0 < lam)
    (hw : 0 ≤ w) (ht : 0 < tau) (htN : tau ≤ 13 / 5 * (r * N)) (hsig : sig * r = tau * w) (hmu : mu * lam = sig + h * r * N / 10)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1 / 2) (hlt : lam + tau ≤ 3 / 5) (hwl : 3 * w + lam * r ≤ 3 / 5 * r) :
    Cone N M L lam tau mu sig (-h) h z (-q) k η 0 0 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, z = 1 - t := ⟨1 - z, by ring⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 2 * N - M - L := ⟨_, rfl⟩
  have ht0 : 0 < t := by linarith only [hz1]
  have hh0 : 0 < h := by linarith only [hh, hz, hz1]
  have hNM : 0 ≤ N - M := by linarith only [hMN]
  have hV1 : 19 / 10 * (N - M) ≤ V := by
    have := mul_le_mul_of_nonneg_right hl hNM; rw [hV]; linarith only [hL, this]
  have hV2 : V ≤ 2 * (N - M) := by linarith only [hML, hV]
  have hV0 : 0 ≤ V := by linarith only [hMN, hV1]
  have hhV : 0 ≤ h * V := mul_nonneg hh0.le hV0
  have hhNM : 0 ≤ h * (N - M) := mul_nonneg hh0.le hNM
  have hsig0 : 0 ≤ sig := nonneg_of_mul_nonneg_left (hsig ▸ mul_nonneg ht.le hw) hr
  have hsig6 : sig ≤ tau / 6 := by
    refine le_of_mul_le_mul_right ?_ hr
    have := mul_le_mul_of_nonneg_left hw6 ht.le
    linarith only [hsig, this]
  have hlk : lam * h ≤ lam * k := mul_le_mul_of_nonneg_left hhk hlam.le
  have hrN : 0 < r * N := mul_pos hr hN
  have hW : 13 / 20 ≤ 1 - t - η - lam * (k - h) := by have := mul_pos hlam hh0; linarith only [hη, hz, this]
  have hA0 : 0 < tau * t + h * V := by have := mul_pos ht ht0; linarith only [hhV, this]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sdet, velA, velB]
  · have h1 := mul_le_mul_of_nonneg_left hη hh0.le
    have h2 : (q + 2 * k) * (t - lam * h) ≤ 5 / 16 := by
      have g1 := mul_nonneg hqk (mul_pos hlam hh0).le
      have g2 := mul_le_mul hqk3 (show t ≤ 1 / 10 by linarith only [hz]) ht0.le (by norm_num)
      linarith only [g1, g2]
    linarith only [hh, hz, hz1, h1, h2]
  · -- the second coordinate of the velocity is `-Br`
    have key : 0 < (1 - t - η - lam * (k - h)) * (tau * t + h * V) -
        (3 * h - q - 2 * k) * ((lam + tau) * (h * (N - M)) + mu * (h * V) + h * r * N / 10 * (1 - t) - sig * t) := by
      have k1 := mul_le_mul_of_nonneg_right hW hA0.le
      have htt := mul_pos ht ht0
      have hz0 : 0 ≤ h * r * N / 10 * (1 - t) := by
        have : 0 ≤ h * r * N := by positivity
        exact mul_nonneg (by linarith only [this]) (by linarith only [hz, hz1])
      have c1 : (lam + tau) * (h * (N - M)) ≤ 3 / 5 * (10 / 19 * (h * V)) := by
        have g1 := mul_le_mul_of_nonneg_right hlt hhNM
        have g2 := mul_le_mul_of_nonneg_left hV1 hh0.le
        linarith only [g1, g2]
      have c2 : mu * (h * V) ≤ 1 / 2 * (h * V) := mul_le_mul_of_nonneg_right hmu1 hhV
      have c3 : 0 ≤ (lam + tau) * (h * (N - M)) := mul_nonneg (by linarith only [hlam, ht]) hhNM
      have c4 : 0 ≤ mu * (h * V) := mul_nonneg hmu0 hhV
      rcases le_total (3 * h - q - 2 * k) 0 with hp | hp
      · have d1 := mul_nonneg (neg_nonneg.2 hp) (add_nonneg (add_nonneg c3 c4) hz0)
        have d2 : -(3 * h - q - 2 * k) * (sig * t) ≤ 25 / 8 * (tau / 6 * t) := by
          refine mul_le_mul (by linarith only [hh, hqk3, hz, hz1]) (mul_le_mul_of_nonneg_right hsig6 ht0.le) ?_ (by norm_num)
          exact mul_nonneg hsig0 ht0.le
        linarith only [hhV, hA0, k1, d1, d2]
      · have hpk : 3 * h - q - 2 * k ≤ k - q := by linarith only [hhk]
        have d1 : (3 * h - q - 2 * k) * ((lam + tau) * (h * (N - M)) + mu * (h * V)) ≤
            3 / 5 * (3 / 5 * (10 / 19 * (h * V)) + 1 / 2 * (h * V)) :=
          mul_le_mul (hpk.trans hkq) (by linarith only [c1, c2]) (by linarith only [c3, c4]) (by norm_num)
        have d2 : (3 * h - q - 2 * k) * N ≤ 20 / 19 * V := by
          have := mul_le_mul_of_nonneg_right hpk hN.le; linarith only [hAC, hV1, this]
        have d3 : (3 * h - q - 2 * k) * (h * r * N / 10 * (1 - t)) ≤ 2 / 19 * (h * V) := by
          have hrt : h * (r * (1 - t)) ≤ h := by
            have : r * (1 - t) ≤ 1 := by
              have := mul_le_mul hr1 (show 1 - t ≤ 1 by linarith only [hz1]) (by linarith only [hz, hz1]) zero_le_one
              linarith only [this]
            have := mul_le_mul_of_nonneg_left this hh0.le; linarith only [this]
          have g0 := mul_nonneg hp hN.le
          have g1 := mul_le_mul_of_nonneg_left hrt g0
          have g2 := mul_le_mul_of_nonneg_left d2 hh0.le
          linarith only [g1, g2]
        have d4 : 0 ≤ (3 * h - q - 2 * k) * (sig * t) := mul_nonneg hp (mul_nonneg hsig0 ht0.le)
        linarith only [hA0, k1, htt, d1, d3, d4]
    have e2 : mu * lam * (1 - t) = sig * (1 - t) + h * r * N / 10 * (1 - t) := by rw [hmu]; ring
    have e3 := congrArg (fun u => (3 * h - q - 2 * k) * u) e2
    subst hV
    linarith only [e3, key]
  · have key : 0 < 3 * h * ((lam + tau) * (h * (N - M)) + mu * (h * V) + h * r * N / 10 * (1 - t) - sig * t) -
        (lam * h - t) * (tau * t + h * V) := by
      have d1 : lam * h * (h * V) ≤ 3 * h * (lam * (h * (N - M))) := by
        have g1 := mul_le_mul_of_nonneg_left hV2 (mul_pos hlam (mul_pos hh0 hh0)).le
        have g2 := mul_nonneg (mul_pos hlam (mul_pos hh0 hh0)).le hNM
        linarith only [g1, g2]
      have d2 : 0 ≤ 3 * h * (tau * (h * (N - M))) := by positivity
      have d3 : 0 ≤ 3 * h * (mu * (h * V)) := by positivity
      have d4 : 0 ≤ t * (h * V) := mul_nonneg ht0.le hhV
      have d5 : 0 < 3 * h * (h * r * N / 10 * (1 - t)) - 3 * h * (sig * t) - lam * h * (tau * t) + t * (tau * t) := by
        refine pos_of_mul_pos_left (b := r) ?_ hr.le
        have g1 := mul_le_mul_of_nonneg_left hwl (mul_pos (mul_pos ht hh0) ht0).le
        have g2 : 0 ≤ tau * r * (t - 3 / 10 * h) ^ 2 := by positivity
        have g3 := mul_le_mul_of_nonneg_left htN (mul_pos hr (pow_pos hh0 2)).le
        have g4 : 0 < h ^ 2 * r * (r * N) := by positivity
        have g5 := mul_le_mul_of_nonneg_left hz g4.le
        have g6 : 3 * h * (sig * t) * r = 3 * h * t * (tau * w) := by rw [← hsig]; ring
        linarith only [g1, g2, g3, g4, g5, g6]
      linarith only [d1, d2, d3, d4, d5]
    have e2 : mu * lam * (1 - t) = sig * (1 - t) + h * r * N / 10 * (1 - t) := by rw [hmu]; ring
    have e3 := congrArg (fun u => h * u) e2
    subst hV
    linarith only [e3, key]

/-- The corner at `X`; as `cone_X`, but only the combination `η + lam k` has to be positive. -/
theorem cone_X' {N M L lam tau mu sig l r q k η y ν : ℝ} (hl : 0 < l) (hr : 0 < r) (hN : 0 < N) (hM : 0 ≤ M)
    (hlam : 0 ≤ lam) (ht : 0 < tau) (hmu : 0 ≤ mu) (hν : ν ≤ 0) (hqk : 0 ≤ q + 2 * k) (hη : 0 < η + lam * k)
    (hy : ν < y) (hyr : (y - ν) * tau ≤ r * sig) (hsig : 0 ≤ sig) (hmul : sig ≤ mu * lam)
    (hv : l * (M + 2 * N) ≤ tau * (1 - ν)) :
    Cone N M L lam tau mu sig l 0 ν (l + r) 0 y (-q) k η := by
  have a1 : 0 < l * N := mul_pos hl hN
  have a2 : 0 ≤ l * (M + 2 * N) := mul_nonneg hl.le (by linarith)
  have a3 : 0 < (lam + tau) * (l * N) := mul_pos (by linarith) a1
  have a4 : 0 ≤ mu * (l * (M + 2 * N)) := mul_nonneg hmu a2
  have a5 : 0 ≤ mu * lam * -ν := mul_nonneg (mul_nonneg hmu hlam) (by linarith)
  have hA : 0 < η + lam * k - ν := by linarith
  have b1 : 0 < (lam + tau) * (l * N) + mu * (l * (M + 2 * N)) + mu * lam * -ν + sig := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sdet, velA, velB]
  · have := mul_pos hr hA
    have h2 : 0 ≤ (y - ν) * (q + 2 * k + l) := mul_nonneg (by linarith) (by linarith)
    linarith
  · have h1 := mul_pos hr a3
    have h2 := mul_nonneg hr.le a4
    have h3 : 0 ≤ r * -ν * (mu * lam - sig) := mul_nonneg (mul_nonneg hr.le (by linarith)) (by linarith)
    have h4 : 0 ≤ (r * sig - (y - ν) * tau) * (1 - ν) := mul_nonneg (by linarith) (by linarith)
    have h5 : 0 ≤ (y - ν) * (l * (M + 2 * N)) := mul_nonneg (by linarith) a2
    linarith
  · have h1 : 0 ≤ (tau * (1 - ν) - l * (M + 2 * N)) * (η + lam * k - ν) := mul_nonneg (by linarith) hA.le
    have h2 := mul_pos (show 0 < q + 2 * k + l by linarith) b1
    linarith

/-- `Z` is strictly inside the shadow of the triangle `A Q Y`: the four determinants. -/
theorem Z_hidden {lam l r q k w ν η y : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 10) (hr : 0 < r) (hr1 : r ≤ 1)
    (hqk : 0 ≤ q + 2 * k) (hqk2 : 2 - l ≤ q + 2 * k) (hk1 : k ≤ 21 / 20) (hw : 0 < w) (hlw : 3 * w ≤ lam)
    (hwl : w + lam ≤ 1 / 2) (hν : ν ≤ 0) (hνw : -(7 / 10 * w) ≤ ν) (hη0 : -(w / 10) ≤ η) (hη : η ≤ 3 / 5 * w)
    (hηk : η + lam * k ≤ 1 / 4) (hy0 : 0 ≤ y) (hy : y ≤ w) (hy1 : y ≤ 1 / 10)
    (hm : 11 / 25 ≤ l + r + q - k * r) (hT : 2 + (q + 2 * k + 1 / 5) * w + lam * (q + k * l) < q + 2 * k) :
    0 < sdet lam (l + r - -q) (0 - k) (y - η) (0 - -q) (0 - k) (1 - η) ∧
    0 < sdet lam (l + r - -q) (0 - k) (y - η) (l - -q) (1 - k) (ν + w - η) ∧
    0 < sdet lam (0 - (l + r)) (0 - 0) (1 - y) (l - (l + r)) (1 - 0) (ν + w - y) ∧
    0 < sdet lam (-q - 0) (k - 0) (η - 1) (l - 0) (1 - 0) (ν + w - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sdet]
  · have h1 := mul_pos (show 0 < l + r by linarith only [hl, hr]) (show 0 < 1 - (η + lam * k) by linarith only [hl, hl1, hηk])
    have h2 := mul_nonneg hqk (show 0 ≤ 1 - y by linarith only [hl, hl1, hlw, hwl, hy])
    linarith only [h1, h2]
  · have h1 := mul_le_mul_of_nonneg_right hlw (show 0 ≤ l + r + q - k * r by linarith only [hl, hl1, hm])
    have h2 := mul_le_mul_of_nonneg_left (show 3 / 10 * w ≤ ν + w by linarith only [hνw])
      (show 0 ≤ l + r + (q + 2 * k) by linarith only [hl, hl1, hr, hqk2])
    have h3 := mul_le_mul_of_nonneg_left hη (show 0 ≤ 2 + r by linarith only [hl, hl1, hr])
    have h4 := mul_le_mul_of_nonneg_right hy (show 0 ≤ l + (q + 2 * k) - 2 by linarith only [hqk2])
    have h5 := mul_le_mul_of_nonneg_left hm hw.le
    have h6 := mul_le_mul_of_nonneg_left hr1 hw.le
    have h7 := mul_le_mul_of_nonneg_left hk1 hw.le
    have h8 := mul_le_mul_of_nonneg_left hk1 (mul_pos hw hr).le
    linarith only [hw, h1, h2, h3, h4, h5, h6, h7, h8]
  · have h1 := mul_le_mul_of_nonneg_left (show ν + w - y + lam ≤ 1 / 2 by linarith only [hwl, hν, hy0])
      (show 0 ≤ l + r by linarith only [hl, hr])
    have h2 := mul_le_mul_of_nonneg_left (show 9 / 10 ≤ 1 - y by linarith only [hy1]) (show 0 ≤ r + 2 by linarith only [hl, hl1, hr])
    linarith only [hl, hl1, hr, h1, h2]
  · have h1 := mul_nonneg hqk (neg_nonneg.2 hν)
    have h2 := mul_le_mul_of_nonneg_left hη0 (show 0 ≤ 2 - l by linarith only [hl, hl1])
    have h3 := mul_pos hl hw
    linarith only [hl, hT, h1, h2, h3]

/-- `tau = 0.6 (depth of Q) + 0.4 (depth of A)`. -/
noncomputable def tauOf (N M L l r q k : ℝ) : ℝ :=
  3 / 5 * ((l + r) * (M + 2 * N)) + 2 / 5 * (k * (L + 2 * M) - q * (M + 2 * N))

/-- The numeric condition of `cone_Q` with `ω = w / r`, `e = 11 / 10`. -/
private theorem num_Q {lam l r w y : ℝ} (hlr : l ≤ r / 10) (hr : 3067 / 10000 ≤ r) (hr1 : r ≤ 1) (hw : 0 < w)
    (hw1 : w ≤ 1 / 28) (hlam : 0 < lam) (hlam1 : lam ≤ 1134 / 10000) (hy : y ≤ 1 / 20) :
    lam * (5 / 12 * (l + r) + (279 / 125 * (11 / 10) ^ 2 * (w / r) + (11 / 10) / 10) * (20 / 7)) +
      93 / 125 * w * (11 / 10 + (11 / 10) ^ 2) < 32 / 125 * (1 - y) := by
  have hr0 : 0 < r := by linarith
  have f1 : 5 / 12 * (l + r) + (279 / 125 * (11 / 10) ^ 2 * (w / r) + (11 / 10) / 10) * (20 / 7) ≤ 143 / 100 := by
    refine le_of_mul_le_mul_right ?_ hr0
    have e1 : w / r * r = w := div_mul_cancel₀ _ hr0.ne'
    linarith only [hr, hw, hw1, e1, mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr1), mul_le_mul_of_nonneg_right hlr hr0.le]
  linarith only [hw, hw1, hlam1, hy, mul_le_mul_of_nonneg_left f1 hlam.le]

namespace NeedleBounds
variable {N M L l r q h k w x ν η z y lam mu sig : ℝ}

/-- `tau` is between `0.6` and `0.744` times the depth of `Q`. -/
theorem tauOf_le (B : NeedleBounds N M L l r q h k w x ν η z y) : tauOf N M L l r q k ≤ 93 / 125 * ((l + r) * (M + 2 * N)) := by
  unfold tauOf; linarith [B.depth_A_le_depth_Q]

theorem lam_le (B : NeedleBounds N M L l r q h k w x ν η z y) (hlam2 : lam ^ 2 = 9 / 25 * w) : lam ≤ 1134 / 10000 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [hlam2]; linarith [B.w_le]

/-- The depth of `A` is at least `-0.158 r N`. -/
theorem depth_A_ge (B : NeedleBounds N M L l r q h k w x ν η z y) :
    -(158 / 1000 * (r * N)) ≤ k * (L + 2 * M) - q * (M + 2 * N) := by
  linarith [B.q_le, mul_le_mul_of_nonneg_left B.M_le_L B.k_pos.le,
    mul_nonneg (show 0 ≤ k - q by linarith [B.lq_le, B.l_pos]) B.M_pos.le]

/-- **All corners except the one at `A`**, and `Z` hidden, from the bounds of a needle. -/
theorem cones (B : NeedleBounds N M L l r q h k w x ν η z y)
    (hlam : 0 < lam) (hlam2 : lam ^ 2 = 9 / 25 * w) (hsig : sig * r = tauOf N M L l r q k * w)
    (hmu : mu * lam = sig + h * r * N / 10) :
    Cone N M L lam (tauOf N M L l r q k) mu sig 0 0 0 (l + r) 0 y (-q) k η ∧
    Cone N M L lam (tauOf N M L l r q k) mu sig l 0 ν (l + r) 0 y (-q) k η ∧
    Cone N M L lam (tauOf N M L l r q k) mu sig (l + r) 0 y 0 0 1 l 0 ν ∧
    Cone N M L lam (tauOf N M L l r q k) mu sig (-h) h z (-q) k η 0 0 1 ∧
    Cone N M L lam (tauOf N M L l r q k) mu sig 0 0 1 (-h) h z (l + r) 0 y ∧
    0 < sdet lam (l + r - -q) (0 - k) (y - η) (0 - -q) (0 - k) (1 - η) ∧
    0 < sdet lam (l + r - -q) (0 - k) (y - η) (l - -q) (1 - k) (ν + w - η) ∧
    0 < sdet lam (0 - (l + r)) (0 - 0) (1 - y) (l - (l + r)) (1 - 0) (ν + w - y) ∧
    0 < sdet lam (-q - 0) (k - 0) (η - 1) (l - 0) (1 - 0) (ν + w - 1) := by
  have t1 := B.tauOf_le
  have t2 : 1 / 5 * ((l + r) * (M + 2 * N)) ≤ tauOf N M L l r q k := by
    unfold tauOf
    linarith [B.depth_A_ge, mul_pos B.r_pos B.N_pos, mul_pos B.l_pos B.N_pos, mul_pos B.lr_pos B.M_pos]
  have l0 := B.l_pos
  have r0 := B.r_pos
  have k0 := B.k_pos
  have w0 := B.w_pos
  have N0 := B.N_pos
  have ha := B.lr_pos
  have hS : 0 < M + 2 * N := by linarith only [N0, B.M_pos]
  generalize tauOf N M L l r q k = tau at *
  have hZQ := mul_pos ha hS
  have t0 : 0 < tau := by linarith
  have hrN := mul_pos r0 N0
  have t3 : tau ≤ 2456 / 1000 * (r * N) := by
    have := mul_le_mul (show l + r ≤ 11 / 10 * r by linarith only [l0, B.l_le_r]) (show M + 2 * N ≤ 3 * N by linarith only [B.M_le]) hS.le
      (by linarith only [r0])
    linarith
  have wr : w ≤ r / 8 := by linarith only [w0, B.w_le, B.r_ge]
  have y0 := B.y_nonneg
  have Nw : r ^ 2 * N ≤ w := by linarith only [B.rN_le, mul_nonneg y0 w0.le, mul_pos l0 hrN]
  have hrN8 : r * N ≤ 1 / 8 := le_of_mul_le_mul_right (by linarith only [wr, Nw]) r0
  have lam1 := B.lam_le hlam2
  have lam3 : 3 * w ≤ lam := by
    refine le_of_sq_le_sq ?_ hlam.le
    rw [hlam2]; linarith only [w0, mul_le_mul_of_nonneg_left B.w_le w0.le]
  have hlk : lam * k ≤ 117 / 1000 := by linarith only [w0, lam1, lam3, mul_le_mul lam1 B.k_le k0.le (by norm_num)]
  have η0 := B.η_ge
  have η1 := B.η_le
  have hηk0 : 0 < η + lam * k := by linarith only [w0, η0, mul_le_mul lam3 B.k_ge (by norm_num) hlam.le]
  have hηk : η + lam * k ≤ 1 / 4 := by linarith only [w0, lam1, lam3, hlk, η1, B.ν_nonpos]
  have sig0 : 0 < sig := pos_of_mul_pos_left (hsig ▸ mul_pos t0 w0) r0.le
  have hsm : sig < mu * lam := by rw [hmu]; linarith only [mul_pos (mul_pos B.h_pos r0) N0]
  have mu0 : 0 < mu := pos_of_mul_pos_left (sig0.trans hsm) hlam.le
  have yw := B.y_le_w
  have hqk0 : 0 ≤ q + 2 * k := by linarith only [k0, B.q_nonneg]
  have hq2 : 228 / 100 ≤ q + 2 * k := by linarith only [B.D_le, B.k_ge]
  have hyν : ν < y := by linarith only [B.ν_lt_y, mul_pos r0 (w0.trans_le B.w_le_x)]
  have mu1 : mu ≤ 1 / 2 := by
    have u1 : lam ≤ 17 / 40 * r := by linarith only [w0, wr, lam1, B.r_ge]
    have u2 : sig ≤ tau / 8 := le_of_mul_le_mul_right (by linarith only [hsig, mul_le_mul_of_nonneg_left wr t0.le]) r0
    have u3 : mu * lam ≤ 407 / 1000 * (r * N) := by
      rw [hmu]; linarith only [t3, u2, mul_le_mul_of_nonneg_right B.h_le_one hrN.le]
    have u4 : mu * lam * lam ≤ 1 / 2 * lam * lam := by
      linarith [mul_le_mul u3 u1 hlam.le (by linarith only [sig0, hsm, u3])]
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_right u4 hlam) hlam
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine cone_one t0 sig0.le hqk0 hηk0 ?_ ?_
    · refine lt_of_mul_lt_mul_right ?_ r0.le
      have := mul_lt_mul_of_pos_left (show r * y < (l + r) * w by linarith only [mul_le_mul_of_nonneg_left yw r0.le, mul_pos l0 w0]) t0
      rw [show (l + r) * sig * r = (l + r) * (tau * w) by rw [← hsig]; ring]; linarith only [this]
    · linarith only [mul_pos ha hηk0, mul_nonneg y0 hqk0]
  · refine cone_X' l0 r0 N0 B.M_pos.le hlam.le t0 mu0.le B.ν_nonpos hqk0 hηk0 hyν ?_ sig0.le hsm.le ?_
    · linarith [mul_le_mul_of_nonneg_right (show y - ν ≤ w by linarith only [B.y_le]) t0.le]
    · linarith [mul_nonneg t0.le (neg_nonneg.2 B.ν_nonpos),
        mul_le_mul_of_nonneg_right (show l ≤ 1 / 5 * (l + r) by linarith only [l0, B.l_le_r]) hS.le]
  · refine cone_Q (e := 11 / 10) (ω := w / r) l0.le r0 N0 B.M_le B.M_ge_N B.h_pos.le B.h_le_one w0 Nw y0
      (by linarith only [w0, lam1, lam3, yw]) hyν t0.le t1 hsig hlam (by linarith only [hlam2, w0]) hmu ?_
        (by linarith only [l0, B.l_le_r]) (by rw [div_mul_cancel₀ _ r0.ne'])
      (num_Q (by linarith only [l0, B.l_le_r]) B.r_ge B.r_le w0 B.w_le hlam lam1 (by linarith only [w0, lam1, lam3, yw]))
    linarith only [w0, lam3, yw, mul_le_mul_of_nonneg_right B.h_le_one y0]
  · refine cone_O (by linarith only [B.l_le]) r0 B.r_le N0 B.M_le B.M_le_L B.L_le (by linarith only [B.h_ge]) B.h_le hqk0
      (by linarith only [l0, w0, lam1, lam3, B.lq_le, B.k_le]) B.D_le B.AC_le (by linarith only [B.z_lb, B.h_le_one]) B.z_lt hηk
        (by linarith only [r0, wr]) hlam w0.le t0
      (by linarith only [t1, t2, t3]) hsig hmu mu0.le mu1 (by linarith only [t3, hrN8, lam1]) ?_
    linarith only [r0, wr, mul_le_mul_of_nonneg_right lam1 r0.le]
  · refine cone_Y B.h_pos ha B.z_lt.le ?_ hsm
    linarith [mul_le_mul lam1 (show l + r ≤ 11 / 10 by linarith only [B.l_le, B.r_le]) ha.le (by norm_num), B.w_le]
  · refine Z_hidden l0 (by linarith only [B.l_le]) r0 B.r_le hqk0 (by linarith only [l0, hq2]) (by linarith only [B.k_le]) w0 lam3
      (by linarith only [lam1, lam3])
      B.ν_nonpos (by linarith only [w0, η0, η1]) (by linarith only [w0, η0]) (by linarith only [η1, B.ν_nonpos]) hηk y0 yw
        (by linarith only [w0, lam1, lam3, yw]) B.mr_ge ?_
    have hq := B.lq_le
    have a1 := mul_le_mul_of_nonneg_left B.w_le (show 0 ≤ q + 2 * k + 1 / 5 by linarith only [hq2])
    have a2 := mul_le_mul_of_nonneg_right lam1 (add_nonneg B.q_nonneg (mul_pos k0 l0).le)
    linarith only [hq2, hq, a1, a2, mul_le_mul_of_nonneg_right B.k_le l0.le, B.l_le]

end NeedleBounds

end Minimality.H29.NeedleMotion
