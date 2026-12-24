module

public import Minimality.Type29.NeedleMotion

@[expose] public section

set_option autoImplicit false

/-!
# Type 29, the needle motion: the corners at `Q` and `O`, and `Z` inside the triangle `A Q Y`

The lemmas are about real numbers only. The letters are those of `hasInwardMotion_of_cones`. The parameters of the motion are
`tau` (a depth between the depths of `A` and `Q`), `sig = tau w / r` and `mu` with `mu lam = sig + h r N / 10`, and `lam ^ 2` is
about `0.36 w`. The structure `ConeBounds` lists the numeric bounds that are used; it implies every condition of
`hasInwardMotion_of_cones` except the corner at `A`.
-/

namespace Minimality.H29.NeedleMotion

/-- The corner at `Q`. The gain is the difference `(l + r) (M + 2 N) - tau` of the depths; `e` bounds `(l + r) / r` and `ω`
bounds `w / r`. -/
theorem cone_Q {N M L lam tau mu sig l r h w y ν e ω : ℝ} (hl : 0 ≤ l) (hr : 0 < r) (hN : 0 < N)
    (hMN : M ≤ N) (hNM : 2 / 5 * N ≤ M) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hw : 0 < w) (hNw : r ^ 2 * N ≤ w)
    (hy : 0 ≤ y) (hy1 : y < 1) (hνy : ν < y) (ht : 0 ≤ tau) (hgap : tau ≤ 91 / 125 * ((l + r) * (M + 2 * N)))
    (hsig : sig * r = tau * w) (hlam : 0 < lam) (hlam1 : 35 / 100 * w ≤ lam ^ 2) (hmu : mu * lam = sig + h * r * N / 10)
    (hyl : h * y ≤ 10 * lam) (he : l + r ≤ e * r) (hω : w ≤ ω * r)
    (hnum : lam * (5 / 12 * (l + r) + (273 / 125 * e ^ 2 * ω + e / 10) * (20 / 7)) + 91 / 125 * w * (e + e ^ 2) <
      34 / 125 * (1 - y)) :
    Cone N M L lam tau mu sig (l + r) 0 y 0 0 1 l 0 ν := by
  obtain ⟨S, hS⟩ : ∃ S, S = M + 2 * N := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = l + r := ⟨_, rfl⟩
  rw [← hS] at hgap
  rw [← ha] at hgap he hnum
  have hS0 : 0 < S := by linarith
  have ha0 : 0 < a := by linarith
  have hra : r ≤ a := by linarith
  have he0 : 0 < e := pos_of_mul_pos_left (lt_of_lt_of_le ha0 he) hr.le
  have hω0 : 0 < ω := pos_of_mul_pos_left (lt_of_lt_of_le hw hω) hr.le
  have hsig0 : 0 ≤ sig := nonneg_of_mul_nonneg_left (hsig ▸ mul_nonneg ht hw.le) hr
  have hhN : 0 ≤ h * r * N := by positivity
  have hmu0 : 0 ≤ mu := nonneg_of_mul_nonneg_left (by rw [hmu]; linarith) hlam
  have haS : tau ≤ a * S := by have := mul_pos ha0 hS0; linarith
  -- the four terms of the second velocity coordinate, each against `S`
  have n1 : lam * (a * N) ≤ lam * (5 / 12 * a) * S := by
    have := mul_le_mul_of_nonneg_left (show N ≤ 5 / 12 * S by linarith) (mul_pos hlam ha0).le
    linarith
  have hea : a * a ≤ e ^ 2 * r ^ 2 := by
    have := mul_le_mul he he ha0.le (mul_pos he0 hr).le
    linarith
  have haN : a * a * N ≤ e ^ 2 * w := by
    have h1 := mul_le_mul_of_nonneg_right hea hN.le
    have h2 := mul_le_mul_of_nonneg_left hNw (sq_nonneg e)
    linarith
  have n2 : tau * (a * N) ≤ 91 / 125 * w * e ^ 2 * S := by
    have h1 := mul_le_mul_of_nonneg_right hgap (mul_pos ha0 hN).le
    have h2 := mul_le_mul_of_nonneg_right haN hS0.le
    linarith
  have n3 : sig ≤ 91 / 125 * w * e * S := by
    refine le_of_mul_le_mul_right ?_ hr
    have h1 := mul_le_mul_of_nonneg_right hgap hw.le
    have h2 := mul_le_mul_of_nonneg_right he (mul_pos hS0 hw).le
    rw [hsig]; linarith
  have n4 : mu * (a * S) ≤ lam * ((273 / 125 * e ^ 2 * ω + e / 10) * (20 / 7)) * S := by
    have b1 : a * sig ≤ 273 / 125 * e ^ 2 * ω * w := by
      have h1 : a * sig ≤ e * (tau * w) := by
        have := mul_le_mul_of_nonneg_right he hsig0; rw [← hsig]; linarith
      have h2 : tau ≤ 273 / 125 * (a * N) := by
        have := mul_le_mul_of_nonneg_left (show S ≤ 3 * N by linarith) ha0.le; linarith
      have h3 : a * N * w ≤ e * ω * w := by
        have g1 := mul_le_mul_of_nonneg_right he (mul_pos hN hw).le
        have g2 := mul_le_mul_of_nonneg_left hω (mul_pos (mul_pos he0 hr) hN).le
        have g3 := mul_le_mul_of_nonneg_left hNw (mul_pos he0 hω0).le
        linarith
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hw.le) he0.le
      have h5 := mul_le_mul_of_nonneg_left h3 he0.le
      linarith
    have b2 : a * (h * r * N) ≤ e * w := by
      have g1 := mul_le_mul_of_nonneg_right he hhN
      have g2 := mul_le_mul_of_nonneg_right hh1 (mul_pos (pow_pos hr 2) hN).le
      have g3 := mul_le_mul_of_nonneg_left (g2.trans (show 1 * (r ^ 2 * N) ≤ w by linarith)) he0.le
      linarith
    have b3 : a * (mu * lam) ≤ (273 / 125 * e ^ 2 * ω + e / 10) * (20 / 7 * lam ^ 2) := by
      have hc : 0 ≤ 273 / 125 * e ^ 2 * ω + e / 10 := by positivity
      have := mul_le_mul_of_nonneg_left (show w ≤ 20 / 7 * lam ^ 2 by linarith) hc
      rw [hmu]; linarith
    have b4 : a * mu ≤ (273 / 125 * e ^ 2 * ω + e / 10) * (20 / 7 * lam) := by
      refine le_of_mul_le_mul_right ?_ hlam
      linarith
    have := mul_le_mul_of_nonneg_right b4 hS0.le
    linarith
  have tot : (lam + tau) * (a * N) + mu * (a * S) + sig < 34 / 125 * (1 - y) * S := by
    have := mul_lt_mul_of_pos_right hnum hS0
    linarith
  have hsy : 0 ≤ mu * lam * y := mul_nonneg (mul_nonneg hmu0 hlam.le) hy
  have hdep : 34 / 125 * (a * S) ≤ a * S - tau * (1 - y) := by have := mul_nonneg ht hy; linarith
  have hy1' : 0 < 1 - y := by linarith
  have e1 : l = a - r := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sdet, velA, velB]
  · have h1 := mul_pos ha0 (sub_pos.2 hνy)
    have h2 := mul_pos hr hy1'
    subst e1; linarith
  · have h1 := mul_le_mul_of_nonneg_left hdep hy1'.le
    have h2 := mul_lt_mul_of_pos_left tot ha0
    have h3 := mul_nonneg ha0.le hsy
    rw [← hS, ← ha]; linarith
  · have h1 : 0 ≤ (y - ν) * (a * S - tau * (1 - y)) :=
      mul_nonneg (by linarith) (le_trans (by positivity) hdep)
    have h2 := mul_nonneg hr.le (mul_nonneg hmu0 (mul_pos ha0 hS0).le)
    have h3 : 0 ≤ r * tau * (a * N) := by positivity
    have h4 := mul_nonneg (mul_nonneg hr.le hsig0) hy1'.le
    have h5 : r * (h * r * N / 10 * y) ≤ r * (lam * (r * N)) := by
      have := mul_le_mul_of_nonneg_left hyl (mul_pos (mul_pos hr hr) hN).le
      linarith
    have h6 : r * (lam * (r * N)) < r * (lam * (a * N)) + r * sig * (1 - y) + r * tau * (a * N) +
        (y - ν) * (a * S - tau * (1 - y)) := by
      have g1 : r * (lam * (r * N)) ≤ r * (lam * (a * N)) := by
        have := mul_le_mul_of_nonneg_left hra (mul_pos (mul_pos hr hlam) hN).le
        linarith
      have g2 : 0 < (y - ν) * (a * S - tau * (1 - y)) :=
        mul_pos (by linarith) (lt_of_lt_of_le (by positivity) hdep)
      linarith
    have h7 : r * (mu * lam * y) = r * (sig * y) + r * (h * r * N / 10 * y) := by rw [hmu]; ring
    rw [← hS, ← ha]; subst e1; linarith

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
  have ht0 : 0 < t := by linarith
  have hh0 : 0 < h := by linarith
  have hNM : 0 ≤ N - M := by linarith
  have hV1 : 19 / 10 * (N - M) ≤ V := by
    have := mul_le_mul_of_nonneg_right hl hNM; rw [hV]; linarith
  have hV2 : V ≤ 2 * (N - M) := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hhV : 0 ≤ h * V := mul_nonneg hh0.le hV0
  have hhNM : 0 ≤ h * (N - M) := mul_nonneg hh0.le hNM
  have hsig0 : 0 ≤ sig := nonneg_of_mul_nonneg_left (hsig ▸ mul_nonneg ht.le hw) hr
  have hsig6 : sig ≤ tau / 6 := by
    refine le_of_mul_le_mul_right ?_ hr
    have := mul_le_mul_of_nonneg_left hw6 ht.le
    linarith
  have hlk : lam * h ≤ lam * k := mul_le_mul_of_nonneg_left hhk hlam.le
  have hrN : 0 < r * N := mul_pos hr hN
  have hW : 13 / 20 ≤ 1 - t - η - lam * (k - h) := by have := mul_pos hlam hh0; linarith
  have hA0 : 0 < tau * t + h * V := by have := mul_pos ht ht0; linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sdet, velA, velB]
  · have h1 := mul_le_mul_of_nonneg_left hη hh0.le
    have h2 : (q + 2 * k) * (t - lam * h) ≤ 5 / 16 := by
      have g1 := mul_nonneg hqk (mul_pos hlam hh0).le
      have g2 := mul_le_mul hqk3 (show t ≤ 1 / 10 by linarith) ht0.le (by norm_num)
      linarith
    linarith
  · -- the second coordinate of the velocity is `-Br`
    have key : 0 < (1 - t - η - lam * (k - h)) * (tau * t + h * V) -
        (3 * h - q - 2 * k) * ((lam + tau) * (h * (N - M)) + mu * (h * V) + h * r * N / 10 * (1 - t) - sig * t) := by
      have k1 := mul_le_mul_of_nonneg_right hW hA0.le
      have htt := mul_pos ht ht0
      have hz0 : 0 ≤ h * r * N / 10 * (1 - t) := by
        have : 0 ≤ h * r * N := by positivity
        exact mul_nonneg (by linarith) (by linarith)
      have c1 : (lam + tau) * (h * (N - M)) ≤ 3 / 5 * (10 / 19 * (h * V)) := by
        have g1 := mul_le_mul_of_nonneg_right hlt hhNM
        have g2 := mul_le_mul_of_nonneg_left hV1 hh0.le
        linarith
      have c2 : mu * (h * V) ≤ 1 / 2 * (h * V) := mul_le_mul_of_nonneg_right hmu1 hhV
      have c3 : 0 ≤ (lam + tau) * (h * (N - M)) := mul_nonneg (by linarith) hhNM
      have c4 : 0 ≤ mu * (h * V) := mul_nonneg hmu0 hhV
      rcases le_total (3 * h - q - 2 * k) 0 with hp | hp
      · have d1 := mul_nonneg (neg_nonneg.2 hp) (add_nonneg (add_nonneg c3 c4) hz0)
        have d2 : -(3 * h - q - 2 * k) * (sig * t) ≤ 25 / 8 * (tau / 6 * t) := by
          refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hsig6 ht0.le) ?_ (by norm_num)
          exact mul_nonneg hsig0 ht0.le
        linarith
      · have hpk : 3 * h - q - 2 * k ≤ k - q := by linarith
        have d1 : (3 * h - q - 2 * k) * ((lam + tau) * (h * (N - M)) + mu * (h * V)) ≤
            3 / 5 * (3 / 5 * (10 / 19 * (h * V)) + 1 / 2 * (h * V)) :=
          mul_le_mul (hpk.trans hkq) (by linarith) (by linarith) (by norm_num)
        have d2 : (3 * h - q - 2 * k) * N ≤ 20 / 19 * V := by
          have := mul_le_mul_of_nonneg_right hpk hN.le; linarith
        have d3 : (3 * h - q - 2 * k) * (h * r * N / 10 * (1 - t)) ≤ 2 / 19 * (h * V) := by
          have hrt : h * (r * (1 - t)) ≤ h := by
            have : r * (1 - t) ≤ 1 := by
              have := mul_le_mul hr1 (show 1 - t ≤ 1 by linarith) (by linarith) zero_le_one
              linarith
            have := mul_le_mul_of_nonneg_left this hh0.le; linarith
          have g0 := mul_nonneg hp hN.le
          have g1 := mul_le_mul_of_nonneg_left hrt g0
          have g2 := mul_le_mul_of_nonneg_left d2 hh0.le
          linarith
        have d4 : 0 ≤ (3 * h - q - 2 * k) * (sig * t) := mul_nonneg hp (mul_nonneg hsig0 ht0.le)
        linarith
    have e2 : mu * lam * (1 - t) = sig * (1 - t) + h * r * N / 10 * (1 - t) := by rw [hmu]; ring
    have e3 := congrArg (fun u => (3 * h - q - 2 * k) * u) e2
    subst hV
    linarith
  · have key : 0 < 3 * h * ((lam + tau) * (h * (N - M)) + mu * (h * V) + h * r * N / 10 * (1 - t) - sig * t) -
        (lam * h - t) * (tau * t + h * V) := by
      have d1 : lam * h * (h * V) ≤ 3 * h * (lam * (h * (N - M))) := by
        have g1 := mul_le_mul_of_nonneg_left hV2 (mul_pos hlam (mul_pos hh0 hh0)).le
        have g2 := mul_nonneg (mul_pos hlam (mul_pos hh0 hh0)).le hNM
        linarith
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
        linarith
      linarith
    have e2 : mu * lam * (1 - t) = sig * (1 - t) + h * r * N / 10 * (1 - t) := by rw [hmu]; ring
    have e3 := congrArg (fun u => h * u) e2
    subst hV
    linarith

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
    (hqk : 0 ≤ q + 2 * k) (hqk2 : 2 - l ≤ q + 2 * k) (hk1 : k ≤ 21 / 20) (hw : 0 < w) (hlw : 12 / 5 * w ≤ lam)
    (hwl : w + lam ≤ 1 / 2) (hν : ν ≤ 0) (hνw : -(3 / 5 * w) ≤ ν) (hη0 : -(w / 10) ≤ η) (hη : η ≤ 3 / 5 * w)
    (hηk : η + lam * k ≤ 1 / 4) (hy0 : 0 ≤ y) (hy : y ≤ w) (hy1 : y ≤ 1 / 10)
    (hm : 11 / 25 ≤ l + r + q - k * r) (hT : 2 + (q + 2 * k + 1 / 5) * w + lam * (q + k * l) < q + 2 * k) :
    0 < sdet lam (l + r - -q) (0 - k) (y - η) (0 - -q) (0 - k) (1 - η) ∧
    0 < sdet lam (l + r - -q) (0 - k) (y - η) (l - -q) (1 - k) (ν + w - η) ∧
    0 < sdet lam (0 - (l + r)) (0 - 0) (1 - y) (l - (l + r)) (1 - 0) (ν + w - y) ∧
    0 < sdet lam (-q - 0) (k - 0) (η - 1) (l - 0) (1 - 0) (ν + w - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sdet]
  · have h1 := mul_pos (show 0 < l + r by linarith) (show 0 < 1 - (η + lam * k) by linarith)
    have h2 := mul_nonneg hqk (show 0 ≤ 1 - y by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hlw (show 0 ≤ l + r + q - k * r by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 2 / 5 * w ≤ ν + w by linarith)
      (show 0 ≤ l + r + (q + 2 * k) by linarith)
    have h3 := mul_le_mul_of_nonneg_left hη (show 0 ≤ 2 + r by linarith)
    have h4 := mul_le_mul_of_nonneg_right hy (show 0 ≤ l + (q + 2 * k) - 2 by linarith)
    have h5 := mul_le_mul_of_nonneg_left hm hw.le
    have h6 := mul_le_mul_of_nonneg_left hr1 hw.le
    have h7 := mul_le_mul_of_nonneg_left hk1 hw.le
    have h8 := mul_le_mul_of_nonneg_left hk1 (mul_pos hw hr).le
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (show ν + w - y + lam ≤ 1 / 2 by linarith) (show 0 ≤ l + r by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 9 / 10 ≤ 1 - y by linarith) (show 0 ≤ r + 2 by linarith)
    linarith
  · have h1 := mul_nonneg hqk (neg_nonneg.2 hν)
    have h2 := mul_le_mul_of_nonneg_left hη0 (show 0 ≤ 2 - l by linarith)
    have h3 := mul_pos hl hw
    linarith

/-- The numeric bounds that hold when a solid of type 29 is close to a needle. -/
structure ConeBounds (N M L l r q h k w ν η z y : ℝ) : Prop where
  l0 : 0 < l
  lr : l ≤ r / 10
  r0 : 1 / 4 ≤ r
  r1 : r ≤ 1
  N0 : 0 < N
  NM : 2 / 5 * N ≤ M
  MN : M ≤ N
  ML : M ≤ L
  LM : L ≤ M + l * (N - M)
  w0 : 0 < w
  w1 : w ≤ 447 / 10000
  wr : w ≤ r / 8
  Nw : r ^ 2 * N ≤ w
  h0 : 1 / 5 ≤ h
  h1 : h ≤ 1
  hk : h ≤ k
  k0 : 4 / 5 ≤ k
  k1 : k ≤ 21 / 20
  qk : q + 2 * k ≤ 25 / 8
  mr : 11 / 25 ≤ l + r + q - k * r
  AC : (k - q) * N ≤ 2 * (N - M)
  kq : k - q ≤ 3 / 5
  ν0 : ν ≤ 0
  ν1 : -(3 / 5 * w) ≤ ν
  η0 : -(w / 10) ≤ η
  η1 : η ≤ 3 / 5 * w
  z0 : 9 / 10 ≤ z
  z1 : z < 1
  y0 : 0 ≤ y
  yν : ν < y
  yw : y - ν ≤ w
  yr : r * y < (l + r) * w
  gap : 17 / 25 * ((l + r) * (M + 2 * N)) ≤ (l + r) * (M + 2 * N) - (k * (L + 2 * M) - q * (M + 2 * N))
  gap2 : -((l + r) * (M + 2 * N)) ≤ k * (L + 2 * M) - q * (M + 2 * N)
  T3 : ∀ lam : ℝ, 0 < lam → lam ^ 2 = 9 / 25 * w → 2 + (q + 2 * k + 1 / 5) * w + lam * (q + k * l) < q + 2 * k

/-- The bounds are consistent: one numerical instance. -/
example : ConeBounds (1 / 25) (3 / 100) (3 / 100) (1 / 100) (1 / 2) (7 / 10) (3 / 5) 1 (1 / 50) (-1 / 200) (1 / 200)
    (99 / 100) (1 / 100) := by
  constructor
  case T3 =>
    intro lam h0 h1
    have : lam ≤ 1 / 10 := by nlinarith
    linarith
  all_goals norm_num

/-- `tau = 0.6 (depth of Q) + 0.4 (depth of A)`. -/
noncomputable def tauOf (N M L l r q k : ℝ) : ℝ :=
  3 / 5 * ((l + r) * (M + 2 * N)) + 2 / 5 * (k * (L + 2 * M) - q * (M + 2 * N))

/-- The numeric condition of `cone_Q` with `ω = w / r`, `e = 11 / 10`. -/
theorem num_Q {lam l r w y : ℝ} (hlr : l ≤ r / 10) (hr : 1 / 4 ≤ r) (hr1 : r ≤ 1) (hw : 0 < w)
    (hw1 : w ≤ 447 / 10000) (hwr : w ≤ r / 8) (hlam : 0 < lam) (hlam1 : lam ≤ 127 / 1000) (hy : y ≤ 1 / 20) :
    lam * (5 / 12 * (l + r) + (273 / 125 * (11 / 10) ^ 2 * (w / r) + (11 / 10) / 10) * (20 / 7)) +
      91 / 125 * w * (11 / 10 + (11 / 10) ^ 2) < 34 / 125 * (1 - y) := by
  obtain ⟨ω, hω⟩ : ∃ ω, ω = w / r := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith
  have e1 : ω * r = w := by rw [hω]; field_simp
  have hω1 : ω ≤ 1 / 8 := by rw [hω, div_le_iff₀ hr0]; linarith
  have hω0 : 0 < ω := by rw [hω]; positivity
  rw [← hω]
  have f1 : 5 / 12 * (l + r) + (273 / 125 * (11 / 10) ^ 2 * ω + (11 / 10) / 10) * (20 / 7) ≤ 143 / 100 := by
    refine le_of_mul_le_mul_right ?_ hr0
    have g1 := mul_nonneg (show 0 ≤ r - 8 * w by linarith) (show 0 ≤ 1 - r by linarith)
    have g2 := mul_le_mul_of_nonneg_right hw1 hr0.le
    have g3 := mul_le_mul_of_nonneg_right hlr hr0.le
    nlinarith
  have f2 := mul_le_mul_of_nonneg_left f1 hlam.le
  linarith

set_option maxHeartbeats 1000000 in
/-- **All corners except the one at `A`**, and `Z` hidden, from the numeric bounds. -/
theorem cones_of_bounds {N M L l r q h k w ν η z y lam mu sig : ℝ} (H : ConeBounds N M L l r q h k w ν η z y)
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
  obtain ⟨tau, htau⟩ : ∃ tau, tau = tauOf N M L l r q k := ⟨_, rfl⟩
  rw [← htau] at hsig ⊢
  unfold tauOf at htau
  obtain ⟨l0, lr, r0, r1, N0, NM, MN, ML, LM, w0, w1, wr, Nw, h0, h1, hk, k0, k1, qk, mr, AC, kq, ν0, ν1, η0, η1, z0, z1,
    y0, yν, yw, yr, gap, gap2, T3⟩ := H
  have r0' : 0 < r := by linarith
  have ha : 0 < l + r := by linarith
  have hS : 0 < M + 2 * N := by linarith
  have hZQ : 0 < (l + r) * (M + 2 * N) := mul_pos ha hS
  have t1 : tau ≤ 91 / 125 * ((l + r) * (M + 2 * N)) := by linarith
  have t2 : 1 / 5 * ((l + r) * (M + 2 * N)) ≤ tau := by linarith
  have t0 : 0 < tau := by linarith
  have hrN : 0 < r * N := mul_pos r0' N0
  have t3 : tau ≤ 2403 / 1000 * (r * N) := by
    have := mul_le_mul (show l + r ≤ 11 / 10 * r by linarith) (show M + 2 * N ≤ 3 * N by linarith) hS.le (by linarith)
    linarith
  have hrN8 : r * N ≤ 1 / 8 := by
    refine le_of_mul_le_mul_right ?_ r0'
    linarith
  have lam1 : lam ≤ 127 / 1000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hlam2]; linarith
  have lam3 : 12 / 5 * w ≤ lam := by
    refine le_of_sq_le_sq ?_ hlam.le
    have := mul_le_mul_of_nonneg_left w1 w0.le
    rw [hlam2]; linarith
  have hk0 : 0 < k := by linarith
  have hlk : lam * k ≤ 134 / 1000 := by
    have := mul_le_mul lam1 k1 hk0.le (by norm_num); linarith
  have hηk : η + lam * k ≤ 1 / 4 := by linarith
  have hηk0 : 0 < η + lam * k := by
    have := mul_le_mul lam3 (show 1 / 5 ≤ k by linarith) (by norm_num) hlam.le; linarith
  have sig0 : 0 < sig := pos_of_mul_pos_left (hsig ▸ mul_pos t0 w0) r0'.le
  have hhN : 0 < h * r * N := by have : 0 < h := by linarith
                                 positivity
  have hsm : sig < mu * lam := by rw [hmu]; linarith
  have mu0 : 0 < mu := pos_of_mul_pos_left (sig0.trans hsm) hlam.le
  have hy54 : y ≤ 11 / 10 * w := by
    refine le_of_mul_le_mul_right ?_ r0'
    have := mul_le_mul_of_nonneg_right lr w0.le
    linarith
  have hq0 : 0 ≤ q := by linarith
  have hqk0 : 0 ≤ q + 2 * k := by linarith
  have mu1 : mu ≤ 1 / 2 := by
    -- `lam / r ≤ 0.425`
    have u1 : lam ≤ 17 / 40 * r := by
      refine le_of_sq_le_sq ?_ (by linarith)
      have := mul_le_mul_of_nonneg_left r0 r0'.le
      rw [hlam2]; linarith
    have u2 : sig ≤ tau / 8 := by
      refine le_of_mul_le_mul_right ?_ r0'
      have := mul_le_mul_of_nonneg_left wr t0.le
      linarith
    have u3 : mu * lam ≤ 401 / 1000 * (r * N) := by
      have := mul_le_mul_of_nonneg_right h1 hrN.le
      rw [hmu]; linarith
    have u4 : mu * lam * lam ≤ 1 / 2 * lam * lam := by
      have v1 := mul_le_mul u3 u1 hlam.le (by linarith)
      linarith
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_right u4 hlam) hlam
  have hqkl : 0 ≤ q + k * l := by have := mul_pos hk0 l0; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine cone_one t0 sig0.le hqk0 hηk0 ?_ ?_
    · refine lt_of_mul_lt_mul_right ?_ r0'.le
      have := mul_lt_mul_of_pos_left yr t0
      have e : (l + r) * sig * r = (l + r) * (tau * w) := by rw [← hsig]; ring
      rw [e]; linarith
    · have := mul_pos ha hηk0; have := mul_nonneg y0 hqk0; linarith
  · refine cone_X' l0 r0' N0 (by linarith) hlam.le t0 mu0.le ν0 hqk0 hηk0 yν ?_ sig0.le hsm.le ?_
    · have := mul_le_mul_of_nonneg_right yw t0.le; linarith
    · have g1 := mul_nonneg t0.le (neg_nonneg.2 ν0)
      have g2 := mul_le_mul_of_nonneg_right (show l ≤ 1 / 5 * (l + r) by linarith) hS.le
      linarith
  · refine cone_Q (e := 11 / 10) (ω := w / r) l0.le r0' N0 MN NM (by linarith) h1 w0 Nw y0 (by linarith) yν t0.le t1 hsig
      hlam (by linarith) hmu ?_ (by linarith) (by rw [div_mul_cancel₀ _ r0'.ne'])
      (num_Q lr r0 r1 w0 w1 wr hlam lam1 (by linarith))
    have := mul_le_mul_of_nonneg_right h1 y0; linarith
  · refine cone_O (by linarith) r0' r1 N0 MN ML LM h0 hk hqk0 qk kq AC z0 z1 hηk (by linarith) hlam w0.le t0
      (by linarith) hsig hmu mu0.le mu1 (by linarith) ?_
    have := mul_le_mul_of_nonneg_right lam1 r0'.le; linarith
  · refine cone_Y (by linarith) ha z1.le ?_ hsm
    have := mul_le_mul lam1 (show l + r ≤ 11 / 10 by linarith) ha.le (by norm_num); linarith
  · refine Z_hidden l0 (by linarith) r0' r1 hqk0 ?_ k1 w0 lam3 (by linarith) ν0 ν1 η0 η1 hηk y0 (by linarith)
      (by linarith) mr (T3 lam hlam hlam2)
    have := mul_nonneg hqk0 w0.le
    have := T3 lam hlam hlam2
    have := mul_nonneg hlam.le hqkl
    linarith

end Minimality.H29.NeedleMotion
