module

public import Minimality.Type29.NeedleCones

@[expose] public section

set_option autoImplicit false

/-!
# The corner at `A` for a needle

`NeedleBounds` implies the condition at the corner `A` of `hasInwardMotion_of_cones`. Write `Z = (l + r)(M + 2 N)` and
`zA = k (L + 2 M) - q (M + 2 N)` for the depths of `Q` and `A`, `tau = 0.6 Z + 0.4 zA`, `c = k - l - q`, and `(U, V)` for the
velocity of the shadow of `A`. Then `U` is at least `0.36 Z`, and `V` is between `-0.25 lam r N` and `(0.133 + 0.076 c) Z`.
-/

namespace Minimality.H29.NeedleMotion.NeedleBounds

variable {N M L l r q h k w x ν η z y lam mu sig : ℝ}

/-- `U ≥ 0.36 Z`. -/
theorem velA_ge (B : NeedleBounds N M L l r q h k w x ν η z y) :
    36 / 100 * ((l + r) * (M + 2 * N)) ≤ velA N M L (tauOf N M L l r q k) (-q) k η := by
  have hZ := mul_pos B.lr_pos (show 0 < M + 2 * N by linarith [B.M_pos, B.N_pos])
  have h1 := mul_le_mul_of_nonneg_left B.depth_A_le_depth_Q (show 0 ≤ 3 / 5 + 2 / 5 * η by linarith [B.η_ge, B.w_le])
  have h2 := mul_le_mul_of_nonneg_right (show η ≤ 3 / 140 by linarith only [B.η_le, B.ν_nonpos, B.w_le]) hZ.le
  unfold velA tauOf
  linarith

/-- `sig ≤ 0.087 Z` and `r N ≤ 0.417 Z`. -/
theorem sig_le (B : NeedleBounds N M L l r q h k w x ν η z y) (hsig : sig * r = tauOf N M L l r q k * w) :
    sig ≤ 87 / 1000 * ((l + r) * (M + 2 * N)) := by
  have hZ := mul_pos B.lr_pos (show 0 < M + 2 * N by linarith [B.M_pos, B.N_pos])
  refine le_of_mul_le_mul_right ?_ B.r_pos
  rw [hsig]
  linarith [mul_le_mul B.tauOf_le B.w_le B.w_pos.le (by linarith), mul_le_mul_of_nonneg_left B.r_ge hZ.le]

theorem rN_le_depth (B : NeedleBounds N M L l r q h k w x ν η z y) : 24 / 10 * (r * N) ≤ (l + r) * (M + 2 * N) := by
  linarith [mul_le_mul_of_nonneg_left B.M_ge_N B.lr_pos.le, mul_pos B.l_pos B.N_pos]

theorem tauOf_nonneg (B : NeedleBounds N M L l r q h k w x ν η z y) : 0 ≤ tauOf N M L l r q k := by
  unfold tauOf
  linarith [B.depth_A_ge, B.rN_le_depth, mul_pos B.r_pos B.N_pos]

/-- `V ≤ (0.133 + 0.076 c) Z`. -/
theorem velB_le (B : NeedleBounds N M L l r q h k w x ν η z y) (hlam : 0 < lam) (hlam2 : lam ^ 2 = 9 / 25 * w)
    (hsig : sig * r = tauOf N M L l r q k * w) (hmu : mu * lam = sig + h * r * N / 10) :
    velB N M L lam (tauOf N M L l r q k) mu sig (-q) k η ≤
      (133 / 1000 + 76 / 1000 * (k - l - q)) * ((l + r) * (M + 2 * N)) := by
  have hw := B.w_pos
  have hrN := mul_pos B.r_pos B.N_pos
  have lam1 := B.lam_le hlam2
  have s1 := B.sig_le hsig
  have s2 := B.rN_le_depth
  have ht := B.tauOf_nonneg
  have sig0 : 0 ≤ sig := nonneg_of_mul_nonneg_left (hsig ▸ mul_nonneg ht hw.le) B.r_pos
  have hH0 : 0 ≤ h * r * N / 10 := by have := mul_pos (mul_pos B.h_pos B.r_pos) B.N_pos; linarith only [this]
  have hH1 : h * r * N / 10 ≤ r * N / 10 := by linarith only [mul_le_mul_of_nonneg_right B.h_le_one hrN.le]
  have mu0 : 0 ≤ mu := nonneg_of_mul_nonneg_left (by rw [hmu]; linarith only [sig0, hH0]) hlam
  have hwZ : w ≤ 346 / 1000 * ((l + r) * (M + 2 * N)) := by
    linarith only [hw, B.M_lb, mul_le_mul_of_nonneg_left B.M_le B.lr_pos.le]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (l + r) * (M + 2 * N) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = k - l - q := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by linarith only [hc, B.lq_le]
  have hc2 : c ^ 2 ≤ 3 / 5 * c := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hc, B.D_le, B.l_pos]) hc0
  have he := B.kM_sub_le
  have hzA : k * (L + 2 * M) - q * (M + 2 * N) ≤ (1103 / 1000 + 122 / 100 * c ^ 2) * w := by
    have h1 := mul_le_mul_of_nonneg_right (show z - η ≤ 1003 / 1000 by linarith only [hlam, lam1, B.z_lt, B.η_ge, B.w_le]) hw.le
    have h2 := mul_le_mul B.h_le_one (show L - M ≤ w / 10 by linarith only [B.L_le, B.l_mul_sub_le])
      (sub_nonneg.2 B.M_le_L) zero_le_one
    rw [← hc] at he
    linarith only [he, h1, h2, B.OA]
  rw [← hZ] at s1 s2 hwZ ⊢
  rw [← hc] at he ⊢
  have hZ0 : 0 < Z := by linarith only [hw, hwZ]
  -- the three terms of `V`
  have a1 : (lam + tauOf N M L l r q k) * (k * M - q * N) ≤ 771 / 10000 * c ^ 2 * Z := by
    have g1 := mul_le_mul_of_nonneg_left he (add_nonneg hlam.le ht)
    have g2 : (lam + tauOf N M L l r q k) * w ≤ 1263 / 10000 * Z := by
      linarith only [hsig, hw, hwZ, s1, mul_le_mul lam1 hwZ hw.le (by norm_num), mul_le_mul_of_nonneg_left B.r_le sig0]
    linarith only [g1, mul_le_mul_of_nonneg_left g2 (sq_nonneg c), mul_nonneg (sq_nonneg c) hZ0.le]
  have a2 : mu * w ≤ 406 / 10000 * Z := by
    have g1 : mu * w = 25 / 9 * (lam * (sig + h * r * N / 10)) := by
      rw [← hmu]; linear_combination (-(25 / 9) * mu) * hlam2
    rw [g1]
    linarith [mul_le_mul lam1 (show sig + h * r * N / 10 ≤ 1287 / 10000 * Z by linarith only [hw, hH1, hwZ, s2, s1])
      (by linarith only [sig0, hH0]) (by norm_num)]
  have a3 := mul_le_mul_of_nonneg_left hzA mu0
  have a4 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 1103 / 1000 + 122 / 100 * c ^ 2 by positivity)
  have a5 : -(4 / 10000 * Z) ≤ mu * (lam * η) := by
    have g1 := mul_le_mul_of_nonneg_left (show -(3 / 1000) ≤ η by linarith only [hw, B.η_ge, B.w_le]) (add_nonneg sig0 hH0)
    rw [← hmu] at g1; linarith only [hmu, hw, hH1, hwZ, s2, s1, g1]
  have a6 := mul_le_mul_of_nonneg_right hc2 hZ0.le
  unfold velB
  linarith only [hw, hwZ, s1, a1, a3, a4, a5, a6, mul_nonneg hc0 hZ0.le]

/-- `V ≥ -0.25 lam r N`. -/
theorem velB_ge (B : NeedleBounds N M L l r q h k w x ν η z y) (hlam : 0 < lam) (hlam2 : lam ^ 2 = 9 / 25 * w)
    (hsig : sig * r = tauOf N M L l r q k * w) (hmu : mu * lam = sig + h * r * N / 10) :
    -(25 / 100 * (lam * (r * N))) ≤ velB N M L lam (tauOf N M L l r q k) mu sig (-q) k η := by
  have hw := B.w_pos
  have hr := B.r_pos
  have hrN := mul_pos hr B.N_pos
  have lam1 := B.lam_le hlam2
  have ht := B.tauOf_nonneg
  have sig0 : 0 ≤ sig := nonneg_of_mul_nonneg_left (hsig ▸ mul_nonneg ht hw.le) hr
  have hH0 : 0 ≤ h * r * N / 10 := by have := mul_pos (mul_pos B.h_pos hr) B.N_pos; linarith
  have hH1 : h * r * N / 10 ≤ r * N / 10 := by linarith [mul_le_mul_of_nonneg_right B.h_le_one hrN.le]
  have mu0 : 0 ≤ mu := nonneg_of_mul_nonneg_left (by rw [hmu]; linarith only [sig0, hH0]) hlam
  have hrw : r * (l + r) * N ≤ 104 / 100 * w := by linarith [B.rN_le, mul_le_mul_of_nonneg_right B.one_sub_y_le hw.le]
  have hlN := mul_pos hlam hrN
  -- `(lam + tau) (k M - q N)`
  have a1 : -(79 / 1000 * (lam * (r * N)) + 83 / 1000 * sig) ≤ (lam + tauOf N M L l r q k) * (k * M - q * N) := by
    have g1 := mul_le_mul_of_nonneg_left (show -(79 / 1000 * (r * N)) ≤ k * M - q * N by linarith only [B.q_le])
      (add_nonneg hlam.le ht)
    have g2 : tauOf N M L l r q k * (r * N) ≤ 104 / 100 * sig := by
      refine le_of_mul_le_mul_right ?_ hr
      linarith [mul_le_mul_of_nonneg_left (show r * (r * N) ≤ 104 / 100 * w by linarith only [hrw, mul_pos B.l_pos hrN]) ht]
    linarith only [sig0, g1, g2]
  -- `mu lam η`
  have a2 : mu * (lam * η) ≤ 22 / 1000 * sig + 2 / 100 * (lam * (r * N)) := by
    have hη : η ≤ 3 / 5 * w := by linarith only [B.η_le, B.ν_nonpos]
    have g1 : 3 / 5 * w ≤ 2 / 10 * lam := by
      linarith [le_of_mul_le_mul_left (show lam * (3 * w) ≤ lam * lam by
        linarith only [hlam2, hw, mul_le_mul_of_nonneg_right lam1 hw.le]) hlam]
    have g2 := mul_le_mul_of_nonneg_left (show η ≤ 22 / 1000 by linarith only [hw, hη, B.w_le]) sig0
    have g3 := (mul_le_mul_of_nonneg_left (hη.trans g1) hH0).trans (mul_le_mul_of_nonneg_right hH1 (by linarith only [hw, g1]))
    have e : mu * (lam * η) = (sig + h * r * N / 10) * η := by rw [← hmu]; ring
    rw [e]; linarith only [g2, g3]
  -- `mu zA`
  have a3 : -(169 / 1000 * sig + 149 / 1000 * (lam * (r * N))) ≤ mu * (k * (L + 2 * M) - q * (M + 2 * N)) := by
    have g0 : r * N ≤ 942 / 100 * lam ^ 2 := by
      rw [hlam2]; linarith [mul_le_mul_of_nonneg_right (show 3067 / 10000 ≤ l + r by linarith only [B.l_pos, B.r_ge]) hrN.le]
    have g1 := mul_le_mul_of_nonneg_left B.depth_A_ge mu0
    have g2 := mul_le_mul_of_nonneg_left g0 mu0
    have e : mu * (942 / 100 * lam ^ 2) = 942 / 100 * (lam * (sig + h * r * N / 10)) := by rw [← hmu]; ring
    linarith only [sig0, hlN, g1, g2, e, mul_le_mul_of_nonneg_right lam1 sig0, mul_le_mul_of_nonneg_left hH1 hlam.le]
  unfold velB
  linarith

/-- **The corner at `A`**: exactly the condition of `hasInwardMotion_of_cones`. -/
theorem cone_A (B : NeedleBounds N M L l r q h k w x ν η z y) (hlam : 0 < lam) (hlam2 : lam ^ 2 = 9 / 25 * w)
    (hsig : sig * r = tauOf N M L l r q k * w) (hmu : mu * lam = sig + h * r * N / 10) :
    Cone N M L lam (tauOf N M L l r q k) mu sig (-q) k η l 0 ν (-h) h z := by
  have hrN := mul_pos B.r_pos B.N_pos
  have lam1 := B.lam_le hlam2
  have hw := B.w_pos
  have hw1 := B.w_le
  have hη := B.η_le
  have hη0 := B.η_ge
  have hν := B.ν_nonpos
  have hk0 := B.k_ge
  have hD := B.D_le
  have hq := B.lq_le
  have hl := B.l_pos
  have hhk := B.h_le
  have hh := B.h_ge
  have hU := B.velA_ge
  have hV := B.velB_ge hlam hlam2 hsig hmu
  have hV' := B.velB_le hlam hlam2 hsig hmu
  have hZ := B.rN_le_depth
  have hZ0 := mul_pos hlam hrN
  -- the factors of the three conditions
  obtain ⟨T, hT⟩ : ∃ T, T = z - η - lam * (k - h) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = η - ν + lam * k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = q + 2 * k - 3 * h := ⟨_, rfl⟩
  have hT1 : 86 / 100 ≤ T := by
    linarith only [hw, hw1, hη, hν, hh, hT, B.z_lb, mul_le_mul_of_nonneg_right lam1 (sub_nonneg.2 hhk), B.k_le]
  have hG0 : 97 / 100 * (lam * k) ≤ G := by
    have h1 : 3 * w ≤ lam := le_of_mul_le_mul_left (show lam * (3 * w) ≤ lam * lam by
      linarith only [hlam2, hw, mul_le_mul_of_nonneg_right lam1 hw.le]) hlam
    linarith only [hw, hη0, hν, hG, h1, mul_le_mul_of_nonneg_left hk0 hlam.le]
  have hG1 : G ≤ 14 / 100 := by linarith only [hw, hw1, hη, hG, mul_le_mul lam1 B.k_le B.k_pos.le (by norm_num)]
  have hlk := mul_pos hlam B.k_pos
  have hb0 : -(3 / 5) ≤ b := by linarith only [hD, hhk, hb]
  have hb1 : b ≤ 177 / 100 - (k - l - q) := by linarith only [hw, hw1, hl, hh, hb, B.k_le]
  have hq0 := B.q_nonneg
  unfold Cone
  generalize velA N M L (tauOf N M L l r q k) (-q) k η = U at *
  generalize velB N M L lam (tauOf N M L l r q k) mu sig (-q) k η = V at *
  have hU0 : 0 < U := by linarith only [hrN, hZ, hU]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := mul_le_mul (show 192 / 100 ≤ l + q + 2 * k by linarith only [hw, hw1, hk0, hD, hl]) hT1 (by norm_num)
      (by linarith only [hw, hw1, hk0, hD, hl])
    have h2 : -(1 / 10) ≤ G * b := by
      linarith [mul_nonneg (show 0 ≤ G by linarith only [hG0, hlk]) (show 0 ≤ b + 3 / 5 by linarith only [hD, hhk, hb])]
    simp only [sdet]; subst hT hG hb; linarith only [hw, hw1, h1, h2]
  · have h1 := mul_le_mul_of_nonneg_left hV (show 0 ≤ l + q + 2 * k by linarith only [hw, hw1, hk0, hD, hl])
    have h2 := mul_le_mul_of_nonneg_right (show l + q + 2 * k ≤ 3 * k by linarith only [hq]) hZ0.le
    have h3 := mul_le_mul hG0 (show 864 / 1000 * (r * N) ≤ U by linarith only [hZ, hU]) (by linarith only [hrN])
      (by linarith only [hG0, hlk])
    have h4 := mul_pos hlk hrN
    subst hG; linarith only [h1, h2, h4, h3]
  · have h1 := mul_le_mul hT1 hU (by linarith only [hrN, hZ]) (by linarith only [hw, hw1, hT1])
    suffices b * V < T * U by subst hT hb; linarith only [this]
    rcases le_total 0 b with h | h
    · have hc0 : 0 ≤ k - l - q := by linarith only [hq]
      have h2 := mul_le_mul_of_nonneg_left hV' h
      have h3 : b * (133 / 1000 + 76 / 1000 * (k - l - q)) ≤ 25 / 100 := by
        have := mul_le_mul_of_nonneg_right hb1 (show 0 ≤ 133 / 1000 + 76 / 1000 * (k - l - q) by linarith only [hw, hw1, hq])
        linarith only [hw, hw1, hD, hl, this, sq_nonneg (k - l - q)]
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (l + r) * (M + 2 * N) by linarith only [hrN, hZ])
      linarith only [hrN, hZ, h1, h2, h4]
    · have h2 := mul_le_mul_of_nonneg_left hV (neg_nonneg.2 h)
      have h3 := mul_le_mul_of_nonneg_right (show -b ≤ 3 / 5 by linarith only [hD, hhk, hb]) hZ0.le
      have h4 := mul_le_mul_of_nonneg_right lam1 hrN.le
      linarith only [hZ, hZ0, h1, h2, h3, h4]

end Minimality.H29.NeedleMotion.NeedleBounds
