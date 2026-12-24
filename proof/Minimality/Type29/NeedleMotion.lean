module

public import Minimality.Tilt
public import Minimality.Oct9Par
public import Minimality.Type24

@[expose] public section

set_option autoImplicit false

/-!
# Type 29: an inward motion for solids that are nearly a needle

A solid of type 29 is written in a frame `B, H, Y` with `Y` orthogonal to `B` and `H` (`Y` is the long
direction, the origin is vertex 1):

  X = (l, 0, ν),  Z = (l, 1, ν + w),  A = (-q, k, η),  O = (-h, h, z),  Q = (l + r, 0, y),  Y = (0, 0, 1).

The view direction is `2 B + H - lam Y`. In the shadow along it, a point `(b, c, s)` has the coordinates
`(b - 2 c, s + lam c)`. The motion used here has three parameters `tau`, `mu`, `sig`; the velocity of the shadow of
`(b, c, s)` is `(velA, velB)` below. `hasInwardMotion_of_cones` turns this into finitely many polynomial inequalities in
the coordinates and the Gram entries `N = B·B`, `M = B·H`, `L = H·H` (in units of `Y·Y`).
-/

open scoped RealInnerProductSpace
open Finset

namespace Minimality.H29.NeedleMotion

/-- The determinant of two shadow vectors, for points `(b, c, s)` and `(b', c', s')`. -/
def sdet (lam b c s b' c' s' : ℝ) : ℝ :=
  (b - 2 * c) * (s' + lam * c') - (s + lam * c) * (b' - 2 * c')

/-- First coordinate of the velocity of the shadow of `(b, c, s)`. -/
def velA (N M L tau b c s : ℝ) : ℝ :=
  tau * (1 - s) - (b * (M + 2 * N) + c * (L + 2 * M))

/-- Second coordinate of the velocity of the shadow of `(b, c, s)`. -/
def velB (N M L lam tau mu sig b c s : ℝ) : ℝ :=
  (lam + tau) * (b * N + c * M) + mu * (b * (M + 2 * N) + c * (L + 2 * M) - lam * s) + sig

/-- `(b, c, s)` is a corner between `(b₁, c₁, s₁)` (next) and `(b₀, c₀, s₀)` (previous), and its velocity points strictly
into the angle. -/
def Cone (N M L lam tau mu sig b c s b₁ c₁ s₁ b₀ c₀ s₀ : ℝ) : Prop :=
  0 < sdet lam (b₁ - b) (c₁ - c) (s₁ - s) (b₀ - b) (c₀ - c) (s₀ - s) ∧
  0 < ((b₁ - b) - 2 * (c₁ - c)) * velB N M L lam tau mu sig b c s -
      ((s₁ - s) + lam * (c₁ - c)) * velA N M L tau b c s ∧
  0 < ((b - b₀) - 2 * (c - c₀)) * velB N M L lam tau mu sig b c s -
      ((s - s₀) + lam * (c - c₀)) * velA N M L tau b c s

section frame
variable {B H Y : ℝ³} {G N M L : ℝ}

/-- The rotation vector of the motion. -/
noncomputable def om (B H Y : ℝ³) (G tau mu : ℝ) : ℝ³ :=
  (1 / G) • (cross B ((2 : ℝ) • B + H) + tau • cross B Y + mu • cross ((2 : ℝ) • B + H) Y)

private theorem cross_comb (a b c p : ℝ³) (g t m : ℝ) :
    cross (g • (a + t • b + m • c)) p = g • (cross a p + t • cross b p + m • cross c p) := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private theorem cross_om (hG : 0 < G) (hY : ⟪Y, Y⟫ = G) (hBY : ⟪B, Y⟫ = 0) (hHY : ⟪H, Y⟫ = 0)
    (hN : ⟪B, B⟫ = N * G) (hM : ⟪B, H⟫ = M * G) (hL : ⟪H, H⟫ = L * G) (tau mu b c s : ℝ) :
    cross (om B H Y G tau mu) (b • B + c • H + s • Y) =
      (2 * (b * N + c * M) - (b * (M + 2 * N) + c * (L + 2 * M)) - tau * s - 2 * mu * s) • B +
      ((b * N + c * M) - mu * s) • H +
      (tau * (b * N + c * M) + mu * (b * (M + 2 * N) + c * (L + 2 * M))) • Y := by
  have hYB : ⟪Y, B⟫ = 0 := by rw [real_inner_comm]; exact hBY
  have hYH : ⟪Y, H⟫ = 0 := by rw [real_inner_comm]; exact hHY
  have hHB : ⟪H, B⟫ = M * G := by rw [real_inner_comm]; exact hM
  have e1 : ⟪B, b • B + c • H + s • Y⟫ = G * (b * N + c * M) := by
    simp only [inner_add_right, real_inner_smul_right, hN, hM, hBY]; ring
  have e2 : ⟪(2 : ℝ) • B + H, b • B + c • H + s • Y⟫ = G * (b * (M + 2 * N) + c * (L + 2 * M)) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_right, real_inner_smul_left, hN, hM, hBY, hHB, hL,
      hHY]
    ring
  have e3 : ⟪Y, b • B + c • H + s • Y⟫ = G * s := by
    simp only [inner_add_right, real_inner_smul_right, hYB, hYH, hY]; ring
  have hg : 1 / G * G = 1 := by field_simp
  rw [om, cross_comb, cross_cross_eq, cross_cross_eq, cross_cross_eq, e1, e2, e3]
  have : ∀ t : ℝ, (G * t) = G * t := fun _ => rfl
  match_scalars <;> field_simp <;> ring

private theorem det3_view (lam σ b c s b' c' s' : ℝ) :
    det3 (b • B + c • H + s • Y) (b' • B + c' • H + s' • Y) (-(σ • ((2 : ℝ) • B + H - lam • Y))) =
      (σ * det3 B H Y) * sdet lam b c s b' c' s' := by
  simp only [det3_expand, sdet, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end frame

/-- **The motion.** If the seven points have the coordinates above, `Y` is orthogonal to `B` and `H`, and the
polynomial inequalities hold (six corners, and `Z` strictly inside the shadow of the triangle `A Q Y`), then the solid has
an inward motion. -/
theorem hasInwardMotion_of_cones {x : Fin 7 → ℝ³} {B H Y : ℝ³}
    {G N M L l r q h k w ν η z y lam tau mu sig : ℝ}
    (hG : 0 < G) (hY : ⟪Y, Y⟫ = G) (hBY : ⟪B, Y⟫ = 0) (hHY : ⟪H, Y⟫ = 0)
    (hN : ⟪B, B⟫ = N * G) (hM : ⟪B, H⟫ = M * G) (hL : ⟪H, H⟫ = L * G) (hdet : det3 B H Y ≠ 0)
    (x4 : x 4 - x 1 = l • B + ν • Y) (x3 : x 3 - x 1 = l • B + H + (ν + w) • Y)
    (x2 : x 2 - x 1 = (-q) • B + k • H + η • Y) (x0 : x 0 - x 1 = (-h) • B + h • H + z • Y)
    (x6 : x 6 - x 1 = (l + r) • B + y • Y) (x5 : x 5 - x 1 = Y)
    (c1 : Cone N M L lam tau mu sig 0 0 0 (l + r) 0 y (-q) k η)
    (cX : Cone N M L lam tau mu sig l 0 ν (l + r) 0 y (-q) k η)
    (cQ : Cone N M L lam tau mu sig (l + r) 0 y 0 0 1 l 0 ν)
    (cA : Cone N M L lam tau mu sig (-q) k η l 0 ν (-h) h z)
    (cO : Cone N M L lam tau mu sig (-h) h z (-q) k η 0 0 1)
    (cY : Cone N M L lam tau mu sig 0 0 1 (-h) h z (l + r) 0 y)
    (z0 : 0 < sdet lam (l + r - -q) (0 - k) (y - η) (0 - -q) (0 - k) (1 - η))
    (z1 : 0 < sdet lam (l + r - -q) (0 - k) (y - η) (l - -q) (1 - k) (ν + w - η))
    (z2 : 0 < sdet lam (0 - (l + r)) (0 - 0) (1 - y) (l - (l + r)) (1 - 0) (ν + w - y))
    (z3 : 0 < sdet lam (-q - 0) (k - 0) (η - 1) (l - 0) (1 - 0) (ν + w - 1)) :
    HasInwardMotion (univ.image x) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, 0 < σ * det3 B H Y := ⟨det3 B H Y, mul_self_pos.2 hdet⟩
  set v : ℝ³ := -(σ • ((2 : ℝ) • B + H - lam • Y)) with hv
  set ω := om B H Y G tau mu with hω
  set τ : ℝ³ := tau • B + sig • Y - cross ω (x 1) with hτ
  have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem x (mem_univ i)
  have hv0 : v ≠ 0 := by
    intro h0
    have h1 := det3_view (B := B) (H := H) (Y := Y) lam σ 1 0 0 0 0 1
    rw [← hv, h0] at h1
    have h2 : (0 : ℝ) = (σ * det3 B H Y) * sdet lam 1 0 0 0 0 1 := by
      rw [← h1]; simp [det3]
    have h3 : sdet lam 1 0 0 0 0 1 = 1 := by simp [sdet]
    rw [h3, mul_one] at h2
    exact hσ.ne h2
  -- a point and the difference of two points, in coordinates
  have sub : ∀ {i j : Fin 7} {b c s b' c' s' : ℝ}, x i - x 1 = b • B + c • H + s • Y →
      x j - x 1 = b' • B + c' • H + s' • Y →
      x i - x j = (b - b') • B + (c - c') • H + (s - s') • Y := by
    intro i j b c s b' c' s' h1 h2
    have : x i - x j = (x i - x 1) - (x j - x 1) := by abel
    rw [this, h1, h2]; module
  have vel : ∀ {i : Fin 7} {b c s : ℝ}, x i - x 1 = b • B + c • H + s • Y →
      cross ω (x i) + τ =
        (2 * (b * N + c * M) - (b * (M + 2 * N) + c * (L + 2 * M)) - tau * s - 2 * mu * s + tau) • B +
        ((b * N + c * M) - mu * s) • H +
        (tau * (b * N + c * M) + mu * (b * (M + 2 * N) + c * (L + 2 * M)) + sig) • Y := by
    intro i b c s hi
    have e : cross ω (x i) + τ = cross ω (x i - x 1) + (tau • B + sig • Y) := by
      have : cross ω (x i - x 1) = cross ω (x i) - cross ω (x 1) := by
        ext m; fin_cases m <;> simp [cross] <;> ring
      rw [this, hτ]; abel
    rw [e, hi, hω, cross_om hG hY hBY hHY hN hM hL]
    module
  have corner : ∀ {i j₁ j₀ : Fin 7} {b c s b₁ c₁ s₁ b₀ c₀ s₀ : ℝ},
      x i - x 1 = b • B + c • H + s • Y → x j₁ - x 1 = b₁ • B + c₁ • H + s₁ • Y →
      x j₀ - x 1 = b₀ • B + c₀ • H + s₀ • Y →
      Cone N M L lam tau mu sig b c s b₁ c₁ s₁ b₀ c₀ s₀ → TiltCert (univ.image x) v ω τ (x i) := by
    intro i j₁ j₀ b c s b₁ c₁ s₁ b₀ c₀ s₀ hi h1 h0 hc
    obtain ⟨a1, a2, a3⟩ := hc
    refine Or.inl ⟨x j₀, mem _, x j₁, mem _, ?_, ?_, ?_⟩
    · rw [sub h1 hi, sub h0 hi, hv, det3_view]; exact mul_pos hσ a1
    · rw [sub h1 hi, vel hi, hv, det3_view]
      refine mul_pos hσ (lt_of_lt_of_eq a2 ?_)
      simp only [sdet, velA, velB]; ring
    · rw [sub hi h0, vel hi, hv, det3_view]
      refine mul_pos hσ (lt_of_lt_of_eq a3 ?_)
      simp only [sdet, velA, velB]; ring
  have p1 : x 1 - x 1 = (0 : ℝ) • B + (0 : ℝ) • H + (0 : ℝ) • Y := by module
  have p4 : x 4 - x 1 = l • B + (0 : ℝ) • H + ν • Y := by rw [x4]; module
  have p3 : x 3 - x 1 = l • B + (1 : ℝ) • H + (ν + w) • Y := by rw [x3]; module
  have p6 : x 6 - x 1 = (l + r) • B + (0 : ℝ) • H + y • Y := by rw [x6]; module
  have p5 : x 5 - x 1 = (0 : ℝ) • B + (0 : ℝ) • H + (1 : ℝ) • Y := by rw [x5]; module
  refine hasInwardMotion_of_tiltCert _ v hv0 ω τ fun p hp => ?_
  obtain ⟨i, -, rfl⟩ := mem_image.1 hp
  fin_cases i
  · exact corner x0 x2 p5 cO
  · exact corner p1 p6 x2 c1
  · exact corner x2 p4 x0 cA
  · refine Or.inr ⟨x 2, mem _, x 6, mem _, x 5, mem _, ?_, ?_, ?_, ?_⟩
    · rw [sub p6 x2, sub p5 x2, hv, det3_view]; exact mul_pos hσ z0
    · rw [sub p6 x2]; change 0 < det3 _ (x 3 - x 2) v
      rw [sub p3 x2, hv, det3_view]; exact mul_pos hσ z1
    · rw [sub p5 p6]; change 0 < det3 _ (x 3 - x 6) v
      rw [sub p3 p6, hv, det3_view]; exact mul_pos hσ z2
    · rw [sub x2 p5]; change 0 < det3 _ (x 3 - x 5) v
      rw [sub p3 p5, hv, det3_view]; exact mul_pos hσ z3
  · exact corner p4 p6 x2 cX
  · exact corner p5 x0 p6 cY
  · exact corner p6 p5 p4 cQ

/-! ## The scalar side -/

/-- The cone at vertex 1. -/
theorem cone_one {N M L lam tau mu sig l r q k η y : ℝ} (ht : 0 < tau) (hs : 0 ≤ sig) (hqk : 0 ≤ q + 2 * k)
    (hA : 0 < η + lam * k) (hy : y * tau < (l + r) * sig) (hnd : 0 < (l + r) * (η + lam * k) + y * (q + 2 * k)) :
    Cone N M L lam tau mu sig 0 0 0 (l + r) 0 y (-q) k η := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sdet, velA, velB]
  · linarith
  · linarith
  · linarith [mul_pos ht hA, mul_nonneg hqk hs]

/-- The cone at `Y`. Its velocity is `(0, sig - mu lam)`, straight down. -/
theorem cone_Y {N M L lam tau mu sig l r h z y : ℝ} (hh : 0 < h) (hlr : 0 < l + r) (hz : z ≤ 1)
    (hlam : lam * (l + r) < 3 * (1 - y)) (hs : sig < mu * lam) :
    Cone N M L lam tau mu sig 0 0 1 (-h) h z (l + r) 0 y := by
  have h1 := mul_pos hh (sub_pos.2 hlam)
  have h2 := mul_nonneg (sub_nonneg.2 hz) hlr.le
  have h3 := mul_pos hh (sub_pos.2 hs)
  have h4 := mul_pos hlr (sub_pos.2 hs)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sdet, velA, velB] <;> linarith

/-- The cone at `X`, when `X` moves towards positive first coordinate. `gX = M + 2 N` is the depth of `X` over `l`. -/
theorem cone_X {N M L lam tau mu sig l r q k η y ν : ℝ} (hl : 0 < l) (hr : 0 < r) (hN : 0 < N) (hM : 0 ≤ M)
    (hlam : 0 ≤ lam) (ht : 0 < tau) (hmu : 0 ≤ mu) (hν : ν ≤ 0) (hqk : 0 ≤ q + 2 * k) (hη : 0 ≤ η) (hk : 0 < lam * k)
    (hy : ν < y) (hyr : (y - ν) * tau ≤ r * sig) (hsig : 0 ≤ sig) (hmul : sig ≤ mu * lam)
    (hv : l * (M + 2 * N) ≤ tau * (1 - ν)) :
    Cone N M L lam tau mu sig l 0 ν (l + r) 0 y (-q) k η := by
  have a1 : 0 < l * N := mul_pos hl hN
  have a2 : 0 ≤ l * (M + 2 * N) := mul_nonneg hl.le (by linarith)
  have a3 : 0 < (lam + tau) * (l * N) := mul_pos (by linarith) a1
  have a4 : 0 ≤ mu * (l * (M + 2 * N)) := mul_nonneg hmu a2
  have a5 : 0 ≤ mu * lam * -ν := mul_nonneg (mul_nonneg hmu hlam) (by linarith)
  have hA : 0 < η + lam * k - ν := by linarith
  -- the second velocity coordinate
  have b1 : 0 < (lam + tau) * (l * N) + mu * (l * (M + 2 * N)) + mu * lam * -ν + sig := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sdet, velA, velB]
  · have := mul_pos hr hA
    have h2 : 0 ≤ (y - ν) * (q + 2 * k + l) := mul_nonneg (by linarith) (by linarith)
    linarith
  · have h1 := mul_pos hr a3
    have h2 := mul_nonneg hr.le a4
    have h3 : 0 ≤ r * -ν * (mu * lam - sig) :=
      mul_nonneg (mul_nonneg hr.le (by linarith)) (by linarith)
    have h4 : 0 ≤ (r * sig - (y - ν) * tau) * (1 - ν) := mul_nonneg (by linarith) (by linarith)
    have h5 : 0 ≤ (y - ν) * (l * (M + 2 * N)) := mul_nonneg (by linarith) a2
    linarith
  · have h1 : 0 ≤ (tau * (1 - ν) - l * (M + 2 * N)) * (η + lam * k - ν) :=
      mul_nonneg (by linarith) hA.le
    have h2 := mul_pos (show 0 < q + 2 * k + l by linarith) b1
    linarith

/-- The depth of `Q` minus the depth of `A` along the view, from the upper bound `L ≤ M + l (N - M)`. -/
theorem depth_gap {N M L l r q k : ℝ} (hk : 0 ≤ k) (hL : L ≤ M + l * (N - M)) :
    (l + r + q - k) * (M + 2 * N) + k * (2 - l) * (N - M) ≤
      (l + r) * (M + 2 * N) - (k * (L + 2 * M) - q * (M + 2 * N)) := by
  nlinarith [mul_le_mul_of_nonneg_left hL hk]

/-- The depth of `O` along the view is at most zero. -/
theorem depth_O {N M L l h : ℝ} (hh : 0 ≤ h) (hl : l ≤ 2) (hMN : M ≤ N) (hL : L ≤ M + l * (N - M)) :
    -h * (M + 2 * N) + h * (L + 2 * M) ≤ 0 := by
  have h1 : 0 ≤ (2 - l) * (N - M) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hh (show 0 ≤ 2 * N - M - L by nlinarith)]

/-- `O` against `A`: from the row `0 ≤ (O - A)·P` and the row `0 ≤ (A - Z)·(k O - h A)`, `k M ≤ h N`. -/
theorem h_lower {N M L h k q m n w x z η D : ℝ} (hD : D = k - q) (hDp : 0 < D) (hhk : h ≤ k) (hh : 0 < h)
    (hMN : M ≤ N) (hML : M ≤ L) (hw : 0 < w) (hwx : w ≤ x) (hm : 0 < m) (hn : 0 ≤ n)
    (hη : 0 ≤ η) (hM : 0 < M)
    (hOA : (k - q) * M + (k - h) * (L - M) ≤ (z - η) * w)
    (hAZOA : (m * x + n * w) * (k * z - h * η) ≤ h * D * (m * N + n * M)) :
    k * M ≤ h * N := by
  have a1 : D * M ≤ (z - η) * w := by
    have := mul_nonneg (sub_nonneg.2 hhk) (sub_nonneg.2 hML); rw [hD]; linarith
  have hk : 0 < k := lt_of_lt_of_le hh hhk
  have a2 : k * (z - η) ≤ k * z - h * η := by nlinarith [mul_nonneg (sub_nonneg.2 hhk) hη]
  have hz' : 0 < z - η := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hDp hM) a1) hw.le
  have a3 : (m + n) * w * (k * (z - η)) ≤ (m * x + n * w) * (k * z - h * η) := by
    refine mul_le_mul ?_ a2 (mul_pos hk hz').le ?_
    · nlinarith [mul_le_mul_of_nonneg_left hwx hm.le]
    · exact add_nonneg (mul_nonneg hm.le (hw.le.trans hwx)) (mul_nonneg hn hw.le)
  have a4 : h * D * (m * N + n * M) ≤ (m + n) * (h * D * N) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMN hn) (mul_pos hh hDp).le
    linarith
  have hmn : 0 < m + n := by linarith
  have a5 : w * (k * (z - η)) ≤ h * D * N := by
    have : (m + n) * (w * (k * (z - η))) ≤ (m + n) * (h * D * N) := by linarith
    exact le_of_mul_le_mul_left this hmn
  have a6 : D * (k * M) ≤ D * (h * N) := by
    have := mul_le_mul_of_nonneg_left a1 hk.le
    linarith
  exact le_of_mul_le_mul_left a6 hDp

end Minimality.H29.NeedleMotion
