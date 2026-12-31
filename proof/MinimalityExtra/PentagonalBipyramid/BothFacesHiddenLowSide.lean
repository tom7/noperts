module

public import MinimalityExtra.PentagonalBipyramid.Cases
public import MinimalityExtra.PentagonalBipyramid.NarrowVertexBehindAFaceWithACenter
public import MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces
public import MinimalityExtra.PentagonalBipyramid.FaceForms
public import MinimalityExtra.BipyramidShortEdge
public import MinimalityExtra.BipyramidWithTwoHeightTestsAtAShortEdge
public import MinimalityExtra.EdgeShadowRules
public import MinimalityExtra.TiedSides
public import MinimalityExtra.BipyramidWithAPlaneQuadrilateralOutline

@[expose] public section

/-!
# The faces `045`, `046` both hidden, `K > 0`, `016` hidden or edge-on (`S₀ = H + m - b s₀ ≤ 0`)

`X4 = (1 - b) k + m (1 - J - c) < 0`, `Y4 = 1 - c - k + J (m - b) < 0`, `A3 = c (a - 1 - m) - b (J + k - 1)`. There is a center at `4`.
The pentagon shadow (`A3 ≥ 0`, `k ≤ J m`), a ring vertex in the plane of the apexes (`A3 = 0`, `b ≤ 1`), an apex edge at a narrow
vertex (`A3 ≤ 0`, `E1 > 0`), and for `A3 > 0`, `k > J m`, `e ≥ 0` a height test, a short edge test or an apex edge at a narrow vertex.
The hypotheses `low` and `rest` of `J_bothHiddenLow` are the other two regions. `BothFacesHiddenSingleRegions` continues with them.
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.EdgeViewOfABipyramid (rename)
open MinimalityExtra.RingAndQuadrilateral
open MinimalityExtra.SweepThroughAFace
open Minimality.TricappedViews (on off')

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

namespace BothHiddenLow

/-- `y > W r` in step 3, with `y = b s1`, `W = 1 + m - a`, `(1 - J) r = k + c s1`. -/
theorem y_gt {a b m J c k s1 r : ℝ} (b0 : 0 < b) (c0 : 0 < c) (k0 : 0 < k) (J1 : J < 1) (r1 : 1 < r)
    (eR : (1 - J) * r = k + c * s1) (A3 : b * (J + k - 1) ≤ c * (a - 1 - m)) : (1 + m - a) * r < b * s1 := by
  have j : 0 < 1 - J := sub_pos.2 J1
  have e : c * (1 - J) * (b * s1 - (1 + m - a) * r) = (1 - J) * (r * (c * (a - 1 - m) - b * (J + k - 1)) + b * k * (r - 1)) := by
    linear_combination (-b * (1 - J)) * eR
  have p : 0 < r * (c * (a - 1 - m) - b * (J + k - 1)) + b * k * (r - 1) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (mul_pos (mul_pos b0 k0) (by linarith))
  have h := mul_pos j p
  rw [← e] at h
  linarith [pos_of_mul_pos_right h (mul_pos c0 j).le]

example : ∃ a b m J c k s1 r : ℝ, 0 < b ∧ 0 < c ∧ 0 < k ∧ J < 1 ∧ 1 < r ∧ (1 - J) * r = k + c * s1 ∧ b * (J + k - 1) ≤ c * (a - 1 - m) :=
  ⟨3, 1, 1, 1 / 2, 1, 1 / 2, 1 / 2, 2, by norm_num⟩

/-- The face `015` seen from the vertex `2` says that `1 < a`. -/
theorem one_lt_a (R : N.Ring x U V) (L : N.Label) : 1 < N.a := by
  have F := face015_of R L
  have h := face_lt R.a0 2 5
  have h2 : ⟪U 0, x 2 - x 3⟫ < ⟪U 0, x 5 - x 3⟫ := by
    simp only [inner_sub_right] at h ⊢
    linarith
  have e : N.a * ⟪U 0, x 2 - x 3⟫ = ⟪U 0, x 5 - x 3⟫ - N.b * ⟪U 0, x 4 - x 3⟫ + N.m * ⟪U 0, x 6 - x 3⟫ := by
    have := congrArg (fun v => ⟪U 0, v⟫) R.hm
    simp only [inner_sub_right (𝕜 := ℝ) (U 0) (N.a • (x 2 - x 3) + N.b • (x 4 - x 3)), inner_add_right, real_inner_smul_right] at this
    linarith
  have P : 0 < ⟪U 0, x 5 - x 3⟫ := by
    refine pos_of_mul_pos_right (a := 1 - N.J) ?_ (sub_pos.2 L.J1).le
    rw [F.p]; exact mul_pos (add_pos (mul_pos L.c0 L.s10) L.k0) F.g
  have q : ⟪U 0, x 5 - x 3⟫ < N.a * ⟪U 0, x 5 - x 3⟫ := by
    have h1 := mul_lt_mul_of_pos_left h2 L.a0
    have h3 : 0 < (N.m - N.b * N.s1) * ⟪U 0, x 6 - x 3⟫ := mul_pos (sub_pos.2 L.mb) F.g
    rw [F.e] at e
    linarith
  exact lt_of_mul_lt_mul_right (by rwa [one_mul]) P.le

/-- What holds in the region. -/
structure Facts (N : Nums) : Prop where
  H0 : N.H < 0
  bs : N.b * N.s0 < N.m
  f1 : 1 < N.f
  a1 : 1 < N.a
  mb : N.m ≤ N.b
  s01 : N.s0 < 1
  ck : 1 < N.c + N.k
  Jc : 1 ≤ N.J + N.c
  cm : N.b * (1 - N.k) < N.c * N.m
  bf : N.b + N.d * N.m < N.b * N.f

theorem facts (R : N.Ring x U V) (L : N.Label) (h : ¬ Loc x) (c4 : Center x 4) (K : 0 < N.K) (S0 : N.H + N.m ≤ N.b * N.s0) :
    Facts N := by
  obtain ⟨H0, bs⟩ := BothHidden.center_low R L c4 S0
  have s00 : 0 < N.s0 := L.s10.trans L.s01
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have iH : N.i * N.H < 0 := mul_neg_of_pos_of_neg L.i0 H0
  have f1 : 1 < N.f := by linarith [L.e2, mul_pos L.d0 s00]
  have a1 := one_lt_a R L
  have mb := (noOne R L h).1
  have s01 := s0_lt_one_of_faces R L
  have Jc : 1 ≤ N.J + N.c := not_lt.1 fun q => h (J_narrow R L (by linarith) K q)
  have cs : 1 - N.k < N.c * N.s0 := by linarith [L.e1, mul_neg_of_pos_of_neg J0 H0]
  have ck : 1 < N.c + N.k := by linarith [mul_lt_mul_of_pos_left s01 L.c0]
  have cm : N.b * (1 - N.k) < N.c * N.m := by
    have h1 := mul_lt_mul_of_pos_left cs L.b0
    have h2 := mul_lt_mul_of_pos_left bs L.c0
    linarith
  have bf : N.b + N.d * N.m < N.b * N.f := by
    have h1 : N.d * N.m ≤ N.d * (N.b * N.s0 - N.H) := mul_le_mul_of_nonneg_left (by linarith) L.d0.le
    have h2 : N.d * -N.H < N.i * N.b * -N.H := mul_lt_mul_of_pos_right L.di (neg_pos.2 H0)
    have h3 : N.b * N.f = N.b - N.b * (N.i * N.H) + N.b * (N.d * N.s0) := by linear_combination N.b * L.e2
    linarith
  exact ⟨H0, bs, f1, a1, mb, s01, ck, Jc, cm, bf⟩

/-- **Step 1**, `A3 ≥ 0`, `k ≤ J m`: the pentagon shadow. -/
theorem shadow (R : N.Ring x U V) (L : N.Label) (F : Facts N) (K : 0 < N.K) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (A3 : N.b * (N.J + N.k - 1) ≤ N.c * (N.a - 1 - N.m)) (km : N.k ≤ N.J * N.m) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have j0 : 0 < 1 - N.i := by linarith [L.iJ, L.J1]
  have cB : N.b * N.J < N.c * (N.a - 1) := by linarith [F.cm]
  have dJ : N.d * N.J < N.c * (1 - N.i) := by
    have h1 := mul_lt_mul_of_pos_left cB L.d0
    have h2 := mul_lt_mul_of_pos_left (show N.d * (N.a - 1) < N.b * (1 - N.i) by unfold Nums.K at K; linarith) L.c0
    have h3 : N.b * (N.d * N.J) < N.b * (N.c * (1 - N.i)) := by linarith
    exact lt_of_mul_lt_mul_left h3 L.b0.le
  have fd : (1 - N.i) * (1 - N.c - N.k) < N.J * (N.f - N.d) := by
    have cs : 1 - N.k < N.c * N.s0 := by linarith [L.e1, mul_neg_of_pos_of_neg J0 F.H0]
    have h1 : N.J * N.d * (N.c * (1 - N.s0)) ≤ N.J * N.d * (N.c + N.k - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg J0.le L.d0.le)
    have h2 : N.d * N.J * (N.c + N.k - 1) ≤ N.c * (1 - N.i) * (N.c + N.k - 1) := mul_le_mul_of_nonneg_right dJ.le (by linarith [F.ck])
    have h3 : N.J * N.d * (1 - N.s0) ≤ (1 - N.i) * (N.c + N.k - 1) := by
      refine le_of_mul_le_mul_left (a := N.c) ?_ L.c0
      linarith
    have h4 : N.J * (N.f - N.d) = N.J - N.J * N.i * N.H - N.J * N.d * (1 - N.s0) := by linear_combination N.J * L.e2
    have h5 : N.J * N.i * N.H < 0 := mul_neg_of_pos_of_neg (mul_pos J0 L.i0) F.H0
    linarith
  exact J_pentagonShadow R L X km fd A3

/-- `X4 < 0`, `k > J m` and `b ≤ 1` give `b J + c > 1`. -/
theorem one_lt_bJc (L : N.Label) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (km : N.J * N.m < N.k) (b1 : N.b ≤ 1) :
    1 < N.b * N.J + N.c := by
  have h1 := mul_le_mul_of_nonneg_left km.le (sub_nonneg.2 b1)
  have h2 : N.m * (1 - N.b * N.J - N.c) < 0 := by linarith
  linarith [neg_of_mul_neg_right h2 L.m0.le]

/-- **Step 2a**, `A3 = 0`, `k > J m`, `b ≤ 1`: a ring vertex in the plane of the apexes. -/
theorem ringPlane (R : N.Ring x U V) (L : N.Label) (K : 0 < N.K) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0)
    (A3 : N.c * (N.a - 1 - N.m) = N.b * (N.J + N.k - 1)) (km : N.J * N.m < N.k)
    (b1 : N.b ≤ 1) : Loc x := by
  have g := one_lt_bJc L X km b1
  have Jm : N.J * N.m < N.b * N.J + N.c + N.k - 1 := by linear_combination Y
  have bdj : N.d * (N.a - 1) ≤ N.b * (1 - N.i) := by unfold Nums.K at K; linarith
  exact bipyramidWithARingVertexInThePlaneOfTheApexesIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 b1 g Jm bdj A3

/-- **Step 2b**, `A3 ≤ 0`, `E1 > 0`: an apex edge at a narrow vertex (`noTwo.edge16`). -/
theorem narrow (R : N.Ring x U V) (L : N.Label) (F : Facts N) (A3 : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1))
    (E1 : N.k * (N.i - N.d) < (N.J + N.c - 1) * (N.f - 1)) : Loc x := by
  by_contra h
  have := (noTwo R L h).edge16 A3 F.bf
  linarith

/-- **Step 3**, `m ≤ a`: `b ≤ 1` by a height test at the short edge, `b > 1` by the short edge test. -/
private theorem shortEdge (R : N.Ring x U V) (L : N.Label) (F : Facts N) (K : 0 < N.K) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (A3 : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m)) (km : N.J * N.m < N.k) (e : 1 + N.d ≤ N.i + N.f) (ma : N.m ≤ N.a) : Loc x := by
  have j0 : 0 < 1 - N.i := by linarith [L.iJ, L.J1]
  have J0 : 0 < 1 - N.J := by linarith [L.J1]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (1 - N.i) * r = N.f - N.d * N.s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  have eR : (1 - N.J) * r = N.k + N.c * N.s1 := by
    have h : (1 - N.i) * ((1 - N.J) * r - (N.k + N.c * N.s1)) = 0 := by linear_combination (1 - N.J) * hr - L.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  have r1 : 1 < r := by
    have : (1 - N.J) * 1 < (1 - N.J) * r := by linarith [L.R1]
    exact lt_of_mul_lt_mul_left this J0.le
  have w : N.m - N.b * N.s1 < N.a - 1 := by
    have h1 : 0 < N.b * (1 - N.J) * (r - 1) := mul_pos (mul_pos L.b0 J0) (by linarith)
    have h2 : N.c * (N.a - 1 - (N.m - N.b * N.s1)) - N.b * (1 - N.J) * (r - 1) =
        N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1) := by linear_combination (-N.b) * eR
    have h3 : 0 < N.c * (N.a - 1 - (N.m - N.b * N.s1)) := by linarith
    linarith [pos_of_mul_pos_right h3 L.c0.le]
  have fd : (1 - N.i) * (1 - N.c - N.k) < N.J * (N.f - N.d) := by
    have h1 : (1 - N.i) * (1 - N.c - N.k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos j0.le (by linarith [F.ck])
    have h2 : 0 < N.J * (N.f - N.d) := mul_pos (L.i0.trans L.iJ) (by linarith)
    linarith
  have test : (N.m - N.b * N.s1) * (1 - N.i + N.d) ≤ (N.a - 1) * N.f :=
    mul_le_mul w.le (by linarith) (by linarith [L.d0]) (by linarith [F.a1])
  have K' : N.d * (N.a - 1) < N.b * (1 - N.i) := by unfold Nums.K at K; linarith
  have A3' : N.b * (N.J + N.c + N.k - 1) < N.c * (N.a - 1 + N.b - N.m) := by linarith
  rcases le_or_gt N.b 1 with b1 | b1
  · have bs : N.b * N.s1 ≤ r := by
      have := mul_le_mul_of_nonneg_right b1 L.s10.le
      linarith [L.s11]
    have g : 1 ≤ N.b * N.J + N.c := (one_lt_bJc L X km b1).le
    exact bipyramidWithAHeightTestAtAShortEdgeIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 r
      R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.es hr L.s10 L.mb bs km F.Jc g
      K' A3' fd test
  · exact bipyramidWithAShortEdgeTestIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 r
      R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.d0 L.iJ L.J1 L.es L.s10 L.mb b1 F.Jc km
      K' hr A3' fd (Or.inl ma) (Or.inl test)

/-- **Step 3**, `m > a`: an apex edge at a narrow vertex, in the numbering `1 2 3 4 0` with the apexes exchanged. -/
private theorem apexEdge (R : N.Ring x U V) (L : N.Label) (F : Facts N) (A3 : N.b * (N.J + N.k - 1) ≤ N.c * (N.a - 1 - N.m))
    (e : 1 + N.d ≤ N.i + N.f) (ma : N.a < N.m) : Loc x := by
  have a0 := L.a0
  have j0 : 0 < 1 - N.J := by linarith [L.J1]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (1 - N.J) * r = N.k + N.c * N.s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  have r1 : 1 < r := by
    have : (1 - N.J) * 1 < (1 - N.J) * r := by linarith [L.R1]
    exact lt_of_mul_lt_mul_left this j0.le
  have y := y_gt L.b0 L.c0 L.k0 L.J1 r1 hr A3
  have key : r + N.m - N.b * N.s1 < N.a := by
    have := mul_pos (show 0 < r - 1 by linarith) (show 0 < N.m - N.a by linarith)
    linarith
  have hσ : Function.Injective (![1, 2, 3, 4, 0, 6, 5] : Fin 7 → Fin 7) := by decide
  have h21 : x 2 - x 1 = view x (1 / N.a - N.i) (-N.b / N.a + N.d) (N.m / N.a - N.f) := by
    rw [diff R 2 1]; simp [cp, ce, cg]
  have h31 : x 3 - x 1 = view x (-N.i) N.d (-N.f) := by
    rw [diff R 3 1]; simp [cp, ce, cg]
  have h51 : x 5 - x 1 = view x (1 - N.i) N.d (-N.f) := by
    rw [diff R 5 1]; simp [cp, ce, cg]
  have h61 : x 6 - x 1 = view x (-N.i) N.d (1 - N.f) := by
    rw [diff R 6 1]; simp [cp, ce, cg]
  have h62 : x 6 - x 2 = (x 6 - x 3) - (x 2 - x 3) := by module
  have h2 : x 2 - x 3 = view x (1 / N.a) (-N.b / N.a) (N.m / N.a) := by
    have := from_three R 2
    simpa [cp, ce, cg] using this
  refine Loc.of_comp hσ (bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert (fun i => x (![1, 2, 3, 4, 0, 6, 5] i))
    ![V 1, V 2, 0, 0, 0] ![U 1, U 2, U 3, 0, U 0]
    (rename R.b1 _ (by decide)) (rename R.b2 _ (by decide)) (rename R.a1 _ (by decide)) (rename R.a2 _ (by decide))
    (rename R.a3 _ (by decide)) (rename R.a0 _ (by decide)) ?_ ?_ ?_)
  · change 0 ≤ det3 (x 6 - x 1) (x 5 - x 1) (x 2 - x 1) * det3 (x 6 - x 1) (x 5 - x 1) (x 3 - x 1)
    rw [h61, h51, h21, h31, det_view, det_view]
    have e1 : ((-N.i) * (N.d * (N.m / N.a - N.f) - (-N.f) * (-N.b / N.a + N.d)) - N.d * ((1 - N.i) * (N.m / N.a - N.f) - (-N.f) * (1 / N.a - N.i))
        + (1 - N.f) * ((1 - N.i) * (-N.b / N.a + N.d) - N.d * (1 / N.a - N.i)) : ℝ) =
        (N.b * (N.i + N.f - 1) - N.d * (1 + N.m - N.a)) / N.a := by field_simp; ring
    have e2 : ((-N.i) * (N.d * (-N.f) - (-N.f) * N.d) - N.d * ((1 - N.i) * (-N.f) - (-N.f) * (-N.i))
        + (1 - N.f) * ((1 - N.i) * N.d - N.d * (-N.i)) : ℝ) = N.d := by ring
    rw [e1, e2]
    have W : N.d * (1 + N.m - N.a) ≤ N.b * (N.i + N.f - 1) := by
      have h1 := mul_le_mul_of_nonneg_left (show 1 + N.m - N.a ≤ N.b by linarith [F.mb, F.a1]) L.d0.le
      have h2 := mul_le_mul_of_nonneg_left (show N.d ≤ N.i + N.f - 1 by linarith) L.b0.le
      linarith
    have := mul_nonneg (mul_self_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)))
      (mul_nonneg (div_nonneg (sub_nonneg.2 W) a0.le) L.d0.le)
    linarith
  · change 0 < ⟪U 3, x 6 - x 2⟫
    have z5 : ⟪U 3, x 5 - x 3⟫ = 0 := by rw [← face_eq R.a3 3 5, sub_self, inner_zero_right]
    have z4 : ⟪U 3, x 4 - x 3⟫ = 0 := by rw [face_eq R.a3 4 5, z5]
    have n6 : ⟪U 3, x 6 - x 3⟫ < 0 := by
      have := face_lt R.a3 6 3
      rwa [sub_self, inner_zero_right] at this
    have h := congrArg (fun v => ⟪U 3, v⟫) R.hm
    simp only [inner_sub_right (𝕜 := ℝ) (U 3) (N.a • (x 2 - x 3) + N.b • (x 4 - x 3)), inner_add_right, real_inner_smul_right, z4, z5] at h
    have t : N.a * ⟪U 3, x 6 - x 2⟫ = (N.a - N.m) * ⟪U 3, x 6 - x 3⟫ := by
      rw [h62, inner_sub_right]; linear_combination h
    exact pos_of_mul_pos_right (t ▸ mul_pos_of_neg_of_neg (by linarith) n6) a0.le
  · change 0 < ⟪U 0, x 6 - x 2⟫
    have G := face015_of R L
    have t : (N.a * (1 - N.J)) * ⟪U 0, x 6 - x 2⟫ = ((1 - N.J) * (N.a - (r + N.m - N.b * N.s1))) * ⟪U 0, x 6 - x 3⟫ := by
      have h := congrArg (fun v => ⟪U 0, v⟫) R.hm
      simp only [inner_sub_right (𝕜 := ℝ) (U 0) (N.a • (x 2 - x 3) + N.b • (x 4 - x 3)), inner_add_right, real_inner_smul_right, G.e] at h
      rw [h62, inner_sub_right]
      linear_combination (1 - N.J) * h - G.p + ⟪U 0, x 6 - x 3⟫ * hr
    have p := mul_pos (mul_pos j0 (sub_pos.2 key)) G.g
    rw [← t] at p
    exact pos_of_mul_pos_right p (mul_pos a0 j0).le

/-- **Step 3**: `A3 > 0`, `k > J m`, `e ≥ 0`. -/
theorem tall (R : N.Ring x U V) (L : N.Label) (F : Facts N) (K : 0 < N.K) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (A3 : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m)) (km : N.J * N.m < N.k) (e : 1 + N.d ≤ N.i + N.f) : Loc x := by
  rcases le_or_gt N.m N.a with ma | ma
  · exact shortEdge R L F K X A3 km e ma
  · exact apexEdge R L F A3.le e ma

/-- **`X4, Y4 < 0`, `S₀ ≤ 0`, `K > 0`**, up to two regions. `low`: `A3 ≤ 0`, `E1 ≤ 0` (then `e > 0`), and at `A3 = 0` also `k > J m` and
`b > 1`. `rest`: `A3 > 0`, `k > J m`, `e < 0` (then `b > 1`). -/
theorem J_bothHiddenLow (R : N.Ring x U V) (L : N.Label) (c4 : Center x 4) (K : 0 < N.K)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (S0 : N.H + N.m ≤ N.b * N.s0)
    (low : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1) → (N.J + N.c - 1) * (N.f - 1) ≤ N.k * (N.i - N.d) → 1 + N.d < N.i + N.f →
      (N.c * (N.a - 1 - N.m) = N.b * (N.J + N.k - 1) → N.J * N.m < N.k ∧ 1 < N.b) → Loc x)
    (rest : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) → N.J * N.m < N.k → N.i + N.f < 1 + N.d → 1 < N.b → Loc x) : Loc x := by
  by_contra h
  have F := facts R L h c4 K S0
  have e_of : N.d < N.i → 1 + N.d < N.i + N.f := fun q => by linarith [F.f1]
  have A3le : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1) → (N.c * (N.a - 1 - N.m) = N.b * (N.J + N.k - 1) → N.J * N.m < N.k) → False := by
    intro A3 km
    rcases lt_or_ge (N.k * (N.i - N.d)) ((N.J + N.c - 1) * (N.f - 1)) with E1 | E1
    · exact h (narrow R L F A3 E1)
    have di : N.d ≤ N.i := by
      have : 0 ≤ N.k * (N.i - N.d) := le_trans (mul_nonneg (by linarith [F.Jc]) (by linarith [F.f1])) E1
      linarith [nonneg_of_mul_nonneg_right this L.k0]
    have e : 1 + N.d < N.i + N.f := by linarith [F.f1]
    refine h (low A3 E1 e fun q => ⟨km q, ?_⟩)
    by_contra! b1
    exact h (ringPlane R L K X Y q (km q) b1)
  rcases lt_trichotomy (N.c * (N.a - 1 - N.m)) (N.b * (N.J + N.k - 1)) with A3 | A3 | A3
  · exact A3le A3.le fun q => absurd q A3.ne
  · rcases le_or_gt N.k (N.J * N.m) with km | km
    · exact h (shadow R L F K X A3.ge km)
    · exact A3le A3.le fun _ => km
  · rcases le_or_gt N.k (N.J * N.m) with km | km
    · exact h (shadow R L F K X A3.le km)
    rcases le_or_gt (1 + N.d) (N.i + N.f) with e | e
    · exact h (tall R L F K X A3 km e)
    refine h (rest A3 km e ?_)
    by_contra! b1
    have : N.d < N.i := L.di.trans_le (by simpa using mul_le_mul_of_nonneg_left b1 L.i0.le)
    linarith [e_of this]

end BothHiddenLow

end MinimalityExtra.PentagonalBipyramid
