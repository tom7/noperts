module

public import MinimalityExtra.PentagonalBipyramid.BothFacesHiddenLowSide
public import MinimalityExtra.PentagonalBipyramid.FaceForms
public import MinimalityExtra.ViewAlongAnApexEdge
public import MinimalityExtra.SectionOfABipyramid
public import MinimalityExtra.ThreeViewsOfABipyramid
public import MinimalityExtra.OneLabel
public import MinimalityExtra.TiedSides

@[expose] public section

/-!
# The faces `045`, `046` both hidden, `K > 0`, `S₀ ≤ 0`: the regions of `BothFacesHiddenLowSide` that were left

`A₃ = c (a - 1 - m) - b (J + k - 1)`, `E₁ = (J + c - 1) (f - 1) - k (i - d)`. For `A₃ ≤ 0`: a view along an apex edge or parallel sides, up to one tie (the
hypothesis `tie` of `J_bothHiddenSingle`, see `BothFacesHidden`). For `A₃ > 0`: an apex edge or a short edge, up to the region `last`
(`BothFacesHiddenLastRegion`).
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.EdgeViewOfABipyramid (rename)
open MinimalityExtra.RingAndQuadrilateral
open MinimalityExtra.SweepThroughAFace
open Minimality.TricappedViews (on off')

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

namespace BothHiddenSingle

open BothHiddenLow (Facts facts y_gt shadow ringPlane narrow tall)

/-- `b J + c > 1` for `b ≤ 1`. -/
private theorem one_lt_bJc_of (L : N.Label) (F : Facts N) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (b1 : N.b ≤ 1) :
    1 < N.b * N.J + N.c := by
  rcases le_or_gt N.k (N.J * N.m) with km | km
  · have h1 := mul_le_mul_of_nonneg_left km L.b0.le
    have h2 : N.m * 1 < N.m * (N.b * N.J + N.c) := by linarith [F.cm, F.mb]
    exact lt_of_mul_lt_mul_left h2 L.m0.le
  · exact BothHiddenLow.one_lt_bJc L X km b1

/-- Where `E₁ ≤ 0` and `(J, k)` is below the face line, `v ≤ M`, and strictly if `E₁ < 0`. -/
private theorem v_le_M (L : N.Label) (F : Facts N) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (E1 : (N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d) ≤ 0)
    (M v : ℝ) (hM : M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a)) (hv : v * N.b = M + N.m - N.a)
    (LA : N.J * M + N.k - (1 - N.c) * v ≤ 0) :
    v ≤ M ∧ ((N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d) < 0 → v < M) := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have M' : M = v * N.b + N.a - N.m := by linarith
  have ib : 0 < N.i * N.b - N.d := sub_pos.2 L.di
  rcases le_or_gt N.b 1 with b1 | b1
  · have am : 0 < N.a - N.m := by linarith [F.mb, F.a1]
    have g : 1 < N.b * N.J + N.c := one_lt_bJc_of L F X b1
    have q : N.J * M + N.k - (1 - N.c) * v = N.J * (N.a - N.m) + N.k + (N.b * N.J + N.c - 1) * v := by rw [M']; ring
    have q1 : (N.b * N.J + N.c - 1) * v < 0 := by
      have := mul_pos J0 am
      linarith [L.k0]
    have vneg : v < 0 := neg_of_mul_neg_right q1 (by linarith)
    have h1 : 0 ≤ v * (N.b - 1) := mul_nonneg_of_nonpos_of_nonpos vneg.le (by linarith)
    have h2 : v < M := by
      have : M - v = (N.a - N.m) + v * (N.b - 1) := by rw [M']; ring
      linarith
    exact ⟨h2.le, fun _ => h2⟩
  have vD : v * (N.i * N.b - N.d) = -((N.f - 1) + N.i * (N.a - N.m)) := mul_left_cancel₀ L.b0.ne' (by
    linear_combination (N.i * N.b - N.d) * hv + hM)
  have Mv : (M - v) * (N.i * N.b - N.d) = (N.a - N.m) * (N.i - N.d) - (N.b - 1) * (N.f - 1) := by
    rw [M']; linear_combination (N.b - 1) * vD
  have g0 : 0 < N.f - 1 := by linarith [F.f1]
  have cs : N.s0 * (N.c * N.i + N.J * N.d) = N.i * (1 - N.k) + N.J * (N.f - 1) := by
    linear_combination N.i * L.e1 - N.J * L.e2
  have XX : N.J * (N.f - 1) - N.i * N.k < N.i * (N.c - 1) + N.J * N.d := by
    have : N.s0 * (N.c * N.i + N.J * N.d) < 1 * (N.c * N.i + N.J * N.d) :=
      mul_lt_mul_of_pos_right F.s01 (add_pos (mul_pos L.c0 L.i0) (mul_pos J0 L.d0))
    linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = N.i * (N.c - 1) + N.J * N.d := ⟨_, rfl⟩
  have la : N.k * N.i * (N.b - 1) ≤ (N.a - N.m) * Z + (N.b - 1) * (N.J * (N.f - 1)) := by
    have h1 := mul_nonpos_of_nonpos_of_nonneg LA ib.le
    have h2 : (N.J * M + N.k - (1 - N.c) * v) * (N.i * N.b - N.d) =
        -((N.a - N.m) * Z) + N.k * (N.i * N.b - N.d) - (N.b * N.J + N.c - 1) * (N.f - 1) := by
      rw [M', hZ]; linear_combination (N.b * N.J + N.c - 1) * vD
    linarith
  have Z0 : 0 < Z := by
    by_contra! z
    have h1 : -Z < N.i * N.k - N.J * (N.f - 1) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (show 0 < N.b - 1 by linarith)
    have h3 : (N.b - 1) * -Z < -(N.a - N.m) * -Z := by linarith
    have h4 : N.b - 1 < -(N.a - N.m) := lt_of_mul_lt_mul_right h3 (by linarith)
    linarith [F.mb, F.a1]
  have id : 0 ≤ N.i - N.d := by
    have h1 : 0 ≤ (N.J + N.c - 1) * (N.f - 1) := mul_nonneg (by linarith [F.Jc]) g0.le
    exact nonneg_of_mul_nonneg_right (show 0 ≤ N.k * (N.i - N.d) by linarith) L.k0
  have la' := mul_le_mul_of_nonneg_right la id
  have bi : 0 < N.i * (N.b - 1) := mul_pos L.i0 (by linarith)
  have main : (N.a - N.m) * (N.i - N.d) - (N.b - 1) * (N.f - 1) ≥ 0 ∧
      ((N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d) < 0 → 0 < (N.a - N.m) * (N.i - N.d) - (N.b - 1) * (N.f - 1)) := by
    have key : Z * ((N.a - N.m) * (N.i - N.d) - (N.b - 1) * (N.f - 1)) =
        ((N.a - N.m) * Z + (N.b - 1) * (N.J * (N.f - 1))) * (N.i - N.d) - N.k * N.i * (N.b - 1) * (N.i - N.d)
        + N.i * (N.b - 1) * (N.k * (N.i - N.d) - (N.J + N.c - 1) * (N.f - 1)) := by rw [hZ]; ring
    constructor
    · have h1 := mul_nonneg bi.le (show 0 ≤ N.k * (N.i - N.d) - (N.J + N.c - 1) * (N.f - 1) by linarith)
      exact nonneg_of_mul_nonneg_right (show 0 ≤ Z * ((N.a - N.m) * (N.i - N.d) - (N.b - 1) * (N.f - 1)) by linarith) Z0
    · intro q
      have h1 := mul_pos bi (show 0 < N.k * (N.i - N.d) - (N.J + N.c - 1) * (N.f - 1) by linarith)
      exact pos_of_mul_pos_right (show 0 < Z * ((N.a - N.m) * (N.i - N.d) - (N.b - 1) * (N.f - 1)) by linarith) Z0.le
  constructor
  · have : 0 ≤ (M - v) * (N.i * N.b - N.d) := by rw [Mv]; exact main.1
    linarith [nonneg_of_mul_nonneg_left this ib]
  · intro q
    have : 0 < (M - v) * (N.i * N.b - N.d) := by rw [Mv]; exact main.2 q
    linarith [pos_of_mul_pos_left this ib.le]

/-- `(g + i) (1 + J h) < (J + k) (1 + p)` for `p = i h` between `g - d` and `g`. -/
private theorem q_lt {i d J k g p : ℝ} (i0 : 0 < i) (d0 : 0 < d) (iJ : i < J) (J1 : J < 1) (k0 : 0 < k) (g0 : 0 ≤ g)
    (Jg : J * g ≤ k * (i - d)) (p0 : g - d ≤ p) : (g + i) * (i + J * p) < (J + k) * i * (1 + p) := by
  have J0 := i0.trans iJ
  have h1 : 0 ≤ (p - (g - d)) * (k * i - J * g) :=
    mul_nonneg (by linarith) (by linarith [mul_nonneg k0.le d0.le])
  have h2 := mul_le_mul_of_nonneg_left Jg g0
  have h3 : i * g ≤ k * (i - d) := (mul_le_mul_of_nonneg_right iJ.le g0).trans Jg
  have h4 : 0 < i * (J - i) := mul_pos i0 (by linarith)
  have h5 : 0 ≤ g * k * d := mul_nonneg (mul_nonneg g0 k0.le) d0.le
  have h6 : 0 ≤ J * g * d := mul_nonneg (mul_nonneg J0.le g0) d0.le
  have h7 : 0 ≤ k * d * (1 - i) := mul_nonneg (mul_pos k0 d0).le (by linarith)
  linarith

example : ∃ i d J k g p : ℝ, 0 < i ∧ 0 < d ∧ i < J ∧ J < 1 ∧ 0 < k ∧ 0 ≤ g ∧ J * g ≤ k * (i - d) ∧ g - d ≤ p :=
  ⟨1 / 4, 1 / 8, 1 / 2, 1, 1 / 8, 0, by norm_num⟩

/-- The row of the face `016` at `A - E` where `u < 0` and `v ≥ 0` and `c > 1`. -/
private theorem row_u (L : N.Label) (F : Facts N) (S0 : N.H + N.m ≤ N.b * N.s0) (E1 : (N.J + N.c - 1) * (N.f - 1) ≤ N.k * (N.i - N.d))
    (c1 : 1 < N.c) (K0 : 0 < N.b * (1 - N.i) - N.d * (N.a - 1)) (v0 : N.i * (N.a - N.m) ≤ 1 - N.f) (G : ℝ) (hG : G * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1))
    (u0 : N.m * G < N.a - 1) : (N.c - 1) * (N.a - 1 - N.m * G) < N.b * (N.J + N.k * G) := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have H0 := F.H0
  have g0 : 0 < N.f - 1 := by linarith [F.f1]
  have D0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  obtain ⟨h, hh⟩ : ∃ h, h = -N.H := ⟨_, rfl⟩
  have h0 : 0 < h := by linarith
  have ih : N.i * h = N.f - 1 - N.d * N.s0 := by rw [hh]; linear_combination -L.e2
  have s00 : 0 < N.s0 := L.s10.trans L.s01
  have ds : 0 < N.d * N.s0 := mul_pos L.d0 s00
  have hm : h ≤ N.m - N.a := by
    have : N.i * h ≤ N.i * (N.m - N.a) := by linarith
    exact le_of_mul_le_mul_left this L.i0
  have bs : N.m - h ≤ N.b * N.s0 := by linarith
  have cs : N.c * N.s0 = 1 - N.k + N.J * h := by rw [hh]; linear_combination L.e1
  have G1 : G < 1 := by
    have : N.m * G < N.m * 1 := by linarith
    exact lt_of_mul_lt_mul_left this L.m0.le
  have Jg : N.J * (N.f - 1) ≤ N.k * (N.i - N.d) := le_trans (mul_le_mul_of_nonneg_right (by linarith) g0.le) E1
  have ds1 : N.d * N.s0 ≤ N.d := by
    have := mul_le_mul_of_nonneg_left F.s01.le L.d0.le
    linarith
  have Q := q_lt (p := N.i * h) L.i0 L.d0 L.iJ L.J1 L.k0 g0.le Jg (by linarith)
  have P1 : (N.J + N.k) * (N.d * N.s0) < (N.J + N.k) * N.f - (N.f - (1 - N.i)) * (1 + N.J * h) := by
    have f' : N.f = 1 + N.i * h + N.d * N.s0 := by linarith
    have : (N.f - 1 + N.i) * (1 + N.J * h) < (N.J + N.k) * (1 + N.i * h) := by
      refine lt_of_mul_lt_mul_left (a := N.i) ?_ L.i0.le
      linarith
    have e : (N.J + N.k) * N.f = (N.J + N.k) * (1 + N.i * h) + (N.J + N.k) * (N.d * N.s0) := by
      linear_combination (N.J + N.k) * f'
    linarith
  have K : N.c * N.s0 * (1 - G) < N.J + N.k * G := by
    have k1 : N.k < 1 + N.J * h := by
      have := mul_pos L.c0 s00
      linarith
    have t1 : 0 < (1 + h) * (1 + N.J * h) - (N.J + N.k) * h := by
      have h1 := mul_lt_mul_of_pos_right k1 h0
      have h2 : N.J * h ≤ h := by
        have := mul_le_mul_of_nonneg_right L.J1.le h0.le
        linarith
      linarith
    have t2 := mul_lt_mul_of_pos_left P1 L.b0
    have t3 : (N.J + N.k) * N.d * (N.m - h) ≤ (N.J + N.k) * N.d * (N.b * N.s0) :=
      mul_le_mul_of_nonneg_left bs (mul_nonneg (by linarith [L.k0]) L.d0.le)
    have t4 := mul_pos L.d0 t1
    have t5 : N.d * (N.a - 1) * (1 + N.J * h) ≤ N.d * (N.m - 1 - h) * (1 + N.J * h) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) L.d0.le)
        (add_nonneg zero_le_one (mul_nonneg J0.le h0.le))
    have e : (N.J + N.k * G - (1 - N.k + N.J * h) * (1 - G)) * (N.b * N.f - N.d * N.m) =
        (N.J + N.k - 1 - N.J * h) * (N.b * N.f - N.d * N.m) + (N.b * (1 - N.i) - N.d * (N.a - 1)) * (1 + N.J * h) := by
      linear_combination (1 + N.J * h) * hG
    have : 0 < (N.J + N.k * G - (1 - N.k + N.J * h) * (1 - G)) * (N.b * N.f - N.d * N.m) := by
      rw [e]; linarith
    rw [cs]
    linarith [pos_of_mul_pos_left this D0.le]
  have G0 : 0 < G := by
    refine pos_of_mul_pos_left (b := N.b * N.f - N.d * N.m) ?_ D0.le
    rw [hG]; exact K0
  have s1 : N.a - 1 - N.m * G ≤ (N.m - h) * (1 - G) := by
    have := mul_nonneg h0.le G0.le
    linarith
  have mh : 0 ≤ (N.m - h) * (1 - G) := mul_nonneg (by linarith [L.a0]) (by linarith)
  have s2 : (N.c - 1) * (N.a - 1 - N.m * G) ≤ N.c * ((N.m - h) * (1 - G)) := by
    have := mul_le_mul_of_nonneg_left s1 (show 0 ≤ N.c - 1 by linarith)
    linarith
  have s3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bs (show 0 ≤ 1 - G by linarith)) L.c0.le
  have s4 := mul_lt_mul_of_pos_left K L.b0
  linarith

set_option maxHeartbeats 2000000 in
/-- **`A₃ < 0`, `E₁ ≤ 0`, `LA ≤ 0`**, one of them strict: a view along an apex edge. -/
private theorem alongEdge (R : N.Ring x U V) (L : N.Label) (F : Facts N) (e : 1 + N.d < N.i + N.f)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (S0 : N.H + N.m ≤ N.b * N.s0) (A3 : N.c * (N.a - 1 - N.m) < N.b * (N.J + N.k - 1))
    (M v : ℝ) (hM : M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a)) (hv : v * N.b = M + N.m - N.a)
    (LA : N.J * M + N.k - (1 - N.c) * v ≤ 0)
    (E1 : (N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d) ≤ 0)
    (str : N.J * M + N.k - (1 - N.c) * v < 0 ∨ (N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d) < 0) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have j0 : 0 < 1 - N.J := by linarith [L.J1]
  have a1 := F.a1
  have s01 := F.s01
  have a0 : N.a ≠ 0 := L.a0.ne'
  have k0 : N.k ≠ 0 := L.k0.ne'
  have J0' : N.J ≠ 0 := J0.ne'
  have B0 : N.b ≠ 0 := L.b0.ne'
  have D0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  obtain ⟨F4, hF⟩ : ∃ z : ℝ, z * N.k = 1 - N.J - N.c := ⟨_, div_mul_cancel₀ _ k0⟩
  obtain ⟨I, hI⟩ : ∃ z : ℝ, z * N.J = 1 - N.c - N.k := ⟨_, div_mul_cancel₀ _ J0'⟩
  obtain ⟨r, hR⟩ : ∃ r : ℝ, r * (1 - N.J) = N.c * N.s1 + N.k := ⟨_, div_mul_cancel₀ _ j0.ne'⟩
  obtain ⟨G, hG⟩ : ∃ z : ℝ, z * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) := ⟨_, div_mul_cancel₀ _ D0.ne'⟩
  obtain ⟨u, hu⟩ : ∃ z : ℝ, z * N.b = N.m * G + 1 - N.a := ⟨_, div_mul_cancel₀ _ B0⟩
  have F0 : F4 ≤ 0 := by
    have : F4 * N.k ≤ 0 := by linarith [F.Jc]
    exact nonpos_of_mul_nonpos_left this L.k0
  have r1 : 1 < r := by
    have : 1 * (1 - N.J) < r * (1 - N.J) := by linarith [L.R1]
    exact lt_of_mul_lt_mul_right this j0.le
  have FU0 := f0 R L.es hR
  have FU1 := f1 R hG hu
  have FU2 := f2 R
  have FU4 := f4 R hF
  have FV0 := g0 R L.e1 L.e2
  have FV1 := g1 R hM hv
  have FV2 := g2 R
  have FV4 := g4 R hI
  -- strict face values at the vertices
  have dx : ∀ p q : Fin 7, x p - x q = view x (cp N.a N.i N.J p - cp N.a N.i N.J q) (ce N.a N.b N.d N.c p - ce N.a N.b N.d N.c q)
      (cg N.a N.m N.f N.k p - cg N.a N.m N.f N.k q) := fun p q => diff R p q
  have U1Q : G - 1 < 0 := by
    have := below R FU1 (p := 6) (q := 1) (by rw [inner_sub_right]; linarith [(R.a1 1 (by decide) 6).2 (by decide)])
    have h1 := below R FU1 (p := 6) (q := 5) (by rw [inner_sub_right]; linarith [(R.a1 5 (by decide) 6).2 (by decide)])
    simp [cp, ce, cg] at h1
    linarith
  have U1A : N.J + u * N.c + G * N.k - 1 < 0 := by
    have h1 := below R FU1 (p := 0) (q := 5) (by rw [inner_sub_right]; linarith [(R.a1 5 (by decide) 0).2 (by decide)])
    simp [cp, ce, cg] at h1
    linarith
  have V4B : I * N.i - N.d + N.f - 1 < 0 := by
    have h1 := below R FV4 (p := 1) (q := 6) (by rw [inner_sub_right]; linarith [(R.b4 6 (by decide) 1).2 (by decide)])
    simp [cp, ce, cg] at h1
    linarith
  have V1A : M * N.J + v * N.c + N.k - 1 < 0 := by
    have h1 := below R FV1 (p := 0) (q := 6) (by rw [inner_sub_right]; linarith [(R.b1 6 (by decide) 0).2 (by decide)])
    simp [cp, ce, cg] at h1
    linarith
  have I1 : I < 1 := by
    have h1 := below R FV4 (p := 5) (q := 6) (by rw [inner_sub_right]; linarith [(R.b4 6 (by decide) 5).2 (by decide)])
    simp [cp, ce, cg] at h1
    linarith
  -- the number `β` of `B` in the face `045`
  obtain ⟨β, hβ⟩ : ∃ z : ℝ, z = N.i - N.d + F4 * N.f := ⟨_, rfl⟩
  have β1 : β < 1 := by
    have h1 := mul_nonpos_of_nonpos_of_nonneg F0 L.f0.le
    have : N.i < 1 := L.iJ.trans L.J1
    linarith [L.d0]
  have βF : F4 ≤ β := by
    have h : N.k * (β - F4) = -((N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d)) := by
      rw [hβ]; linear_combination (N.f - 1) * hF
    have : 0 ≤ N.k * (β - F4) := by linarith
    linarith [nonneg_of_mul_nonneg_right this L.k0]
  -- the direction `w₀`
  obtain ⟨wx, hx⟩ : ∃ z : ℝ, z = (1 - β) * (0 - N.i) + (β - F4) * (N.J - N.i) := ⟨_, rfl⟩
  obtain ⟨wy, hy⟩ : ∃ z : ℝ, z = (1 - β) * N.d + (β - F4) * (N.c + N.d) := ⟨_, rfl⟩
  obtain ⟨wz, hz⟩ : ∃ z : ℝ, z = (1 - β) * (1 - N.f) + (β - F4) * (N.k - N.f) := ⟨_, rfl⟩
  have wx0 : wx < 0 := by
    have h : wx = -(N.i * (1 - N.J) + N.J * N.d) * 1 + F4 * (N.J * (N.f - 1) + N.i) := by rw [hx, hβ]; ring
    have h1 : 0 < N.J * (N.f - 1) + N.i := by
      have h2 := mul_lt_mul_of_pos_left (show N.d - N.i < N.f - 1 by linarith) J0
      linarith [mul_pos L.i0 j0, mul_pos J0 L.d0]
    linarith [mul_nonpos_of_nonpos_of_nonneg F0 h1.le, mul_pos L.i0 j0, mul_pos J0 L.d0]
  have W0 : N.H * wx + N.s0 * wy + wz = 0 := by
    rw [hx, hy, hz]
    linear_combination (β - F4) * L.e1 - (1 - F4) * L.e2
  have W4 : wx + wy + F4 * wz = 0 := by
    rw [hx, hy, hz]
    linear_combination (β - F4) * hF + (1 - F4) * hβ
  have U0w : r * wx + N.s1 * wy + 1 * wz < 0 := by
    have h : r * wx + N.s1 * wy + 1 * wz = (1 - β) * (1 - r) * 1 + (1 - β) * (r - r * N.i + N.s1 * N.d - N.f) +
        (1 - β) * (r * 0) + (β - F4) * (r * (N.J - N.i) + N.s1 * (N.c + N.d) + N.k - N.f) + (1 - β) * (1 - N.i - 1 + N.i) - (1 - β) * (1 - 1) - (1 - β) * (r - 1) * 0 := by
      rw [hx, hy, hz]; ring
    have i1 : (1 - N.i) * r = N.f - N.d * N.s1 := by
      have h : (1 - N.J) * ((1 - N.i) * r - (N.f - N.d * N.s1)) = 0 := by linear_combination (1 - N.i) * hR + L.es
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
    have z1 : r - r * N.i + N.s1 * N.d - N.f = 0 := by linear_combination i1
    have z2 : r * (N.J - N.i) + N.s1 * (N.c + N.d) + N.k - N.f = 0 := by linear_combination i1 - hR
    have : r * wx + N.s1 * wy + 1 * wz = (1 - β) * (1 - r) := by rw [h, z1, z2]; ring
    rw [this]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have U1w : 1 * wx + u * wy + G * wz < 0 := by
    have h : 1 * wx + u * wy + G * wz = (1 - β) * (G - 1) + (β - F4) * (N.J + u * N.c + G * N.k - 1) +
        (1 - β + (β - F4)) * (1 - N.i + u * N.d - G * N.f) := by rw [hx, hy, hz]; ring
    have z : 1 - N.i + u * N.d - G * N.f = 0 := by
      have : N.b * (1 - N.i + u * N.d - G * N.f) = 0 := by linear_combination N.d * hu - hG
      exact (mul_eq_zero.1 this).resolve_left B0
    rw [h, z, mul_zero, add_zero]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) U1Q) (mul_nonpos_of_nonneg_of_nonpos (by linarith) U1A.le)
  have V4w : 0 < I * wx + 1 * wy + 1 * wz := by
    have h : I * wx + 1 * wy + 1 * wz = (1 - β + (β - F4)) * (1 - (I * N.i - N.d + N.f)) + (β - F4) * (I * N.J + N.c + N.k - 1) := by
      rw [hx, hy, hz]; ring
    rw [h, show I * N.J + N.c + N.k - 1 = 0 by linear_combination hI, mul_zero, add_zero]
    exact mul_pos (by linarith) (by linarith)
  have V1w : M * wx + v * wy + 1 * wz = (β - F4) * (M * N.J + v * N.c + N.k - 1) := by
    have z : 1 - M * N.i + v * N.d - N.f = 0 := by
      have : N.b * (1 - M * N.i + v * N.d - N.f) = 0 := by linear_combination N.d * hv - hM
      exact (mul_eq_zero.1 this).resolve_left B0
    have h : M * wx + v * wy + 1 * wz = (β - F4) * (M * N.J + v * N.c + N.k - 1) + (1 - β + (β - F4)) * (1 - M * N.i + v * N.d - N.f) := by
      rw [hx, hy, hz]; ring
    rw [h, z, mul_zero, add_zero]
  have V1w0 : M * wx + v * wy + 1 * wz ≤ 0 := V1w ▸ mul_nonpos_of_nonneg_of_nonpos (by linarith) V1A.le
  -- the components of `w₀`
  have Fs : 0 < 1 - F4 * N.s0 := by
    have := mul_nonpos_of_nonpos_of_nonneg F0 (L.s10.trans L.s01).le
    linarith
  have cz : wz * (1 - F4 * N.s0) = wx * (N.s0 - N.H) := by linear_combination W0 - N.s0 * W4
  have cy : wy * (1 - F4 * N.s0) = -wx * (1 - N.H * F4) := by linear_combination (1 - F4 * N.s0) * W4 - F4 * cz
  -- the two rows that can be tied
  have V2w : 0 < (-1) * wx + (-(1 / N.b)) * wy + 0 * wz := by
    have h : ((-1) * wx + (-(1 / N.b)) * wy + 0 * wz) * (N.b * N.k * (1 - F4 * N.s0)) =
        wx * ((1 - N.b) * N.k + N.m * (1 - N.J - N.c) + (N.J + N.c - 1) * (N.H + N.m - N.b * N.s0)) := by
      field_simp
      linear_combination (-N.k) * cy + wx * (N.b * N.s0 - N.H) * hF
    have Vs : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) + (N.J + N.c - 1) * (N.H + N.m - N.b * N.s0) < 0 :=
      add_neg_of_neg_of_nonpos X (mul_nonpos_of_nonneg_of_nonpos (by linarith [F.Jc]) (by linarith))
    have := h ▸ mul_pos_of_neg_of_neg wx0 Vs
    exact pos_of_mul_pos_left this (mul_pos (mul_pos L.b0 L.k0) Fs).le
  have U2w : 0 < 0 * wx + (-(N.m / N.b)) * wy + (-1) * wz := by
    have h : (0 * wx + (-(N.m / N.b)) * wy + (-1) * wz) * (N.b * N.k * (1 - F4 * N.s0)) =
        (-wx) * (N.b * N.k * (N.s0 - N.H) - N.m * (N.k + (N.J + N.c - 1) * N.H)) := by
      field_simp
      linear_combination (-(N.m * N.k)) * cy - N.b * N.k * cz - wx * N.m * N.H * hF
    have q : 0 < N.b * N.k * (N.s0 - N.H) - N.m * (N.k + (N.J + N.c - 1) * N.H) := by
      have h1 := mul_pos_of_neg_of_neg F.H0 X
      have h2 := mul_le_mul_of_nonneg_left (show N.H + N.m ≤ N.b * N.s0 from S0) L.k0.le
      linarith
    have := h ▸ mul_pos (show 0 < -wx by linarith) q
    exact pos_of_mul_pos_left this (mul_pos (mul_pos L.b0 L.k0) Fs).le
  -- the rows at `Q - B`
  have QV2 : 0 < N.i - N.d / N.b := by
    rw [sub_pos, div_lt_iff₀ L.b0]; exact L.di
  have QU2 : 0 < N.f - 1 - N.m * N.d / N.b := by
    rw [sub_pos, div_lt_iff₀ L.b0]
    linarith [F.bf]
  -- the direction `u`
  have H1' : 0 < 1 - N.H := by linarith [F.H0]
  have H1ne : 1 - N.H ≠ 0 := H1'.ne'
  obtain ⟨n, hn⟩ : ∃ z : ℝ, z * (1 - N.H) = 1 - N.s0 := ⟨_, div_mul_cancel₀ _ H1ne⟩
  have n0 : 0 < n := by
    have : 0 < n * (1 - N.H) := by rw [hn]; linarith
    exact pos_of_mul_pos_left this H1'.le
  obtain ⟨μ, hμ⟩ : ∃ z : ℝ, z * wx = -N.J - n * (1 - N.J) := ⟨_, div_mul_cancel₀ _ wx0.ne⟩
  have μ0 : 0 < μ := by
    have : μ * wx < 0 := by
      have := mul_pos n0 j0
      linarith
    exact pos_of_mul_neg_left this wx0.le
  have uy : 1 - N.c + n * N.c = μ * wy := by
    have : (1 - F4 * N.s0) * (1 - N.H) ≠ 0 := (mul_pos Fs H1').ne'
    refine mul_right_cancel₀ (mul_ne_zero this k0) ?_
    have q : (1 - N.c + n * N.c) * (1 - N.H) * N.k = (1 - N.c) * (1 - N.H) * N.k + N.c * (1 - N.s0) * N.k := by
      linear_combination N.c * N.k * hn
    have q' : (-N.J - n * (1 - N.J)) * (1 - N.H) = -N.J * (1 - N.H) - (1 - N.s0) * (1 - N.J) := by linear_combination (-(1 - N.J)) * hn
    have key : (-N.J - n * (1 - N.J)) * (1 - N.H) = N.k * (F4 * N.s0 - 1) := by
      rw [q']; linear_combination L.e1 - N.s0 * hF
    have key2 : (1 - N.c + n * N.c) * (1 - N.H) = N.k * (1 - N.H * F4) := by
      have : (1 - N.c + n * N.c) * (1 - N.H) = (1 - N.c) * (1 - N.H) + N.c * (1 - N.s0) := by linear_combination N.c * hn
      rw [this]; linear_combination (-1) * L.e1 + N.H * hF
    linear_combination (1 - F4 * N.s0) * N.k * key2 - μ * N.k * (1 - N.H) * cy + N.k * (1 - N.H) * (1 - N.H * F4) * hμ +
      N.k * (1 - N.H * F4) * key
  have uz : -N.k + n * N.k = μ * wz := by
    have : (1 - F4 * N.s0) ≠ 0 := Fs.ne'
    refine mul_right_cancel₀ (mul_ne_zero this H1ne) ?_
    have key : (-N.J - n * (1 - N.J)) * (1 - N.H) = N.k * (F4 * N.s0 - 1) := by
      have q' : (-N.J - n * (1 - N.J)) * (1 - N.H) = -N.J * (1 - N.H) - (1 - N.s0) * (1 - N.J) := by linear_combination (-(1 - N.J)) * hn
      rw [q']; linear_combination L.e1 - N.s0 * hF
    linear_combination N.k * (1 - F4 * N.s0) * hn - μ * (1 - N.H) * cz - (1 - N.H) * (N.s0 - N.H) * hμ - (N.s0 - N.H) * key
  have eu : (x 4 - x 0) - n • (x 5 - x 0) = μ • view x wx wy wz := by
    have s4 : x 4 - x 0 = view x (0 - N.J) (1 - N.c) (0 - N.k) := by simpa [cp, ce, cg] using dx 4 0
    have s5 : x 5 - x 0 = view x (1 - N.J) (0 - N.c) (0 - N.k) := by simpa [cp, ce, cg] using dx 5 0
    have q1 : (0 - N.J) - n * (1 - N.J) = μ * wx := by linear_combination (-1) * hμ
    have q2 : (1 - N.c) - n * (0 - N.c) = μ * wy := by linear_combination uy
    have q3 : (0 - N.k) - n * (0 - N.k) = μ * wz := by linear_combination uz
    have c : view x (0 - N.J) (1 - N.c) (0 - N.k) - n • view x (1 - N.J) (0 - N.c) (0 - N.k) =
        view x ((0 - N.J) - n * (1 - N.J)) ((1 - N.c) - n * (0 - N.c)) ((0 - N.k) - n * (0 - N.k)) := by unfold view; module
    rw [s4, s5, c, q1, q2, q3]
    unfold view
    module
  have uneg : ∀ {nv : ℝ³} {Q : ℝ → ℝ → ℝ → ℝ}, Form x nv Q → Q wx wy wz ≤ 0 → ⟪nv, (x 4 - x 0) - n • (x 5 - x 0)⟫ ≤ 0 := by
    intro nv Q h q
    rw [eu, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos μ0.le (form_nonpos h q)
  have upos : ∀ {nv : ℝ³} {Q : ℝ → ℝ → ℝ → ℝ}, Form x nv Q → 0 ≤ Q wx wy wz → 0 ≤ ⟪nv, (x 4 - x 0) - n • (x 5 - x 0)⟫ := by
    intro nv Q h q
    obtain ⟨t, t0, h⟩ := h
    rw [eu, real_inner_smul_right, h]
    exact mul_nonneg μ0.le (mul_nonneg t0.le q)
  -- the direction `w`
  have ew : ∀ s : ℝ, (x 0 - x 1) + s • (x 6 - x 1) = view x (N.J - N.i + s * (0 - N.i)) (N.c + N.d + s * N.d) (N.k - N.f + s * (1 - N.f)) := by
    intro s
    have s0 : x 0 - x 1 = view x (N.J - N.i) (N.c - -N.d) (N.k - N.f) := by simpa [cp, ce, cg] using dx 0 1
    have s6 : x 6 - x 1 = view x (0 - N.i) (0 - -N.d) (1 - N.f) := by simpa [cp, ce, cg] using dx 6 1
    rw [s0, s6]
    unfold view
    module
  have wex : ∃ s : ℝ, 0 ≤ s ∧ 0 ≤ 1 * (N.J - N.i + s * (0 - N.i)) + 1 * (N.c + N.d + s * N.d) + F4 * (N.k - N.f + s * (1 - N.f)) ∧
      0 ≤ (-1) * (N.J - N.i + s * (0 - N.i)) + (-(1 / N.b)) * (N.c + N.d + s * N.d) + 0 * (N.k - N.f + s * (1 - N.f)) ∧
      0 ≤ 0 * (N.J - N.i + s * (0 - N.i)) + (-(N.m / N.b)) * (N.c + N.d + s * N.d) + (-1) * (N.k - N.f + s * (1 - N.f)) := by
    have U4all : ∀ s : ℝ, s * (β - F4) ≤ 1 - β →
        0 ≤ 1 * (N.J - N.i + s * (0 - N.i)) + 1 * (N.c + N.d + s * N.d) + F4 * (N.k - N.f + s * (1 - N.f)) := by
      intro s s1
      have h : 1 * (N.J - N.i + s * (0 - N.i)) + 1 * (N.c + N.d + s * N.d) + F4 * (N.k - N.f + s * (1 - N.f)) =
          (1 - β) - s * (β - F4) := by linear_combination hF + (1 + s) * hβ
      rw [h]; linarith
    rcases βF.lt_or_eq with c | c
    · have c0 : 0 < β - F4 := sub_pos.2 c
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (β - F4) = 1 - β := ⟨_, div_mul_cancel₀ _ c0.ne'⟩
      have s0 : 0 ≤ s := by
        have : 0 ≤ s * (β - F4) := by rw [hs]; linarith
        exact nonneg_of_mul_nonneg_left this c0
      have q1 : (N.J - N.i + s * (0 - N.i)) * (β - F4) = wx := by rw [hx]; linear_combination (0 - N.i) * hs
      have q2 : (N.c + N.d + s * N.d) * (β - F4) = wy := by rw [hy]; linear_combination N.d * hs
      have q3 : (N.k - N.f + s * (1 - N.f)) * (β - F4) = wz := by rw [hz]; linear_combination (1 - N.f) * hs
      refine ⟨s, s0, U4all s hs.le, ?_, ?_⟩
      · refine nonneg_of_mul_nonneg_left (b := β - F4) ?_ c0
        refine V2w.le.trans_eq ?_
        rw [← q1, ← q2, ← q3]; ring
      · refine nonneg_of_mul_nonneg_left (b := β - F4) ?_ c0
        refine U2w.le.trans_eq ?_
        rw [← q1, ← q2, ← q3]; ring
    · have P := QU2
      obtain ⟨P2, h2⟩ : ∃ z : ℝ, z = (-1) * (N.J - N.i) + (-(1 / N.b)) * (N.c + N.d) := ⟨_, rfl⟩
      obtain ⟨P3, h3⟩ : ∃ z : ℝ, z = (-(N.m / N.b)) * (N.c + N.d) - (N.k - N.f) := ⟨_, rfl⟩
      obtain ⟨s, s0, s2, s3⟩ : ∃ s : ℝ, 0 ≤ s ∧ -P2 ≤ s * (N.i - N.d / N.b) ∧ -P3 ≤ s * (N.f - 1 - N.m * N.d / N.b) := by
        refine ⟨max 0 (max (-P2 / (N.i - N.d / N.b)) (-P3 / (N.f - 1 - N.m * N.d / N.b))), le_max_left _ _, ?_, ?_⟩
        · exact (div_le_iff₀ QV2).1 ((le_max_left _ _).trans (le_max_right _ _))
        · exact (div_le_iff₀ P).1 ((le_max_right _ _).trans (le_max_right _ _))
      refine ⟨s, s0, U4all s (by rw [← c, sub_self, mul_zero]; linarith), ?_, ?_⟩
      · have h : (-1) * (N.J - N.i + s * (0 - N.i)) + (-(1 / N.b)) * (N.c + N.d + s * N.d) + 0 * (N.k - N.f + s * (1 - N.f)) =
            P2 + s * (N.i - N.d / N.b) := by rw [h2]; ring
        rw [h]; linarith
      · have h : 0 * (N.J - N.i + s * (0 - N.i)) + (-(N.m / N.b)) * (N.c + N.d + s * N.d) + (-1) * (N.k - N.f + s * (1 - N.f)) =
            P3 + s * (N.f - 1 - N.m * N.d / N.b) := by rw [h3]; ring
        rw [h]; linarith
  -- the strict view next to `w₀`
  have vex : ∃ px py pz : ℝ, M * px + v * py + 1 * pz < 0 ∧ 1 * px + u * py + G * pz < 0 ∧ N.H * px + N.s0 * py + 1 * pz < 0 ∧
      r * px + N.s1 * py + 1 * pz < 0 ∧ 0 < I * px + 1 * py + 1 * pz ∧ 0 < 1 * px + 1 * py + F4 * pz ∧
      0 < (-1) * px + (-(1 / N.b)) * py + 0 * pz ∧ 0 < 0 * px + (-(N.m / N.b)) * py + (-1) * pz := by
    have next : ∀ dy dz : ℝ, N.s0 * dy + dz < 0 → 0 < dy + F4 * dz →
        (M * wx + v * wy + 1 * wz < 0 ∨ v * dy + 1 * dz < 0) →
        ∃ px py pz : ℝ, M * px + v * py + 1 * pz < 0 ∧ 1 * px + u * py + G * pz < 0 ∧ N.H * px + N.s0 * py + 1 * pz < 0 ∧
          r * px + N.s1 * py + 1 * pz < 0 ∧ 0 < I * px + 1 * py + 1 * pz ∧ 0 < 1 * px + 1 * py + F4 * pz ∧
          0 < (-1) * px + (-(1 / N.b)) * py + 0 * pz ∧ 0 < 0 * px + (-(N.m / N.b)) * py + (-1) * pz := by
      intro dy dz h0 h4 h1
      have ev : ∀ {α β' : ℝ}, 0 < α ∨ (α = 0 ∧ 0 < β') → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < α + β' * ε := by
        rintro α β' (h | ⟨h, h'⟩)
        · exact small α β' h
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          rw [h, zero_add]; exact mul_pos h' hε
      have E1 := ev (α := -(M * wx + v * wy + 1 * wz)) (β' := -(v * dy + 1 * dz)) (by
        rcases h1 with h | h
        · exact .inl (by linarith)
        rcases V1w0.lt_or_eq with q | q
        · exact .inl (by linarith)
        · exact .inr ⟨by linarith, by linarith⟩)
      have E2 := ev (α := -(1 * wx + u * wy + G * wz)) (β' := -(u * dy + G * dz)) (.inl (by linarith))
      have E3 := ev (α := -(N.H * wx + N.s0 * wy + 1 * wz)) (β' := -(N.s0 * dy + 1 * dz)) (.inr ⟨by linarith, by linarith⟩)
      have E4 := ev (α := -(r * wx + N.s1 * wy + 1 * wz)) (β' := -(N.s1 * dy + 1 * dz)) (.inl (by linarith))
      have E5 := ev (α := I * wx + 1 * wy + 1 * wz) (β' := 1 * dy + 1 * dz) (.inl V4w)
      have E6 := ev (α := 1 * wx + 1 * wy + F4 * wz) (β' := 1 * dy + F4 * dz) (.inr ⟨by linarith, by linarith⟩)
      have E7 := ev (α := (-1) * wx + (-(1 / N.b)) * wy + 0 * wz) (β' := (-(1 / N.b)) * dy) (.inl V2w)
      have E8 := ev (α := 0 * wx + (-(N.m / N.b)) * wy + (-1) * wz) (β' := (-(N.m / N.b)) * dy - dz) (.inl U2w)
      obtain ⟨ε, c1, c2, c3, c4, c5, c6, c7, c8⟩ := (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and (E7.and E8))))))).exists
      exact ⟨wx, wy + dy * ε, wz + dz * ε, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
    refine next 1 (-1) (by linarith) (by linarith) ?_
    rcases βF.lt_or_eq with c | c
    · exact .inl (V1w ▸ mul_neg_of_pos_of_neg (sub_pos.2 c) V1A)
    · right
      have z : 1 - M * N.i + v * N.d - N.f = 0 := by
        have : N.b * (1 - M * N.i + v * N.d - N.f) = 0 := by linear_combination N.d * hv - hM
        exact (mul_eq_zero.1 this).resolve_left B0
      obtain ⟨γ, hγ⟩ : ∃ z : ℝ, z * (1 - F4 * N.s0) = v - N.s0 := ⟨_, div_mul_cancel₀ _ Fs.ne'⟩
      have F1 : 0 < 1 - F4 := by linarith
      have MH : M = (1 - γ * F4) * N.H + γ := by
        have hb : N.i - N.d + F4 * N.f = F4 := by rw [← hβ, ← c]
        have vv : v = (1 - γ * F4) * N.s0 + γ := by linear_combination (-1) * hγ
        refine mul_right_cancel₀ L.i0.ne' ?_
        linear_combination (-1) * z + N.d * vv - (1 - γ * F4) * L.e2 - γ * hb
      have : γ * (1 - F4) < 0 := by
        have h : (M * N.J + v * N.c + N.k - 1) = γ * (1 - F4) := by
          have vv : v = (1 - γ * F4) * N.s0 + γ := by linear_combination (-1) * hγ
          rw [MH, vv]
          linear_combination (1 - γ * F4) * L.e1 + γ * hF
        linarith
      have γ0 : γ < 0 := neg_of_mul_neg_left this F1.le
      have := mul_neg_of_neg_of_pos γ0 Fs
      linarith [F.s01]
  obtain ⟨px, py, pz, p1, p2, p3, p4, p5, p6, p7, p8⟩ := vex
  obtain ⟨s, s0, q1, q2, q3⟩ := wex
  -- numbering `2 1 0 4 3` with the apexes exchanged
  have hσ : Function.Injective (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) := by decide
  have e1 : ({0, 1, 5} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {1, 2, 6} ∧ ({1, 2, 5} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {0, 1, 6} ∧
      ({2, 3, 5} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {0, 4, 6} ∧ ({3, 4, 5} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {3, 4, 6} ∧
      ({0, 4, 5} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {2, 3, 6} := by decide
  have e2 : ({0, 1, 6} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {1, 2, 5} ∧ ({1, 2, 6} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {0, 1, 5} ∧
      ({2, 3, 6} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {0, 4, 5} ∧ ({3, 4, 6} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {3, 4, 5} ∧
      ({0, 4, 6} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {2, 3, 5} := by decide
  have P : ∀ {t : Finset (Fin 7)} {n : ℝ³} (t' : Finset (Fin 7)), IsOuterNormal x t n → t'.image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = t →
      IsOuterNormal (fun j => x (![2, 1, 0, 4, 3, 6, 5] j)) t' n := by
    intro t n t' h e i hi j
    have m : ![2, 1, 0, 4, 3, 6, 5] i ∈ t := e ▸ mem_image_of_mem _ hi
    refine ⟨fun hj => (h _ m _).1 (e ▸ mem_image_of_mem _ hj), fun hj => (h _ m _).2 fun c => hj ?_⟩
    rw [← e, hσ.mem_finset_image] at c
    exact c
  have c0 : x (![2, 1, 0, 4, 3, 6, 5] 0) = x 2 := rfl
  have c1 : x (![2, 1, 0, 4, 3, 6, 5] 1) = x 1 := rfl
  have c2 : x (![2, 1, 0, 4, 3, 6, 5] 2) = x 0 := rfl
  have c3 : x (![2, 1, 0, 4, 3, 6, 5] 3) = x 4 := rfl
  have c5 : x (![2, 1, 0, 4, 3, 6, 5] 5) = x 6 := rfl
  have c6 : x (![2, 1, 0, 4, 3, 6, 5] 6) = x 5 := rfl
  have o : 0 < det3 (x 6 - x 2) (x 5 - x 2) (x 1 - x 2) * det3 (x 6 - x 2) (x 5 - x 2) (x 0 - x 2) := by
    have s6 : x 6 - x 2 = view x (0 - 1 / N.a) (0 - -N.b / N.a) (1 - N.m / N.a) := by simpa [cp, ce, cg] using dx 6 2
    have s5 : x 5 - x 2 = view x (1 - 1 / N.a) (0 - -N.b / N.a) (0 - N.m / N.a) := by simpa [cp, ce, cg] using dx 5 2
    have s1 : x 1 - x 2 = view x (N.i - 1 / N.a) (-N.d - -N.b / N.a) (N.f - N.m / N.a) := by simpa [cp, ce, cg] using dx 1 2
    have s0 : x 0 - x 2 = view x (N.J - 1 / N.a) (N.c - -N.b / N.a) (N.k - N.m / N.a) := by simpa [cp, ce, cg] using dx 0 2
    have Δ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := TwoSeenApexFaces.det_ne R
    rw [s6, s5, s1, s0, det_view, det_view]
    have h1 : (0 - 1 / N.a) * ((0 - -N.b / N.a) * (N.f - N.m / N.a) - (0 - N.m / N.a) * (-N.d - -N.b / N.a)) -
        (0 - -N.b / N.a) * ((1 - 1 / N.a) * (N.f - N.m / N.a) - (0 - N.m / N.a) * (N.i - 1 / N.a)) +
        (1 - N.m / N.a) * ((1 - 1 / N.a) * (-N.d - -N.b / N.a) - (0 - -N.b / N.a) * (N.i - 1 / N.a)) =
        -(N.b * (N.f + N.i - 1) - N.d * (N.m - N.a + 1)) / N.a := by field_simp; ring
    have h2 : (0 - 1 / N.a) * ((0 - -N.b / N.a) * (N.k - N.m / N.a) - (0 - N.m / N.a) * (N.c - -N.b / N.a)) -
        (0 - -N.b / N.a) * ((1 - 1 / N.a) * (N.k - N.m / N.a) - (0 - N.m / N.a) * (N.J - 1 / N.a)) +
        (1 - N.m / N.a) * ((1 - 1 / N.a) * (N.c - -N.b / N.a) - (0 - -N.b / N.a) * (N.J - 1 / N.a)) =
        -(N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) / N.a := by field_simp; ring
    have p1 : 0 < N.b * (N.f + N.i - 1) - N.d * (N.m - N.a + 1) := by
      have h3 := mul_lt_mul_of_pos_left (show N.d < N.f + N.i - 1 by linarith) L.b0
      have h4 := mul_le_mul_of_nonneg_left (show N.m - N.a + 1 ≤ N.b by linarith [F.mb]) L.d0.le
      linarith
    have p2 : 0 < N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m) := by linarith
    rw [h1, h2]
    have : 0 < det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := mul_self_pos.2 Δ
    have q := mul_pos (mul_pos this (div_pos p1 L.a0)) (div_pos p2 L.a0)
    refine q.trans_eq ?_
    ring
  have s50 : x 5 - x 0 = view x (1 - N.J) (0 - N.c) (0 - N.k) := by simpa [cp, ce, cg] using dx 5 0
  have last1 : 0 < ⟪V 1, x 5 - x 0⟫ := by
    rw [s50]
    refine form_pos FV1 ?_
    have w := v_le_M L F X E1 M v hM hv LA
    rcases str with q | q
    · linarith [w.1]
    · linarith [w.2 q]
  have last2 : ⟪V 3, x 5 - x 0⟫ < 0 := by
    rw [s50]
    refine form_neg (g3 R) ?_
    linarith
  have m1 : ⟪V 1, view x px py pz⟫ < 0 := form_neg FV1 p1
  have m2 : ⟪U 1, view x px py pz⟫ < 0 := form_neg FU1 p2
  have m3 : ⟪V 0, view x px py pz⟫ < 0 := form_neg FV0 p3
  have m4 : ⟪U 0, view x px py pz⟫ < 0 := form_neg FU0 p4
  have m5 : 0 < ⟪V 4, view x px py pz⟫ := form_pos FV4 p5
  have m6 : 0 < ⟪U 4, view x px py pz⟫ := form_pos FU4 p6
  have m7 : 0 < ⟪V 2, view x px py pz⟫ := form_pos FV2 p7
  have m8 : 0 < ⟪U 2, view x px py pz⟫ := form_pos FU2 p8
  have nonneg : ∀ {nv : ℝ³} {Q : ℝ → ℝ → ℝ → ℝ}, Form x nv Q → ∀ {a b c : ℝ}, 0 ≤ Q a b c → 0 ≤ ⟪nv, view x a b c⟫ := by
    intro nv Q h a b c q
    obtain ⟨t, t0, h⟩ := h
    rw [h]; exact mul_nonneg t0.le q
  have w4 : 0 ≤ ⟪U 4, (x 0 - x 1) + s • (x 6 - x 1)⟫ := by rw [ew s]; exact nonneg FU4 q1
  have w2 : 0 ≤ ⟪V 2, (x 0 - x 1) + s • (x 6 - x 1)⟫ := by rw [ew s]; exact nonneg FV2 q2
  have w2' : 0 ≤ ⟪U 2, (x 0 - x 1) + s • (x 6 - x 1)⟫ := by rw [ew s]; exact nonneg FU2 q3
  have uU1 := uneg FV1 V1w0
  have uV0 := uneg FU1 U1w.le
  have uU2 := uneg FV0 (show N.H * wx + N.s0 * wy + 1 * wz ≤ 0 by linarith)
  have uU4 := upos FV2 V2w.le
  have uV4 := upos FU2 U2w.le
  refine Loc.of_comp hσ (bipyramidWithAViewAlongAnApexEdgeIsLocallyRupert _ ![V 1, V 0, V 4, V 3, V 2] ![U 1, U 0, U 4, U 3, U 2]
    (view x px py pz) n s
    (P _ R.b1 e1.1) (P _ R.b0 e1.2.1) (P _ R.b4 e1.2.2.1) (P _ R.b3 e1.2.2.2.1) (P _ R.b2 e1.2.2.2.2)
    (P _ R.a1 e2.1) (P _ R.a0 e2.2.1) (P _ R.a4 e2.2.2.1) (P _ R.a3 e2.2.2.2.1) (P _ R.a2 e2.2.2.2.2)
    ?_ m1 m2 m3 m4 m5 m6 m7 m8 n0 ?_ ?_ ?_ ?_ ?_ s0 ?_ ?_ ?_ ?_ ?_)
  · simpa only [c0, c1, c2, c5, c6] using o
  all_goals simp only [Matrix.cons_val]
  exacts [uU1, uV0, uU2, uU4, uV4, w4, w2, w2', last1, last2]

/-- `m > a`: an apex edge at a narrow vertex, in the numbering `1 2 3 4 0` with the apexes exchanged. -/
private theorem apexCore (R : N.Ring x U V) (L : N.Label) (A3 : N.b * (N.J + N.k - 1) ≤ N.c * (N.a - 1 - N.m))
    (W : N.d * (1 + N.m - N.a) ≤ N.b * (N.i + N.f - 1)) (ma : N.a < N.m) : Loc x := by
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

/-- `A₃ ≥ 0`, `m > a`. -/
private theorem apex (R : N.Ring x U V) (L : N.Label) (A3 : N.b * (N.J + N.k - 1) ≤ N.c * (N.a - 1 - N.m)) (ma : N.a < N.m) :
    Loc x := by
  have j0 : 0 < 1 - N.J := by linarith [L.J1]
  have i0 : 0 < 1 - N.i := by linarith [L.iJ, L.J1]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (1 - N.J) * r = N.k + N.c * N.s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  have r1 : 1 < r := by
    have : (1 - N.J) * 1 < (1 - N.J) * r := by linarith [L.R1]
    exact lt_of_mul_lt_mul_left this j0.le
  have y := y_gt L.b0 L.c0 L.k0 L.J1 r1 hr A3
  have fr : (1 - N.i) * r = N.f - N.d * N.s1 := by
    have h : (1 - N.J) * ((1 - N.i) * r - (N.f - N.d * N.s1)) = 0 := by linear_combination (1 - N.i) * hr + L.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  refine apexCore R L A3 ?_ ma
  have W : 1 + N.m - N.a ≤ N.b * N.s1 := by
    have := mul_le_mul_of_nonneg_left r1.le (show 0 ≤ 1 + N.m - N.a by linarith)
    linarith
  have h1 := mul_le_mul_of_nonneg_left W L.d0.le
  have h2 : 0 ≤ N.b * (1 - N.i) * (r - 1) := mul_nonneg (mul_nonneg L.b0.le i0.le) (by linarith)
  have e : N.b * (N.i + N.f - 1) = N.b * (1 - N.i) * (r - 1) + N.d * (N.b * N.s1) := by linear_combination (-N.b) * fr
  linarith

/-- `A₃ > 0`, `b > 1`, `m ≤ a`, `w (j + d) ≤ B f`: the short edge test. -/
private theorem shortB (R : N.Ring x U V) (L : N.Label) (F : Facts N) (K : 0 < N.K) (A3 : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m))
    (km : N.J * N.m < N.k) (b1 : 1 < N.b) (ma : N.m ≤ N.a)
    (test : (N.m - N.b * N.s1) * (1 - N.i + N.d) ≤ (N.a - 1) * N.f) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have j0 : 0 < 1 - N.i := by linarith [L.iJ, L.J1]
  have J1 : 0 < 1 - N.J := by linarith [L.J1]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (1 - N.i) * r = N.f - N.d * N.s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  have K' : N.d * (N.a - 1) < N.b * (1 - N.i) := by unfold Nums.K at K; linarith
  have A3' : N.b * (N.J + N.c + N.k - 1) < N.c * (N.a - 1 + N.b - N.m) := by linarith
  have cB : N.b * N.J < N.c * (N.a - 1) := by linarith [F.cm]
  have dJ : N.d * N.J < N.c * (1 - N.i) := by
    have h1 := mul_lt_mul_of_pos_left cB L.d0
    have h2 := mul_lt_mul_of_pos_left K' L.c0
    have h3 : N.b * (N.d * N.J) < N.b * (N.c * (1 - N.i)) := by linarith
    exact lt_of_mul_lt_mul_left h3 L.b0.le
  have fd : (1 - N.i) * (1 - N.c - N.k) < N.J * (N.f - N.d) := by
    have h1 : 0 ≤ (1 - N.s0) * (N.c * (1 - N.i) - N.d * N.J) :=
      mul_nonneg (by linarith [F.s01]) (by linarith)
    have h2 : 0 < N.J * (1 - N.H) := mul_pos J0 (by linarith [F.H0])
    have e : N.J * (N.f - N.d) - (1 - N.i) * (1 - N.c - N.k) =
        N.J * (1 - N.H) + (1 - N.s0) * (N.c * (1 - N.i) - N.d * N.J) := by
      linear_combination (1 - N.i) * L.e1 + N.J * L.e2
    linarith
  exact bipyramidWithAShortEdgeTestIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 r
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.d0 L.iJ L.J1 L.es L.s10 L.mb b1 F.Jc km
    K' hr A3' fd (Or.inl ma) (Or.inl test)

/-- `A₃ ≤ 0`, `LA > 0`, not both `u < 0` and `v < 0`: a side across a plane, in the numbering `2 1 0 4 3` with the apexes exchanged. -/
private theorem side (R : N.Ring x U V) (L : N.Label) (F : Facts N) (K : 0 < N.K) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (S0 : N.H + N.m ≤ N.b * N.s0) (A3 : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1))
    (E1 : (N.J + N.c - 1) * (N.f - 1) ≤ N.k * (N.i - N.d))
    (M v : ℝ) (hM : M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a)) (hv : v * N.b = M + N.m - N.a)
    (LA : 0 < N.J * M + N.k - (1 - N.c) * v)
    (nq : (1 - N.i) * N.m < N.f * (N.a - 1) → N.i * (N.a - N.m) ≤ 1 - N.f) : Loc x := by
  have K0 : 0 < N.b * (1 - N.i) - N.d * (N.a - 1) := K
  have D0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  obtain ⟨G, hG⟩ : ∃ z : ℝ, z * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) := ⟨_, div_mul_cancel₀ _ D0.ne'⟩
  obtain ⟨u, hu⟩ : ∃ z : ℝ, z * N.b = N.m * G + 1 - N.a := ⟨_, div_mul_cancel₀ _ L.b0.ne'⟩
  have G0 : 0 < G := by
    refine pos_of_mul_pos_left (b := N.b * N.f - N.d * N.m) ?_ D0.le
    rw [hG]; exact K0
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have bJc : 1 < N.b * N.J + N.c := by
    rcases le_or_gt N.b 1 with b1 | b1
    · exact one_lt_bJc_of L F X b1
    · have := mul_lt_mul_of_pos_right b1 J0
      linarith [F.Jc]
  have bkm : 0 < N.b * N.k + N.m * (N.c - 1) := by linarith [F.cm, F.mb]
  have U1 : 0 < N.J + u * (N.c - 1) + G * N.k := by
    have key : 0 < N.b * (N.J + N.k * G) + (N.m * G - (N.a - 1)) * (N.c - 1) := by
      have bJ : 0 < N.b * N.J := mul_pos L.b0 J0
      have bGk : 0 ≤ N.b * (N.k * G) := mul_nonneg L.b0.le (mul_nonneg L.k0.le G0.le)
      rcases le_or_gt N.c 1 with c1 | c1
      · have h1 : G * (N.m * (1 - N.c)) ≤ G * (N.b * N.k) := mul_le_mul_of_nonneg_left (by linarith) G0.le
        have h2 : 0 ≤ (N.a - 1) * (1 - N.c) := mul_nonneg (by linarith [F.a1]) (by linarith)
        linarith
      rcases le_or_gt (N.a - 1) (N.m * G) with u0 | u0
      · have := mul_nonneg (sub_nonneg.2 u0) (sub_nonneg.2 c1.le)
        linarith
      have um : (1 - N.i) * N.m < N.f * (N.a - 1) := by
        have h1 := mul_lt_mul_of_pos_right u0 D0
        have e : N.m * G * (N.b * N.f - N.d * N.m) = N.m * (N.b * (1 - N.i) - N.d * (N.a - 1)) := by
          linear_combination N.m * hG
        have : N.b * ((1 - N.i) * N.m) < N.b * (N.f * (N.a - 1)) := by linarith
        exact lt_of_mul_lt_mul_left this L.b0.le
      have := row_u L F S0 E1 c1 K0 (nq um) G hG u0
      linarith
    refine pos_of_mul_pos_right (a := N.b) ?_ L.b0.le
    have e : N.b * (N.J + u * (N.c - 1) + G * N.k) = N.b * (N.J + N.k * G) + (N.m * G - (N.a - 1)) * (N.c - 1) := by
      linear_combination (N.c - 1) * hu
    rw [e]; exact key
  have dx : ∀ p q : Fin 7, x p - x q = view x (cp N.a N.i N.J p - cp N.a N.i N.J q) (ce N.a N.b N.d N.c p - ce N.a N.b N.d N.c q)
      (cg N.a N.m N.f N.k p - cg N.a N.m N.f N.k q) := fun p q => diff R p q
  have s04 : x 0 - x 4 = view x N.J (N.c - 1) N.k := by simpa [cp, ce, cg] using dx 0 4
  have P1 : 0 < ⟪V 1, x 0 - x 4⟫ := by
    rw [s04]; exact form_pos (g1 R hM hv) (by linarith)
  have P2 : 0 < ⟪U 1, x 0 - x 4⟫ := by
    rw [s04]; exact form_pos (f1 R hG hu) (by linarith)
  have P3 : ⟪V 2, x 0 - x 4⟫ < 0 := by
    rw [s04]; refine form_neg (g2 R) ?_
    have e : (-1) * N.J + (-(1 / N.b)) * (N.c - 1) + 0 * N.k = -((N.b * N.J + N.c - 1) / N.b) := by
      have := L.b0.ne'
      field_simp; ring
    rw [e]; exact neg_neg_of_pos (div_pos (by linarith) L.b0)
  have P4 : ⟪U 2, x 0 - x 4⟫ < 0 := by
    rw [s04]; refine form_neg (f2 R) ?_
    have e : 0 * N.J + (-(N.m / N.b)) * (N.c - 1) + (-1) * N.k = -((N.b * N.k + N.m * (N.c - 1)) / N.b) := by
      have := L.b0.ne'
      field_simp; ring
    rw [e]; exact neg_neg_of_pos (div_pos bkm L.b0)
  have hσ : Function.Injective (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) := by decide
  have o : det3 (x 6 - x 2) (x 5 - x 2) (x 0 - x 2) * det3 (x 6 - x 2) (x 5 - x 2) (x 4 - x 2) ≤ 0 := by
    have s6 : x 6 - x 2 = view x (0 - 1 / N.a) (0 - -N.b / N.a) (1 - N.m / N.a) := by simpa [cp, ce, cg] using dx 6 2
    have s5 : x 5 - x 2 = view x (1 - 1 / N.a) (0 - -N.b / N.a) (0 - N.m / N.a) := by simpa [cp, ce, cg] using dx 5 2
    have s4 : x 4 - x 2 = view x (0 - 1 / N.a) (1 - -N.b / N.a) (0 - N.m / N.a) := by simpa [cp, ce, cg] using dx 4 2
    have s0 : x 0 - x 2 = view x (N.J - 1 / N.a) (N.c - -N.b / N.a) (N.k - N.m / N.a) := by simpa [cp, ce, cg] using dx 0 2
    rw [s6, s5, s4, s0, det_view, det_view]
    have a0 : N.a ≠ 0 := L.a0.ne'
    have h1 : (0 - 1 / N.a) * ((0 - -N.b / N.a) * (N.k - N.m / N.a) - (0 - N.m / N.a) * (N.c - -N.b / N.a)) -
        (0 - -N.b / N.a) * ((1 - 1 / N.a) * (N.k - N.m / N.a) - (0 - N.m / N.a) * (N.J - 1 / N.a)) +
        (1 - N.m / N.a) * ((1 - 1 / N.a) * (N.c - -N.b / N.a) - (0 - -N.b / N.a) * (N.J - 1 / N.a)) =
        -((N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) / N.a) := by field_simp; ring
    have h2 : (0 - 1 / N.a) * ((0 - -N.b / N.a) * (0 - N.m / N.a) - (0 - N.m / N.a) * (1 - -N.b / N.a)) -
        (0 - -N.b / N.a) * ((1 - 1 / N.a) * (0 - N.m / N.a) - (0 - N.m / N.a) * (0 - 1 / N.a)) +
        (1 - N.m / N.a) * ((1 - 1 / N.a) * (1 - -N.b / N.a) - (0 - -N.b / N.a) * (0 - 1 / N.a)) =
        (N.b + N.a - 1 - N.m) / N.a := by field_simp; ring
    rw [h1, h2]
    have p1 : 0 ≤ (N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) / N.a := div_nonneg (by linarith) L.a0.le
    have p2 : 0 ≤ (N.b + N.a - 1 - N.m) / N.a := div_nonneg (by linarith [F.mb, F.a1]) L.a0.le
    have q := mul_nonneg (mul_self_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3))) (mul_nonneg p1 p2)
    linarith
  have e1 : ({0, 1, 5} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {1, 2, 6} ∧ ({1, 2, 5} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {0, 1, 6} ∧
      ({2, 3, 5} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {0, 4, 6} ∧ ({3, 4, 5} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {3, 4, 6} ∧
      ({0, 4, 5} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {2, 3, 6} := by decide
  have e2 : ({0, 1, 6} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {1, 2, 5} ∧ ({1, 2, 6} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {0, 1, 5} ∧
      ({2, 3, 6} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {0, 4, 5} ∧ ({3, 4, 6} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {3, 4, 5} ∧
      ({0, 4, 6} : Finset (Fin 7)).image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = {2, 3, 5} := by decide
  have P : ∀ {t : Finset (Fin 7)} {n : ℝ³} (t' : Finset (Fin 7)), IsOuterNormal x t n → t'.image (![2, 1, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) = t →
      IsOuterNormal (fun j => x (![2, 1, 0, 4, 3, 6, 5] j)) t' n := by
    intro t n t' h e i hi j
    have m : ![2, 1, 0, 4, 3, 6, 5] i ∈ t := e ▸ mem_image_of_mem _ hi
    refine ⟨fun hj => (h _ m _).1 (e ▸ mem_image_of_mem _ hj), fun hj => (h _ m _).2 fun c => hj ?_⟩
    rw [← e, hσ.mem_finset_image] at c
    exact c
  refine Loc.of_comp hσ (bipyramidWithASideAcrossAPlaneIsLocallyRupert _ ![V 1, V 0, V 4, V 3, V 2] ![U 1, U 0, U 4, U 3, U 2]
    (P _ R.b1 e1.1) (P _ R.b0 e1.2.1) (P _ R.b4 e1.2.2.1) (P _ R.b3 e1.2.2.2.1) (P _ R.b2 e1.2.2.2.2)
    (P _ R.a1 e2.1) (P _ R.a0 e2.2.1) (P _ R.a4 e2.2.2.1) (P _ R.a3 e2.2.2.2.1) (P _ R.a2 e2.2.2.2.2)
    P1 P2 P3 P4 o)

/-- `A₃ = 0`, `m ≤ a`, `b > 1`, not both `u < 0` and `v < 0`: one label and a shape bound (`u = 0`) or three views that cancel. -/
private theorem flat (R : N.Ring x U V) (L : N.Label) (F : Facts N) (K : 0 < N.K) (S0 : N.H + N.m ≤ N.b * N.s0)
    (A3 : N.c * (N.a - 1 - N.m) = N.b * (N.J + N.k - 1)) (ma : N.m ≤ N.a) (b1 : 1 < N.b) (e : 1 + N.d < N.i + N.f)
    (E1 : (N.J + N.c - 1) * (N.f - 1) ≤ N.k * (N.i - N.d)) (um : N.f * (N.a - 1) ≤ (1 - N.i) * N.m) : Loc x := by
  have J1 : 0 < 1 - N.J := by linarith [L.J1]
  have K0 : N.d * (N.a - 1) < N.b * (1 - N.i) := by unfold Nums.K at K; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (1 - N.J) * r = N.k + N.c * N.s1 := ⟨_, mul_div_cancel₀ _ J1.ne'⟩
  have r1 : 1 < r := by
    have : (1 - N.J) * 1 < (1 - N.J) * r := by linarith [L.R1]
    exact lt_of_mul_lt_mul_left this J1.le
  have y := y_gt L.b0 L.c0 L.k0 L.J1 r1 hr A3.ge
  have w : N.m - N.b * N.s1 < N.a - 1 := by
    rcases le_or_gt 0 (1 + N.m - N.a) with h0 | h0
    · have := mul_le_mul_of_nonneg_left r1.le h0
      linarith
    · have := mul_pos L.b0 L.s10
      linarith
  have id : 0 ≤ N.i - N.d := by
    have h1 : 0 ≤ (N.J + N.c - 1) * (N.f - 1) := mul_nonneg (by linarith [F.Jc]) (by linarith [F.f1])
    exact nonneg_of_mul_nonneg_right (show 0 ≤ N.k * (N.i - N.d) by linarith) L.k0
  rcases um.eq_or_lt with q | q
  · intro A
    refine bipyramidWithOneLabelAndAShapeBoundIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1
      R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.es L.s10 L.mb K0
      (by linarith) ?_ (Or.inr F.f1) (by linarith) (by linarith) ?_ ?_ A
    · have := mul_le_mul_of_nonneg_left (show N.m - N.a + 1 ≤ 1 by linarith) L.i0.le
      linarith [F.f1]
    · have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ N.a + N.b - 1 by linarith [F.a1]) (show 1 - N.f ≤ 0 by linarith [F.f1])
      linarith [mul_nonneg L.m0.le id]
    · have z : (1 - N.i) * N.m - (N.a - 1) * N.f = 0 := by linarith
      rw [z, zero_mul]
      exact mul_pos (mul_pos L.s10 (by linarith)) (by linarith)
  · have im : N.i * N.m ≤ N.f := by
      have h1 := mul_le_mul_of_nonneg_left (show N.m - 1 ≤ N.a - 1 by linarith) L.f0.le
      have h2 : N.m * (N.f - (1 - N.i)) < N.f * 1 := by linarith
      have h3 := mul_le_mul_of_nonneg_left (show N.i ≤ N.f - (1 - N.i) by linarith [F.f1]) L.m0.le
      linarith
    have δ : N.J + N.k + N.c * ((N.m - N.a + 1) / N.b) - 1 ≤ 0 := by
      have b0 := L.b0.ne'
      have : N.J + N.k + N.c * ((N.m - N.a + 1) / N.b) - 1 = 0 := by
        field_simp
        linear_combination (-1) * A3
      exact this.le
    intro A
    exact MinimalityExtra.ThreeViews.isLocallyRupert_of_cancel (R.map A)
      ⟨⟨L.e1, L.e2, L.es, L.s10, L.mb, L.v1, K⟩, F.a1, by linarith, im, w, by linarith, F.Jc, L.s01, F.s01, by linarith [F.H0]⟩
      b1 (by linarith) (Or.inl δ)

/-- **`A₃ ≤ 0`, `E₁ ≤ 0`**, up to `tie`: `A₃ < 0`, `E₁ = 0 = LA`. -/
private theorem low (R : N.Ring x U V) (L : N.Label) (F : Facts N) (K : 0 < N.K) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (S0 : N.H + N.m ≤ N.b * N.s0) (A3 : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1))
    (E1 : (N.J + N.c - 1) * (N.f - 1) ≤ N.k * (N.i - N.d)) (e : 1 + N.d < N.i + N.f)
    (flatb : N.c * (N.a - 1 - N.m) = N.b * (N.J + N.k - 1) → 1 < N.b)
    (tie : N.c * (N.a - 1 - N.m) < N.b * (N.J + N.k - 1) → (N.J + N.c - 1) * (N.f - 1) = N.k * (N.i - N.d) →
      ∀ M v : ℝ, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) → v * N.b = M + N.m - N.a →
        N.J * M + N.k = (1 - N.c) * v → Loc x) : Loc x := by
  by_cases Q : (1 - N.i) * N.m < N.f * (N.a - 1) ∧ 1 - N.f < N.i * (N.a - N.m)
  · exact J_ringEdge R L e.le Q.1 Q.2
  have nq : (1 - N.i) * N.m < N.f * (N.a - 1) → N.i * (N.a - N.m) ≤ 1 - N.f := fun q => not_lt.1 fun p => Q ⟨q, p⟩
  rcases A3.eq_or_lt with A3e | A3l
  · rcases le_or_gt N.m N.a with ma | ma
    swap
    · exact apex R L A3e.ge ma
    refine flat R L F K S0 A3e ma (flatb A3e) e E1 (not_lt.1 fun q => ?_)
    have h1 := nq q
    have h2 := mul_nonneg L.i0.le (sub_nonneg.2 ma)
    linarith [F.f1]
  have ib : N.i * N.b - N.d ≠ 0 := (sub_pos.2 L.di).ne'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := ⟨_, div_mul_cancel₀ _ ib⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v * N.b = M + N.m - N.a := ⟨_, div_mul_cancel₀ _ L.b0.ne'⟩
  rcases lt_or_ge 0 (N.J * M + N.k - (1 - N.c) * v) with LA | LA
  · exact side R L F K X S0 A3 E1 M v hM hv LA nq
  have E1' : (N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d) ≤ 0 := by linarith
  by_cases str : N.J * M + N.k - (1 - N.c) * v < 0 ∨ (N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d) < 0
  · exact alongEdge R L F e X S0 A3l M v hM hv LA E1' str
  rw [not_or, not_lt, not_lt] at str
  exact tie A3l (by linarith [str.2]) M v hM hv (by linarith [str.1])

/-- **`X4, Y4 < 0`, `S₀ ≤ 0`, `K > 0`**, up to `tie` and `last`. -/
theorem J_bothHiddenLast (R : N.Ring x U V) (L : N.Label) (c4 : Center x 4) (K : 0 < N.K)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (S0 : N.H + N.m ≤ N.b * N.s0)
    (tie : N.c * (N.a - 1 - N.m) < N.b * (N.J + N.k - 1) → (N.J + N.c - 1) * (N.f - 1) = N.k * (N.i - N.d) →
      ∀ M v : ℝ, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) → v * N.b = M + N.m - N.a →
        N.J * M + N.k = (1 - N.c) * v → Loc x)
    (last : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) → N.J * N.m < N.k → N.i + N.f < 1 + N.d → 1 < N.b → N.J + N.k < 1 →
      N.m ≤ N.a → (N.a - 1) * N.f < (N.m - N.b * N.s1) * (1 - N.i + N.d) → Loc x) : Loc x := by
  by_contra h
  have F := facts R L h c4 K S0
  refine h (BothHiddenLow.J_bothHiddenLow R L c4 K X Y S0 (fun A3 E1 e q => ?_) (fun A3 km e b1 => ?_))
  · exact low R L F K X S0 A3 E1 e (fun z => (q z).2) tie
  by_contra g
  have s := (noTwo R L g).twoViews A3.le
  rcases le_or_gt N.m N.a with ma | ma
  swap
  · exact g (apex R L A3.le ma)
  rcases le_or_gt ((N.m - N.b * N.s1) * (1 - N.i + N.d)) ((N.a - 1) * N.f) with t | t
  · exact g (shortB R L F K A3 km b1 ma t)
  · exact g (last A3 km e b1 s ma t)

end BothHiddenSingle

end MinimalityExtra.PentagonalBipyramid
