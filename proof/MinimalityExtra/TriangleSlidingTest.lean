module

public import MinimalityExtra.SlidingSides

@[expose] public section

/-!
# Task 45: Quadratic two-sliding-sides test on a triangle arc

Formalizes the exact `Q(s, X)` reduction from
`7f/review-final/REPORT.md#a-quadratic-test-on-the-triangle`:

On a strict reduced rim `r : ZMod k → ℝ³` with viewing direction `u`, edge-on
face normal `N ≠ 0` (`⟪N, u⟫ = 0`), two sliding sides `AB` (`k = B - A`,
`⟪N, k⟫ ≠ 0`) and `DE` (`l = E - D`, `⟪N, l⟫ = 0`), and `w = cross N l`
(`⟪w, u⟫ ≠ 0`), define for any directed side `s` and endpoint `X`:
```
H(X)   = ⟪k, k⟫ * ⟪u, X - A⟫ - ⟪u, k⟫ * ⟪k, X - A⟫
Q(s,X) = ⟪s, N⟫ * ⟪u, l⟫ * H(X) + det3 k s u * ⟪u, k⟫ * ⟪w, X - D⟫
```

## Main results
1. `det3_edge_on_eq`: `⟪N, N⟫ * det3 s l u = ⟪s, N⟫ * ⟪u, cross N l⟫`
   whenever `⟪N, u⟫ = 0` and `⟪N, l⟫ = 0`.
2. `height_edge_on_eq`: `⟪N, N⟫ * heightAboveSide D E u X = ⟪u, cross N l⟫ * ⟪cross N l, X - D⟫`
   whenever `l = E - D`, `⟪N, u⟫ = 0`, and `⟪N, l⟫ = 0`.
3. `sliding_det3_eq_Q`: For the sliding motion `(ω, τ)` of `SlidingSides.exists_sliding`,
   `⟪k, N⟫ * det3 s (cross ω X + τ) u = -Qfun k l N u A D s X`.
4. `triangle_sliding_exists_motion`: If all non-sliding side endpoints share
   the same strict sign of `Qfun` (`0 < σ * Qfun ...` for some `σ ≠ 0`),
   directly applies `SlidingSides.exists_motion` to produce a strictly inward
   rigid motion `(ω, τ)` on every endpoint of every side of the reduced rim!
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.SlidingSides

namespace MinimalityExtra.TriangleSlidingTest

/-- Helper tactic for polynomial 3D vector identities. -/
local macro "vring" : tactic => `(tactic| (
  simp only [heightAboveSide, det3, cross, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  ring))

/-- Height functional `H(X) = |k|² (u · (X - A)) - (u · k) (k · (X - A))`. -/
noncomputable def Hfun (k u A X : ℝ³) : ℝ :=
  ⟪k, k⟫ * ⟪u, X - A⟫ - ⟪u, k⟫ * ⟪k, X - A⟫

/-- The quadratic test functional
`Q(s, X) = (s · N)(u · l) H(X) + det3(k, s, u)(u · k) ((N × l) · (X - D))`. -/
noncomputable def Qfun (k l N u A D s X : ℝ³) : ℝ :=
  ⟪s, N⟫ * ⟪u, l⟫ * Hfun k u A X +
    det3 k s u * ⟪u, k⟫ * ⟪cross N l, X - D⟫

/-- **Exact determinant identity for an edge-on face normal:**
If `⟪N, u⟫ = 0` and `⟪N, l⟫ = 0`, then
`⟪N, N⟫ * det3 s l u = ⟪s, N⟫ * ⟪u, cross N l⟫`. -/
theorem det3_edge_on_eq {N l u s : ℝ³}
    (hNu : ⟪N, u⟫ = 0) (hNl : ⟪N, l⟫ = 0) :
    ⟪N, N⟫ * det3 s l u = ⟪s, N⟫ * ⟪u, cross N l⟫ := by
  have hpara : ⟪N, N⟫ • cross l u = ⟪N, cross l u⟫ • N := by
    have h1 : cross N (cross l u) = ⟪N, u⟫ • l - ⟪N, l⟫ • u := by
      ext i; fin_cases i <;> vring
    rw [hNu, hNl, zero_smul, zero_smul, sub_zero] at h1
    have h2 : cross N (cross N (cross l u)) =
        ⟪N, cross l u⟫ • N - ⟪N, N⟫ • cross l u := by
      ext i; fin_cases i <;> vring
    rw [h1, show cross N 0 = 0 from by ext i; fin_cases i <;> simp [cross]] at h2
    exact (sub_eq_zero.mp h2.symm).symm
  have hdet_eq : det3 s l u = ⟪s, cross l u⟫ := by vring
  have hcyc : ⟪N, cross l u⟫ = ⟪u, cross N l⟫ := by vring
  rw [hdet_eq, ← real_inner_smul_right, hpara, real_inner_smul_right, hcyc]
  ring

/-- **Exact height identity along an edge-on sliding side:**
If `l = E - D`, `⟪N, u⟫ = 0`, and `⟪N, l⟫ = 0`, then
`⟪N, N⟫ * heightAboveSide D E u X = ⟪u, cross N l⟫ * ⟪cross N l, X - D⟫`. -/
theorem height_edge_on_eq {N D E u X : ℝ³}
    (hNu : ⟪N, u⟫ = 0) (hNl : ⟪N, E - D⟫ = 0) :
    ⟪N, N⟫ * heightAboveSide D E u X =
      ⟪u, cross N (E - D)⟫ * ⟪cross N (E - D), X - D⟫ := by
  set l := E - D with hl
  set v := X - D with hv
  have hht : heightAboveSide D E u X = ⟪u, v⟫ * ⟪l, l⟫ - ⟪u, l⟫ * ⟪l, v⟫ := by
    rw [hl, hv]; vring
  have hkey : ⟪N, N⟫ * (⟪u, v⟫ * ⟪l, l⟫ - ⟪u, l⟫ * ⟪l, v⟫) -
      ⟪u, cross N l⟫ * ⟪cross N l, v⟫ =
      (⟪N, v⟫ * ⟪l, l⟫ - ⟪l, v⟫ * ⟪N, l⟫) * ⟪N, u⟫ +
      (⟪N, l⟫ * ⟪u, v⟫ - ⟪N, v⟫ * ⟪u, l⟫) * ⟪N, l⟫ := by
    vring
  rw [hht]
  linear_combination hkey +
    (⟪N, v⟫ * ⟪l, l⟫ - ⟪l, v⟫ * ⟪N, l⟫) * hNu +
    (⟪N, l⟫ * ⟪u, v⟫ - ⟪N, v⟫ * ⟪u, l⟫) * hNl

/-- **Exact `Q(s, X)` identity (Task 45, `review-final/REPORT.md`):**
For the sliding motion `(ω, τ)` of `SlidingSides.exists_sliding` on `AB` and
`DE`, with `k = B - A`, `l = E - D`, `N ≠ 0`, `⟪N, u⟫ = 0`, `⟪N, l⟫ = 0`,
and `⟪u, cross N l⟫ ≠ 0`:
`⟪k, N⟫ * det3 s (cross ω X + τ) u = -Qfun k l N u A D s X`. -/
theorem sliding_det3_eq_Q {A B D E N u s X ω τ : ℝ³}
    (hN_ne : N ≠ 0) (hNu : ⟪N, u⟫ = 0) (hNl : ⟪N, E - D⟫ = 0)
    (huw : ⟪u, cross N (E - D)⟫ ≠ 0)
    (hM : det3 (B - A) (cross ω X + τ) u = -(⟪u, E - D⟫ * heightAboveSide A B u X) ∧
          det3 (E - D) (cross ω X + τ) u = -(⟪u, B - A⟫ * heightAboveSide D E u X)) :
    ⟪B - A, N⟫ * det3 s (cross ω X + τ) u = -Qfun (B - A) (E - D) N u A D s X := by
  set k := B - A
  set l := E - D
  set w := cross N l
  have hNN : 0 < ⟪N, N⟫ := real_inner_self_pos.mpr hN_ne
  have hplucker : det3 k l u * det3 s (cross ω X + τ) u =
      det3 s l u * det3 k (cross ω X + τ) u -
      det3 s k u * det3 l (cross ω X + τ) u := by vring
  have hkl : ⟪N, N⟫ * det3 k l u = ⟪k, N⟫ * ⟪u, w⟫ := det3_edge_on_eq hNu hNl
  have hsl : ⟪N, N⟫ * det3 s l u = ⟪s, N⟫ * ⟪u, w⟫ := det3_edge_on_eq hNu hNl
  have hht_k : heightAboveSide A B u X = Hfun k u A X := by
    rw [show k = B - A from rfl]; unfold Hfun; vring
  have hht_l : ⟪N, N⟫ * heightAboveSide D E u X = ⟪u, w⟫ * ⟪w, X - D⟫ :=
    height_edge_on_eq hNu hNl
  have hanti : det3 s k u = -det3 k s u := by vring
  have hmul : (⟪N, N⟫ * ⟪u, w⟫) * (⟪k, N⟫ * det3 s (cross ω X + τ) u) =
      (⟪N, N⟫ * ⟪u, w⟫) * (-Qfun k l N u A D s X) := by
    unfold Qfun
    have hstep : ⟪N, N⟫ * (det3 k l u * det3 s (cross ω X + τ) u) =
        (⟪N, N⟫ * det3 s l u) * det3 k (cross ω X + τ) u +
        det3 k s u * (⟪N, N⟫ * det3 l (cross ω X + τ) u) := by
      rw [hplucker, hanti]; ring
    calc (⟪N, N⟫ * ⟪u, w⟫) * (⟪k, N⟫ * det3 s (cross ω X + τ) u)
        = ⟪N, N⟫ * ((⟪k, N⟫ * ⟪u, w⟫) * det3 s (cross ω X + τ) u) := by ring
      _ = ⟪N, N⟫ * ((⟪N, N⟫ * det3 k l u) * det3 s (cross ω X + τ) u) := by rw [← hkl]
      _ = ⟪N, N⟫ * (⟪N, N⟫ * (det3 k l u * det3 s (cross ω X + τ) u)) := by ring
      _ = ⟪N, N⟫ * ((⟪N, N⟫ * det3 s l u) * det3 k (cross ω X + τ) u +
            det3 k s u * (⟪N, N⟫ * det3 l (cross ω X + τ) u)) := by rw [hstep]
      _ = ⟪N, N⟫ * ((⟪s, N⟫ * ⟪u, w⟫) * (-(⟪u, l⟫ * Hfun k u A X)) +
            det3 k s u * (-(⟪u, k⟫ * (⟪N, N⟫ * heightAboveSide D E u X)))) := by
          rw [hsl, hM.1, hM.2, hht_k]; ring
      _ = ⟪N, N⟫ * ((⟪s, N⟫ * ⟪u, w⟫) * (-(⟪u, l⟫ * Hfun k u A X)) +
            det3 k s u * (-(⟪u, k⟫ * (⟪u, w⟫ * ⟪w, X - D⟫)))) := by
          rw [hht_l]
      _ = (⟪N, N⟫ * ⟪u, w⟫) * (-(⟪s, N⟫ * ⟪u, l⟫ * Hfun k u A X +
            det3 k s u * ⟪u, k⟫ * ⟪w, X - D⟫)) := by ring
  exact mul_left_cancel₀ (mul_ne_zero hNN.ne' huw) hmul

/-- **Task 45 opening theorem (strict common sign of `Q` yields a strict motion):**
If `⟪N, u⟫ = 0`, `⟪N, E - D⟫ = 0`, `⟪B - A, N⟫ ≠ 0`, `⟪u, cross N (E - D)⟫ ≠ 0`,
and every non-sliding side `m` satisfies `0 < σ * Qfun ...` at both endpoints
(for a fixed nonzero sign `σ ∈ {+1, -1}`), then `exists_sliding` + small
translation produces a strictly inward motion `(ω, τ)` at **both endpoints of
every side**! -/
theorem triangle_sliding_exists_motion {k : ℕ} [NeZero k]
    {r : ZMod k → ℝ³} {N u : ℝ³} {i j : ZMod k} {σ : ℝ}
    (hN_ne : N ≠ 0) (hNu : ⟪N, u⟫ = 0)
    (hNl : ⟪N, r (j + 1) - r j⟫ = 0)
    (hkN : ⟪r (i + 1) - r i, N⟫ ≠ 0)
    (huw : ⟪u, cross N (r (j + 1) - r j)⟫ ≠ 0)
    (hQ : ∀ m : ZMod k, m ≠ i → m ≠ j →
      0 < σ * Qfun (r (i + 1) - r i) (r (j + 1) - r j) N u (r i) (r j)
            (r (m + 1) - r m) (r m) ∧
      0 < σ * Qfun (r (i + 1) - r i) (r (j + 1) - r j) N u (r i) (r j)
            (r (m + 1) - r m) (r (m + 1))) :
    ∃ ω τ : ℝ³, ∀ m : ZMod k,
      0 < det3 (r (m + 1) - r m) (cross ω (r m) + τ) u ∧
      0 < det3 (r (m + 1) - r m) (cross ω (r (m + 1)) + τ) u := by
  have hK : det3 (r (i + 1) - r i) (r (j + 1) - r j) u ≠ 0 := by
    intro h0
    have hkl := det3_edge_on_eq (s := r (i + 1) - r i) hNu hNl
    rw [h0, mul_zero] at hkl
    exact mul_ne_zero hkN huw hkl.symm
  let τsgn := -σ / ⟪r (i + 1) - r i, N⟫
  obtain ⟨ω, τ, hM⟩ := exists_sliding (r i) (r (i + 1)) (r j) (r (j + 1)) u hK
  have hpos_of_Q : ∀ m : ZMod k, m ≠ i → m ≠ j →
      ∀ X : ℝ³,
      0 < σ * Qfun (r (i + 1) - r i) (r (j + 1) - r j) N u (r i) (r j)
            (r (m + 1) - r m) X →
      0 < τsgn * det3 (r (m + 1) - r m) (cross ω X + τ) u := by
    intro m _ _ X hq
    have hrel := sliding_det3_eq_Q (s := r (m + 1) - r m) hN_ne hNu hNl huw (hM X)
    have hmul_eq : τsgn * det3 (r (m + 1) - r m) (cross ω X + τ) u =
        (σ * Qfun (r (i + 1) - r i) (r (j + 1) - r j) N u (r i) (r j)
          (r (m + 1) - r m) X) / (⟪r (i + 1) - r i, N⟫ ^ 2) := by
      dsimp [τsgn]
      field_simp [hkN]
      rw [show -(σ * ⟪r (i + 1) - r i, N⟫ * det3 (r (m + 1) - r m) (cross ω X + τ) u) =
              -σ * (⟪r (i + 1) - r i, N⟫ * det3 (r (m + 1) - r m) (cross ω X + τ) u) by ring, hrel]
      ring
    rw [hmul_eq]
    exact div_pos hq (sq_pos_of_ne_zero hkN)
  have hplucker : ∀ s X : ℝ³,
      det3 (r (i + 1) - r i) (r (j + 1) - r j) u * det3 s (cross ω X + τ) u =
      -slidingVelocity (r i) (r (i + 1)) (r j) (r (j + 1)) u s X := by
    intro s X
    have hpl : det3 (r (i + 1) - r i) (r (j + 1) - r j) u * det3 s (cross ω X + τ) u =
        det3 s (r (j + 1) - r j) u * det3 (r (i + 1) - r i) (cross ω X + τ) u -
        det3 s (r (i + 1) - r i) u * det3 (r (j + 1) - r j) (cross ω X + τ) u := by vring
    have hanti : det3 (r (i + 1) - r i) s u = -det3 s (r (i + 1) - r i) u := by vring
    rw [hpl, (hM X).1, (hM X).2, slidingVelocity, hanti]
    ring
  refine exists_motion (i := i) (j := j)
    (σ := -τsgn / det3 (r (i + 1) - r i) (r (j + 1) - r j) u) ?_
  refine ⟨hK, fun m hmi hmj => ?_⟩
  have hconv : ∀ X : ℝ³,
      (-τsgn / det3 (r (i + 1) - r i) (r (j + 1) - r j) u) *
        slidingVelocity (r i) (r (i + 1)) (r j) (r (j + 1)) u (r (m + 1) - r m) X =
      τsgn * det3 (r (m + 1) - r m) (cross ω X + τ) u := by
    intro X
    have hp := hplucker (r (m + 1) - r m) X
    have : slidingVelocity (r i) (r (i + 1)) (r j) (r (j + 1)) u (r (m + 1) - r m) X =
        -(det3 (r (i + 1) - r i) (r (j + 1) - r j) u *
          det3 (r (m + 1) - r m) (cross ω X + τ) u) := by linarith
    rw [this]; field_simp [hK]
  rw [hconv (r m), hconv (r (m + 1))]
  exact ⟨hpos_of_Q m hmi hmj (r m) (hQ m hmi hmj).1,
         hpos_of_Q m hmi hmj (r (m + 1)) (hQ m hmi hmj).2⟩

end MinimalityExtra.TriangleSlidingTest
