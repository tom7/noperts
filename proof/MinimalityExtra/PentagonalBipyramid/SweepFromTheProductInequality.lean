module

public import MinimalityExtra.PentagonalBipyramid.PentagonShadowAndStoppedWall
public import MinimalityExtra.PentagonalBipyramid.ProductInequality
public import MinimalityExtra.BipyramidWithTwoHeightTestsAtAShortEdge
public import MinimalityExtra.TwoViewsOnALine

/-!
# The product inequality is enough

With the letters of `HasBipyramidNumbers`, `H = v.H`, `s = s0`, `x = b s0 - m`, and `A` as in `ProductInequality`.

- `isLocallyRupert_of_claim`: if the product inequality holds at `a = A`, the solid is locally Rupert. For `a ≤ A` this is the height test at a short edge
  (and at `m < a` the short edge test), for `a > A` the sweep through a face, both in the numbering `B A E D C Q P`.
- `isLocallyRupert_of_far`: the test with two views on a line: `b ≥ 1 + m` and `b i (1 - H) ≥ d (1 - x)`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open ProductBound (Letters)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-- The eight letters of a bipyramid. -/
def letters (N : Nums) : Letters := ⟨N.J, N.i, N.H, N.s0, N.c, N.d, N.m, N.b * N.s0 - N.m⟩

theorem letters_b (s : N.s0 ≠ 0) : (letters N).b = N.b := by
  have e : N.m + (N.b * N.s0 - N.m) = N.b * N.s0 := by ring
  change (N.m + (N.b * N.s0 - N.m)) / N.s0 = N.b
  rw [e, mul_div_cancel_right₀ _ s]

theorem letters_k (e1 : N.J * N.H + N.c * N.s0 + N.k = 1) : (letters N).k = N.k := by
  change 1 - N.J * N.H - N.c * N.s0 = N.k; linarith

theorem letters_f (e2 : N.i * N.H - N.d * N.s0 + N.f = 1) : (letters N).f = N.f := by
  change 1 - N.i * N.H + N.d * N.s0 = N.f; linarith

theorem letters_base (L : N.Label) (s01 : N.s0 < 1) (H0 : 0 < N.H) (H1 : N.H < 1) (r : N.m < N.b * N.s0) : (letters N).Base := by
  refine ⟨L.J0, L.i0, H0, L.s10.trans L.s01, L.c0, L.d0, L.m0, sub_pos.2 r, L.iJ, L.J1, H1, s01, ?_, ?_⟩
  · rw [letters_k L.e1]; exact L.k0
  · rw [letters_f L.e2]; exact L.f0

/-- **The product inequality is enough.** -/
theorem isLocallyRupert_of_claim (R : N.Ring x U V) (L : N.Label) (am : N.m ≤ N.a) (ck : N.c + N.k < 1)
    (K : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0) (sum : N.i + N.f < 1 + N.d) (n : N.b * (1 - N.f) ≤ N.d * (N.a - N.m))
    (tie : N.m = N.a → 1 ≤ N.f) (r : N.m < N.b * N.s0) (S0 : N.b * N.s0 < N.H + N.m) (fim : N.f < N.i * N.m)
    (La : 0 ≤ (letters N).La) (W1 : N.b * (1 - N.k) * (N.H + N.m - N.b * N.s0) ≤ N.c * N.m * N.H)
    (C : (letters N).Claim (letters N).A) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have d0 := L.d0
  have c0 := L.c0
  have k0 := L.k0
  have J0 := L.J0
  have H0 := apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck
  have H1 := L.H1
  have s01 := s0_lt_one_of_faces R L
  have B := letters_base L s01 H0 H1 r
  have eb := letters_b (N := N) (L.s10.trans L.s01).ne'
  have ek := letters_k L.e1
  have ef := letters_f L.e2
  have a1 : 1 < N.a := by
    have := lt_of_lt_of_le (mul_pos b0 (sub_pos.2 L.i1)) (sub_nonpos.1 K)
    exact sub_pos.1 (pos_of_mul_pos_right this d0.le)
  have V0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  obtain ⟨hij, hJ1⟩ := other_bounds L H0 r S0
  have i0' : 0 < N.k + N.c * N.m / N.b := by positivity
  have c'0 : 0 < N.d * N.a / N.b := by positivity
  have d'0 : 0 < N.c * N.a / N.b := by positivity
  have J'0 : 0 < N.f - N.d * N.m / N.b := i0'.trans hij
  obtain ⟨s, hs'⟩ : ∃ s, N.a * N.H * s = N.H + N.m - N.b * N.s0 := ⟨_, mul_div_cancel₀ _ (mul_pos a0 H0).ne'⟩
  have s0 : 0 < s := by
    refine pos_of_mul_pos_right (a := N.a * N.H) ?_ (mul_pos a0 H0).le
    rw [hs']; linarith
  have X1 : N.b - N.b * N.k - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e1
  -- `S0 < m`
  have Sm : N.H + N.m - N.b * N.s0 < N.m := by
    by_contra! h
    have e : N.b * (1 - N.k) - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination X1
    have p := mul_pos (mul_pos b0 J0) H0
    have q := mul_pos c0 (sub_pos.2 r)
    have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ N.b * (1 - N.k) - N.c * N.m by linarith)
    have h2 := mul_lt_mul_of_pos_left (show N.c * (N.b * N.s0 - N.m) < N.b * (1 - N.k) - N.c * N.m by linarith) m0
    have h3 := mul_le_mul_of_nonneg_left (show N.b * N.s0 - N.m ≤ N.H by linarith) (mul_pos m0 c0).le
    linarith
  have es' : s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b))) =
      (1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b) := by
    have X2 : N.b - N.b * N.f + N.d * N.m = N.b * N.i * N.H - N.d * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e2
    refine mul_left_cancel₀ (mul_pos (mul_pos b0 b0) H0).ne' ?_
    have e : N.b * N.b * N.H * (s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b)))) =
        N.a * N.H * s * (N.d * (N.b - N.b * N.k - N.c * N.m) + N.c * (N.b - N.b * N.f + N.d * N.m)) := by field_simp; ring
    have e' : N.b * N.b * N.H * ((1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b)) =
        N.H * ((N.b - N.b * N.f + N.d * N.m) * (N.J * N.b + N.c) - (N.b - N.b * N.k - N.c * N.m) * (N.i * N.b - N.d)) := by field_simp; ring
    rw [e, e', hs', X1, X2]; ring
  have bs' : N.a / N.m * s < 1 / N.m := by
    refine lt_of_mul_lt_mul_left (a := N.m * N.H) ?_ (mul_pos m0 H0).le
    have e : N.m * N.H * (N.a / N.m * s) = N.a * N.H * s := by field_simp
    have e' : N.m * N.H * (1 / N.m) = N.H := by field_simp
    rw [e, e', hs']; linarith
  have b1' : 1 ≤ N.a / N.m := (one_le_div m0).2 am
  have Jc' : 1 ≤ N.f - N.d * N.m / N.b + N.d * N.a / N.b := by
    have e : N.f - N.d * N.m / N.b + N.d * N.a / N.b = 1 + (N.d * (N.a - N.m) - N.b * (1 - N.f)) / N.b := by field_simp; ring
    rw [e]; exact le_add_of_nonneg_right (div_nonneg (by linarith) b0.le)
  have K' : N.c * N.a / N.b * (N.b / N.m - 1) < N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) := by
    refine sub_pos.1 ?_
    have e : N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.b / N.m - 1) = N.a * (1 - N.c - N.k) / N.m := by field_simp; ring
    rw [e]; exact div_pos (mul_pos a0 (by linarith)) m0
  have Jm' : (N.f - N.d * N.m / N.b) * (1 / N.m) < N.i - N.d / N.b := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (N.i - N.d / N.b) = N.m * (N.i * N.b - N.d) := by field_simp
    have e' : N.b * N.m * ((N.f - N.d * N.m / N.b) * (1 / N.m)) = N.f * N.b - N.d * N.m := by field_simp
    rw [e, e']
    linarith [mul_lt_mul_of_pos_left fim b0]
  have T' : (1 - (N.k + N.c * N.m / N.b)) * (1 - N.d * N.a / N.b - (N.i - N.d / N.b)) <
      (N.f - N.d * N.m / N.b) * (N.J + N.c / N.b - N.c * N.a / N.b) := by
    have La' : 0 ≤ N.d * (1 - N.k) - N.c * N.f := by
      have e : N.d * (1 - N.k) - N.c * N.f = (letters N).La := by
        change _ = N.H * (N.J * N.d + N.i * N.c) - N.c
        linear_combination -N.d * L.e1 - N.c * L.e2
      rw [e]; exact La
    have M0 : N.c < N.J * N.d + N.i * N.c := by
      have h1 := mul_lt_of_lt_one_left (add_pos (mul_pos L.J0 L.d0) (mul_pos L.i0 L.c0)) H1
      have h2 : 0 ≤ N.H * (N.J * N.d + N.i * N.c) - N.c := La
      linarith
    have q : 0 < N.b * N.J * (1 - N.H) + (N.b * N.s0 - N.m) * (N.J * N.d + N.i * N.c - N.c) :=
      add_pos (mul_pos (mul_pos b0 L.J0) (sub_pos.2 H1)) (mul_pos (sub_pos.2 r) (sub_pos.2 M0))
    have id : (N.b * N.f - N.d * N.m) * (N.b * N.J - N.c * (N.a - 1)) - (N.b * (1 - N.k) - N.c * N.m) * (N.b * (1 - N.i) - N.d * (N.a - 1))
        = N.b * ((N.a - 1) * (N.d * (1 - N.k) - N.c * N.f) + (N.b * N.J * (1 - N.H) + (N.b * N.s0 - N.m) * (N.J * N.d + N.i * N.c - N.c))) := by
      have hf : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith [L.e2]
      have hk : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith [L.e1]
      rw [hf, hk]; ring
    have h := mul_pos b0 (add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 a1).le La') q)
    rw [← id] at h
    refine lt_of_mul_lt_mul_left (a := N.b * N.b) ?_ (mul_pos b0 b0).le
    have e : N.b * N.b * ((1 - (N.k + N.c * N.m / N.b)) * (1 - N.d * N.a / N.b - (N.i - N.d / N.b)))
        = (N.b * (1 - N.k) - N.c * N.m) * (N.b * (1 - N.i) - N.d * (N.a - 1)) := by field_simp; ring
    have e' : N.b * N.b * ((N.f - N.d * N.m / N.b) * (N.J + N.c / N.b - N.c * N.a / N.b))
        = (N.b * N.f - N.d * N.m) * (N.b * N.J - N.c * (N.a - 1)) := by field_simp; ring
    rw [e, e']; linarith
  have R' : (1 - (N.k + N.c * N.m / N.b)) * (1 / N.H) = N.J + N.c / N.b - N.c * N.a / N.b * s := by
    refine mul_left_cancel₀ (mul_pos b0 H0).ne' ?_
    have e : N.b * N.H * ((1 - (N.k + N.c * N.m / N.b)) * (1 / N.H)) = N.b - N.b * N.k - N.c * N.m := by field_simp; ring
    have e' : N.b * N.H * (N.J + N.c / N.b - N.c * N.a / N.b * s) = N.H * (N.J * N.b + N.c) - N.c * (N.a * N.H * s) := by field_simp
    rw [e, e', hs', X1]; ring
  -- the condition on the face `016`
  have last : N.a / N.m * (N.f - N.d * N.m / N.b + N.d * N.a / N.b + (N.k + N.c * N.m / N.b) * 0 + (N.i - N.d / N.b) - 1) <
      N.d * N.a / N.b * (N.b / N.m - 1 + N.a / N.m - 1 / N.m) := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (N.a / N.m * (N.f - N.d * N.m / N.b + N.d * N.a / N.b + (N.k + N.c * N.m / N.b) * 0 + (N.i - N.d / N.b) - 1))
        = N.a * (N.b * (N.f + N.i - 1) + N.d * (N.a - N.m - 1)) := by field_simp; ring
    have e' : N.b * N.m * (N.d * N.a / N.b * (N.b / N.m - 1 + N.a / N.m - 1 / N.m)) = N.a * (N.d * (N.b - N.m + N.a - 1)) := by
      field_simp
    rw [e, e']
    refine mul_lt_mul_of_pos_left ?_ a0
    have := mul_lt_mul_of_pos_left (show N.f + N.i - 1 < N.d by linarith) b0
    linarith
  rw [mul_zero, add_zero] at last
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  obtain ⟨v1, v2, v3⟩ := other_numbering (N := N) m0.ne' b0.ne' R.hm R.hA R.hB
  have F0 := EdgeViewOfABipyramid.rename R.b0 σ (t' := {0, 1, 5}) (by decide)
  have F1 := EdgeViewOfABipyramid.rename R.b4 σ (t' := {1, 2, 5}) (by decide)
  have F2 := EdgeViewOfABipyramid.rename R.b3 σ (t' := {2, 3, 5}) (by decide)
  have F3 := EdgeViewOfABipyramid.rename R.b2 σ (t' := {3, 4, 5}) (by decide)
  have F4 := EdgeViewOfABipyramid.rename R.b1 σ (t' := {0, 4, 5}) (by decide)
  have G0 := EdgeViewOfABipyramid.rename R.a0 σ (t' := {0, 1, 6}) (by decide)
  have G1 := EdgeViewOfABipyramid.rename R.a4 σ (t' := {1, 2, 6}) (by decide)
  have G2 := EdgeViewOfABipyramid.rename R.a3 σ (t' := {2, 3, 6}) (by decide)
  have G3 := EdgeViewOfABipyramid.rename R.a2 σ (t' := {3, 4, 6}) (by decide)
  have G4 := EdgeViewOfABipyramid.rename R.a1 σ (t' := {0, 4, 6}) (by decide)
  refine Loc.of_comp hσ ?_
  rcases le_or_gt N.a (letters N).A with aA | Aa
  · -- the short edge
    have test : (1 / N.m - N.a / N.m * s) * (1 - (N.k + N.c * N.m / N.b) + N.c * N.a / N.b) ≤ (N.b / N.m - 1) * (N.J + N.c / N.b) := by
      have h := mul_le_mul_of_nonneg_left aA (mul_pos B.c0 B.x0).le
      rw [B.identity_A, eb] at h
      change N.c * (N.b * N.s0 - N.m) * N.a ≤ N.H * (N.b - N.m) * (N.b * N.J + N.c) - (N.b * N.s0 - N.m) * N.b * N.J * N.H
        - N.c * (N.b * N.s0 - N.m) ^ 2 at h
      refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos m0 H0) b0)
      have e : N.m * N.H * N.b * ((1 / N.m - N.a / N.m * s) * (1 - (N.k + N.c * N.m / N.b) + N.c * N.a / N.b))
          = (N.H - N.a * N.H * s) * (N.b - N.b * N.k - N.c * N.m + N.c * N.a) := by field_simp; ring
      have e' : N.m * N.H * N.b * ((N.b / N.m - 1) * (N.J + N.c / N.b)) = N.H * (N.b - N.m) * (N.b * N.J + N.c) := by
        field_simp
      rw [e, e', hs', X1]
      linarith
    rcases am.lt_or_eq with lt | eq
    · refine bipyramidWithAShortEdgeTestIsLocallyRupert (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1] ![U 0, U 4, U 3, U 2, U 1]
        (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b)
        (N.i - N.d / N.b) s (1 / N.H) F0 F1 F2 F3 F4 G0 G1 G2 G3 G4 v1 v2 v3 d'0 hij hJ1 es' s0 bs' ((one_lt_div m0).2 lt) Jc' Jm' K' R' last T'
        (.inr ?_) (.inl test)
      refine lt_of_mul_lt_mul_left (a := N.m * N.H) ?_ (mul_pos m0 H0).le
      have e : N.m * N.H * (N.a / N.m * s) = N.a * N.H * s := by field_simp
      have e' : N.m * N.H * (1 / N.H) = N.m := by field_simp
      rw [e, e', hs']; exact Sm
    · have f1 := tie eq
      refine bipyramidWithAHeightTestAtAShortEdgeIsLocallyRupert (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1] ![U 0, U 4, U 3, U 2, U 1]
        (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b)
        (N.i - N.d / N.b) s (1 / N.H) F0 F1 F2 F3 F4 G0 G1 G2 G3 G4 v1 v2 v3 c'0 d'0 hij hJ1 es' R' s0 bs' ?_ Jm' Jc' ?_ K' last T' test
      · refine le_of_mul_le_mul_left ?_ (mul_pos m0 H0)
        have e : N.m * N.H * (N.a / N.m * s) = N.a * N.H * s := by field_simp
        have e' : N.m * N.H * (1 / N.H) = N.m := by field_simp
        rw [e, e', hs']; exact Sm.le
      · have e : N.a / N.m * (N.f - N.d * N.m / N.b) + N.d * N.a / N.b = N.a * N.f / N.m := by field_simp; ring
        rw [e, ← eq, mul_div_cancel_left₀ _ m0.ne']; exact f1
  · -- the sweep
    have P0 : 0 < (letters N).P := B.P0 (show N.b * N.s0 - N.m ≤ N.H by linarith) (by rw [ef]; exact fim)
    have La0 : 0 < (letters N).La := by
      refine La.lt_of_ne fun h => ?_
      have hu := C.u
      rw [← h, mul_zero] at hu
      exact lt_asymm hu B.w0
    have A0 : 0 < (letters N).A := by
      have hu := C.u
      exact pos_of_mul_pos_left (B.w0.trans hu) La0.le
    have Ca := B.product_mono La0 A0 Aa.le C P0
    have Sw := B.sweep_of_claim Ca (show N.b * N.s0 - N.m ≤ N.H by linarith)
      (show N.H - (N.b * N.s0 - N.m) ≤ N.a * N.H by have := mul_lt_mul_of_pos_right a1 H0; linarith) P0
    have hu := Ca.u
    have ht := Ca.t
    have hq := Ca.q
    have hr : (letters N).r = N.m * (1 - N.i) := rfl
    rw [hr, ef] at ht
    have r0 : 0 < N.m * (1 - N.i) := mul_pos m0 (sub_pos.2 L.i1)
    have ew := B.identity_w
    have hw0 := B.w0
    have eS0 : (letters N).S0 = N.a * N.H * s := by
      change N.H - (N.b * N.s0 - N.m) = _; rw [hs']; ring
    have em : (letters N).m = N.m := rfl
    have eH : (letters N).H = N.H := rfl
    have es0 : (letters N).s = N.s0 := rfl
    have ex : (letters N).x = N.b * N.s0 - N.m := rfl
    -- the letters of the sweep
    obtain ⟨w, hw⟩ : ∃ w, w = N.b * (1 - N.k) - N.c * N.m := ⟨_, rfl⟩
    have ew' : (letters N).w = w := by rw [hw, Letters.w, eb, ek]; rfl
    rw [ew'] at hu hw0
    have eP := B.identity_V.2.2.2.2.1
    have ePx := B.identity_V.2.2.2.2.2
    rw [es0, eb, ef, em] at eP
    rw [es0, eb, ex] at ePx
    change N.s0 * (N.i * N.H * N.b - N.d * (N.b * N.s0 - N.m)) = (letters N).P + (N.b * N.s0 - N.m) at ePx
    change N.s0 * (N.b * N.f - N.d * N.m) = N.m - (letters N).P at eP
    have Pe : (letters N).P = N.m * N.i * N.H - (N.b * N.s0 - N.m) * N.f := by rw [Letters.P, ef]; rfl
    obtain ⟨P, hP⟩ : ∃ P, P = (letters N).P := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = N.J * N.d + N.i * N.c := ⟨_, rfl⟩
    obtain ⟨La', hLa⟩ : ∃ z, z = N.H * M - N.c := ⟨_, rfl⟩
    obtain ⟨q, hq'⟩ : ∃ q, q = N.b * N.J * (1 - N.H) + (N.b * N.s0 - N.m) * (M - N.c) := ⟨_, rfl⟩
    have eM : (letters N).M = M := by rw [hM]; rfl
    have eLa : (letters N).La = La' := by rw [hLa, hM]; rfl
    have eq' : (letters N).q = q := by rw [hq', hM, Letters.q, eb]; rfl
    have P0' : 0 < P := hP ▸ P0
    unfold Letters.Sweep at Sw
    rw [ek, eM, eS0, em, eH, es0, ew', eq', eLa, ef, hr, ← hP] at Sw
    rw [eLa] at hu
    rw [eLa, eq'] at hq
    have eXf : N.d * (1 - N.k) - N.c * N.f = La' := by rw [hLa, hM]; linear_combination -N.d * L.e1 - N.c * L.e2
    have eX1 : w = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by rw [hw]; linear_combination X1
    have w0 : 0 < w := hw0
    obtain ⟨W0, hV⟩ : ∃ z, z = N.b * N.f - N.d * N.m := ⟨_, rfl⟩
    have V0' : 0 < W0 := hV ▸ V0
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (N.a - 1) * La' + q := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = (N.a - 1) * N.f - N.m * (1 - N.i) := ⟨_, rfl⟩
    have Q0 : 0 < Q := hQ ▸ hq
    have T0 : 0 < T := by rw [hT]; linarith
    obtain ⟨Y, hY⟩ : ∃ Y, Y = W0 - N.H * (N.b * (1 - N.i) - N.d * (N.a - 1)) := ⟨_, rfl⟩
    have Y0 : 0 < Y := by
      have h1 := mul_nonpos_of_nonneg_of_nonpos H0.le K
      rw [hY]; linarith
    have aS : 0 < N.a * N.H - N.a * N.H * s := by
      have h1 := mul_lt_mul_of_pos_right a1 H0
      rw [hs']; linarith
    have s1l : s < 1 := by
      refine lt_of_mul_lt_mul_left (a := N.a * N.H) ?_ (mul_pos a0 H0).le
      linarith
    -- the sweep, numbering `B A E D C Q P`
    have erho : N.c * N.a / N.b / (N.a / N.m * (1 - (N.k + N.c * N.m / N.b))) = N.c * N.m / w := by
      have e : 1 - (N.k + N.c * N.m / N.b) = w / N.b := by rw [hw]; field_simp; ring
      rw [e]; field_simp
    have ev : (N.f - N.d * N.m / N.b) * (N.a / N.m) / (N.d * N.a / N.b) = W0 / (N.d * N.m) := by
      rw [hV]; field_simp
    have eww : (1 - (N.f - N.d * N.m / N.b)) * (N.a / N.m) / (N.d * N.a / N.b) = (N.b - W0) / (N.d * N.m) := by
      rw [hV]; field_simp
    have eden : 1 / N.H - (1 - N.d * N.a / N.b - (N.i - N.d / N.b)) / (N.f - N.d * N.m / N.b) = Y / (N.H * W0) := by
      have e : N.f - N.d * N.m / N.b = W0 / N.b := by rw [hV]; field_simp
      have e' : 1 - N.d * N.a / N.b - (N.i - N.d / N.b) = (N.b * (1 - N.i) - N.d * (N.a - 1)) / N.b := by field_simp; ring
      rw [e, e', hY]; field_simp
    have eal : N.a / N.m * (1 - s) / (Y / (N.H * W0)) = (N.a * N.H - N.a * N.H * s) * W0 / (N.m * Y) := by
      field_simp
    have esw : 1 - 1 / (N.d * N.a / N.b) = (N.d * N.a - N.b) / (N.d * N.a) := by
      field_simp
    have eW : N.a / N.m - 1 / N.m - (1 - N.d * N.a / N.b - (N.i - N.d / N.b)) / (N.f - N.d * N.m / N.b) = N.b * T / (N.m * W0) := by
      have e : N.f - N.d * N.m / N.b = W0 / N.b := by rw [hV]; field_simp
      have e' : 1 - N.d * N.a / N.b - (N.i - N.d / N.b) = (N.b * (1 - N.i) - N.d * (N.a - 1)) / N.b := by field_simp; ring
      rw [e, e', hT]; field_simp; rw [hV]; ring
    have eD : (N.b - W0) / (N.d * N.m) * (1 / N.H) - W0 / (N.d * N.m) * (1 / N.m - N.a / N.m * s) - (W0 / (N.d * N.m) + (N.b - W0) / (N.d * N.m)) * s
        = N.b * (N.a * P - N.m * (N.a * N.H * s)) / (N.a * N.d * N.m ^ 2 * N.H) := by
      have h1 : W0 * (N.m + (N.b * N.s0 - N.m)) = (N.m - P) * N.b := by rw [hV, hP]; linear_combination N.b * eP
      have h2 : N.m * (N.b - W0) - W0 * (N.b * N.s0 - N.m) = N.b * P := by linear_combination -h1
      have e : (N.b - W0) / (N.d * N.m) * (1 / N.H) - W0 / (N.d * N.m) * (1 / N.m - N.a / N.m * s) - (W0 / (N.d * N.m) + (N.b - W0) / (N.d * N.m)) * s
          = (N.m * (N.b - W0) - W0 * (N.H - N.a * N.H * s) - N.b * N.H * N.m * s) / (N.d * N.m ^ 2 * N.H) := by
        field_simp; ring
      rw [e, show N.H - N.a * N.H * s = N.b * N.s0 - N.m by rw [hs']; ring, h2]; field_simp
    have r1 : 1 + N.c * N.m / w = N.b * (1 - N.k) / w := by
      rw [eq_div_iff w0.ne', add_mul, div_mul_cancel₀ _ w0.ne', hw]; ring
    have r2 : 1 + N.c * N.m / w * ((N.b - W0) / (N.d * N.m)) = N.b * (N.H * M) / (w * N.d) := by
      have e : w * N.d + N.c * (N.b - W0) = N.b * (N.H * M) := by
        rw [hw, hV]; rw [hLa] at eXf; linear_combination N.b * eXf
      rw [← e]; field_simp
    have r3 : (N.d * N.a - N.b) / (N.d * N.a) - N.c * N.m / w * (W0 / (N.d * N.m)) = N.b * (N.a * La' - w) / (w * N.d * N.a) := by
      have e : (N.d * N.a - N.b) * w - N.c * W0 * N.a = N.b * (N.a * La' - w) := by
        rw [hw, hV, ← eXf]; ring
      rw [← e]; field_simp
    have r4 : 1 - N.c * N.m / w * ((N.a * N.H - N.a * N.H * s) * W0 / (N.m * Y)) = N.b * N.H * Q / (w * Y) := by
      have e : w * Y - N.c * (N.a * N.H - N.a * N.H * s) * W0 = N.b * N.H * Q := by
        have g : N.a * N.H - N.a * N.H * s = (N.a - 1) * N.H + (N.b * N.s0 - N.m) := by rw [hs']; ring
        have g1 : Y = N.b * (1 - N.H) + N.d * (N.a * N.H - N.a * N.H * s) := by
          rw [hY, hV, g]
          linear_combination N.b * L.e2
        have g2 : w * N.d - N.c * W0 = N.b * La' := by rw [hw, hV, ← eXf]; ring
        have g3 : w * (1 - N.H) + (N.b * N.s0 - N.m) * La' = N.H * q := by
          rw [eX1, hq', hLa]; ring
        rw [hQ]
        linear_combination w * g1 + (N.a * N.H - N.a * N.H * s) * g2 + N.b * La' * g + N.b * g3
      rw [← e]; field_simp
    have rhoa : N.c * N.m / w * ((N.a * N.H - N.a * N.H * s) * W0 / (N.m * Y)) < 1 := by
      refine sub_pos.1 ?_
      rw [r4]; exact div_pos (mul_pos (mul_pos b0 H0) Q0) (mul_pos w0 Y0)
    have main : (1 + N.c * N.m / w) * (1 + N.c * N.m / w * ((N.b - W0) / (N.d * N.m))) * ((N.a * N.H - N.a * N.H * s) * W0 / (N.m * Y)) *
          (N.b * (N.a * P - N.m * (N.a * N.H * s)) / (N.a * N.d * N.m ^ 2 * N.H)) ≤
        ((N.d * N.a - N.b) / (N.d * N.a) - N.c * N.m / w * (W0 / (N.d * N.m))) * (1 - N.c * N.m / w * ((N.a * N.H - N.a * N.H * s) * W0 / (N.m * Y))) *
          ((N.b - W0) / (N.d * N.m)) * (N.b * T / (N.m * W0)) := by
      rw [r1, r2, r3, r4]
      refine sub_nonneg.1 ?_
      have hs0 : 0 < N.s0 := L.s10.trans L.s01
      have eV : W0 = (N.m - P) / N.s0 := by rw [eq_div_iff hs0.ne', hV, hP]; linear_combination eP
      have eU : N.b - W0 = (P + (N.b * N.s0 - N.m)) / N.s0 := by
        rw [eq_div_iff hs0.ne', hV, hP]; linear_combination -eP
      have gap : N.b * (N.a * La' - w) / (w * N.d * N.a) * (N.b * N.H * Q / (w * Y)) * ((N.b - W0) / (N.d * N.m)) * (N.b * T / (N.m * W0))
          - N.b * (1 - N.k) / w * (N.b * (N.H * M) / (w * N.d)) * ((N.a * N.H - N.a * N.H * s) * W0 / (N.m * Y)) *
            (N.b * (N.a * P - N.m * (N.a * N.H * s)) / (N.a * N.d * N.m ^ 2 * N.H))
          = N.b ^ 3 / (w ^ 2 * N.d ^ 2 * N.a * N.m ^ 3 * Y * W0 * N.s0 ^ 2) *
            (N.m * (N.a * La' - w) * N.H * Q * T * N.s0 * (P + (N.b * N.s0 - N.m))
              - (1 - N.k) * M * (N.a * N.H - N.a * N.H * s) * (N.a * P - N.m * (N.a * N.H * s)) * (N.m - P) ^ 2) := by
        have w' := w0.ne'
        have d' := d0.ne'
        have a' := a0.ne'
        have m' := m0.ne'
        have Y' := Y0.ne'
        have W0' := V0'.ne'
        have s' := hs0.ne'
        have H' := H0.ne'
        have e1 : N.b * (N.a * La' - w) / (w * N.d * N.a) * (N.b * N.H * Q / (w * Y)) * ((N.b - W0) / (N.d * N.m)) * (N.b * T / (N.m * W0))
            = N.b ^ 3 / (w ^ 2 * N.d ^ 2 * N.a * N.m ^ 3 * Y * W0 * N.s0 ^ 2) *
              (N.m * (N.a * La' - w) * N.H * Q * T * N.s0 * (P + (N.b * N.s0 - N.m))) := by
          rw [eU]; field_simp
        have e2 : N.b * (1 - N.k) / w * (N.b * (N.H * M) / (w * N.d)) * ((N.a * N.H - N.a * N.H * s) * W0 / (N.m * Y)) *
              (N.b * (N.a * P - N.m * (N.a * N.H * s)) / (N.a * N.d * N.m ^ 2 * N.H))
            = N.b ^ 3 / (w ^ 2 * N.d ^ 2 * N.a * N.m ^ 3 * Y * W0 * N.s0 ^ 2) *
              ((1 - N.k) * M * (N.a * N.H - N.a * N.H * s) * (N.a * P - N.m * (N.a * N.H * s)) * (W0 * N.s0) ^ 2) := by
          field_simp
        have eVs : W0 * N.s0 = N.m - P := by rw [eV, div_mul_cancel₀ _ s']
        rw [e1, e2, eVs]; ring
      rw [gap]
      refine mul_nonneg (div_nonneg (pow_pos b0 3).le ?_) (sub_nonneg.2 ?_)
      · have := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (pow_pos w0 2) (pow_pos d0 2)) a0) (pow_pos m0 3)) Y0) V0') (pow_pos hs0 2)
        exact this.le
      · rw [hQ, hT]
        exact Sw
    refine bipyramidWithASweepThroughAFaceIsLocallyRupert (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1] ![U 0, U 4, U 3, U 2, U 1]
      (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b)
      (N.i - N.d / N.b) s (1 / N.H) F0 F1 F2 F3 F4 G0 G1 G2 G3 G4 v1 v2 v3 d'0 hij hJ1 es' s0 bs' b1' Jc' Jm' K' R' ?_ ?_ ?_
    · have JR : (1 - (N.f - N.d * N.m / N.b)) * (1 / N.H) = N.i - N.d / N.b + N.d * N.a / N.b * s := by
        refine mul_left_cancel₀ (mul_pos b0 H0).ne' ?_
        have e : N.b * N.H * ((1 - (N.f - N.d * N.m / N.b)) * (1 / N.H)) = N.b - N.b * N.f + N.d * N.m := by field_simp; ring
        have e' : N.b * N.H * (N.i - N.d / N.b + N.d * N.a / N.b * s) = N.H * (N.i * N.b - N.d) + N.d * (N.a * N.H * s) := by field_simp
        rw [e, e', hs']; linear_combination -N.b * L.e2
      have e : N.d * N.a / N.b * (N.b / N.m - 1 - (1 / N.m - N.a / N.m * s))
            - N.a / N.m * (1 - (N.f - N.d * N.m / N.b)) * (1 / N.H - 1)
          = N.d * N.a / N.b * (N.b / N.m - 1 + N.a / N.m - 1 / N.m)
            - N.a / N.m * (N.f - N.d * N.m / N.b + N.d * N.a / N.b + (N.i - N.d / N.b) - 1) := by
        linear_combination (-(N.a / N.m)) * JR
      linarith
    · rw [erho, eden, eal]; exact rhoa
    · rw [erho, eww, ev, eden, eal, eD, esw, eW]; exact main

/-- **The test with two views on a line**, in the numbering `B A E D C Q P`. -/
theorem isLocallyRupert_of_far (R : N.Ring x U V) (L : N.Label) (am : N.m ≤ N.a) (ck : N.c + N.k < 1)
    (far : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (narrow : N.b * (N.J + N.c + N.k - 1) < N.c * (N.a - 1 + N.b - N.m))
    (r : N.m < N.b * N.s0) (S0 : N.b * N.s0 ≤ N.H + N.m) (b1 : 1 + N.m ≤ N.b)
    (g : N.d * (1 - (N.b * N.s0 - N.m)) ≤ N.b * N.i * (1 - N.H)) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have d0 := L.d0
  have c0 := L.c0
  have k0 := L.k0
  have J0 := L.J0
  have H0 := apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck
  have H1 := L.H1
  have V0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  have c'0 : 0 < N.d * N.a / N.b := by positivity
  have d'0 : 0 < N.c * N.a / N.b := by positivity
  have hij : N.k + N.c * N.m / N.b < N.f - N.d * N.m / N.b := by
    refine lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le
    have e : N.b * (N.f - N.d * N.m / N.b) - N.b * (N.k + N.c * N.m / N.b) = N.b * (N.J - N.i) * N.H + (N.c + N.d) * (N.b * N.s0 - N.m) := by
      field_simp
      linear_combination N.b * L.e2 - N.b * L.e1
    linarith [mul_pos (mul_pos b0 (sub_pos.2 L.iJ)) H0, mul_pos (add_pos c0 d0) (sub_pos.2 r)]
  have hJ1 : N.f - N.d * N.m / N.b < 1 := by
    refine lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le
    have e : N.b * (N.f - N.d * N.m / N.b) = N.b - N.b * N.i * N.H + N.d * (N.b * N.s0 - N.m) := by
      field_simp
      linear_combination N.b * L.e2
    have h := mul_le_mul_of_nonneg_left (show N.b * N.s0 - N.m ≤ N.H by linarith) d0.le
    have h' := mul_lt_mul_of_pos_right L.di H0
    linarith
  have J'0 : 0 < N.f - N.d * N.m / N.b := by
    refine lt_trans ?_ hij; positivity
  obtain ⟨s, hs'⟩ : ∃ s, N.a * N.H * s = N.H + N.m - N.b * N.s0 := ⟨_, mul_div_cancel₀ _ (mul_pos a0 H0).ne'⟩
  have s0 : 0 ≤ s := by
    refine nonneg_of_mul_nonneg_right (a := N.a * N.H) ?_ (mul_pos a0 H0)
    rw [hs']; linarith
  have es' : s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b))) =
      (1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b) := by
    have X1 : N.b - N.b * N.k - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e1
    have X2 : N.b - N.b * N.f + N.d * N.m = N.b * N.i * N.H - N.d * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e2
    refine mul_left_cancel₀ (mul_pos (mul_pos b0 b0) H0).ne' ?_
    have e : N.b * N.b * N.H * (s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b)))) =
        N.a * N.H * s * (N.d * (N.b - N.b * N.k - N.c * N.m) + N.c * (N.b - N.b * N.f + N.d * N.m)) := by field_simp; ring
    have e' : N.b * N.b * N.H * ((1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b)) =
        N.H * ((N.b - N.b * N.f + N.d * N.m) * (N.J * N.b + N.c) - (N.b - N.b * N.k - N.c * N.m) * (N.i * N.b - N.d)) := by field_simp; ring
    rw [e, e', hs', X1, X2]; ring
  have side : (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b) ≤ (1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) := by
    refine sub_nonneg.1 ?_
    rw [← es']
    have h1 : 0 < 1 - (N.f - N.d * N.m / N.b) := sub_pos.2 hJ1
    have h2 : 0 < 1 - (N.k + N.c * N.m / N.b) := by linarith
    exact mul_nonneg s0 (add_pos (mul_pos c'0 h2) (mul_pos d'0 h1)).le
  have wide : 1 ≤ N.f - N.d * N.m / N.b + (N.i - N.d / N.b) := by
    have e : N.f - N.d * N.m / N.b + (N.i - N.d / N.b) = 1 + (N.b * N.i * (1 - N.H) - N.d * (1 - (N.b * N.s0 - N.m))) / N.b := by
      have hf : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith [L.e2]
      rw [hf]; field_simp; ring
    rw [e]; exact le_add_of_nonneg_right (div_nonneg (by linarith) b0.le)
  have ma : 1 / N.m ≤ N.b / N.m - 1 := by
    refine le_of_mul_le_mul_left ?_ m0
    have e : N.m * (1 / N.m) = 1 := by field_simp
    have e' : N.m * (N.b / N.m - 1) = N.b - N.m := by field_simp
    rw [e, e']; linarith
  have il : N.k + N.c * N.m / N.b + (N.J + N.c / N.b) < 1 + N.c * N.a / N.b := by
    refine lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le
    have e : N.b * (N.k + N.c * N.m / N.b + (N.J + N.c / N.b)) = N.b * N.k + N.c * N.m + N.b * N.J + N.c := by field_simp; ring
    have e' : N.b * (1 + N.c * N.a / N.b) = N.b + N.c * N.a := by field_simp
    rw [e, e']; linarith
  have pos : 0 < N.b / N.m * (N.a / N.m * (N.J + N.c / N.b) - N.c * N.a / N.b * (1 / N.m)) +
      (N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.b / N.m - 1)) * (N.a / N.m - 1 - 1 / N.m) := by
    have e : N.b / N.m * (N.a / N.m * (N.J + N.c / N.b) - N.c * N.a / N.b * (1 / N.m)) +
          (N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.b / N.m - 1)) * (N.a / N.m - 1 - 1 / N.m)
        = N.a * (N.b * N.J + (1 - N.c - N.k) * (N.a - N.m - 1)) / N.m ^ 2 := by field_simp; ring
    rw [e]
    refine div_pos (mul_pos a0 ?_) (pow_pos m0 2)
    have h1 := mul_nonneg (show 0 ≤ 1 - N.c - N.k by linarith) (sub_nonneg.2 am)
    have h2 := mul_pos J0 m0
    linarith
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  obtain ⟨v1, v2, v3⟩ := other_numbering (N := N) m0.ne' b0.ne' R.hm R.hA R.hB
  have F0 := EdgeViewOfABipyramid.rename R.b0 σ (t' := {0, 1, 5}) (by decide)
  have F1 := EdgeViewOfABipyramid.rename R.b4 σ (t' := {1, 2, 5}) (by decide)
  have F2 := EdgeViewOfABipyramid.rename R.b3 σ (t' := {2, 3, 5}) (by decide)
  have F3 := EdgeViewOfABipyramid.rename R.b2 σ (t' := {3, 4, 5}) (by decide)
  have F4 := EdgeViewOfABipyramid.rename R.b1 σ (t' := {0, 4, 5}) (by decide)
  have G0 := EdgeViewOfABipyramid.rename R.a0 σ (t' := {0, 1, 6}) (by decide)
  have G1 := EdgeViewOfABipyramid.rename R.a4 σ (t' := {1, 2, 6}) (by decide)
  have G2 := EdgeViewOfABipyramid.rename R.a3 σ (t' := {2, 3, 6}) (by decide)
  have G3 := EdgeViewOfABipyramid.rename R.a2 σ (t' := {3, 4, 6}) (by decide)
  have G4 := EdgeViewOfABipyramid.rename R.a1 σ (t' := {0, 4, 6}) (by decide)
  exact Loc.of_comp hσ (bipyramidWithTwoViewsOnALineIsLocallyRupert (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1] ![U 0, U 4, U 3, U 2, U 1]
    (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b)
    (N.i - N.d / N.b) F0 F1 F2 F3 F4 G0 G1 G2 G3 G4 v1 v2 v3 c'0 d'0 hij hJ1 side wide ma il pos)

end MinimalityExtra.PentagonalBipyramid
