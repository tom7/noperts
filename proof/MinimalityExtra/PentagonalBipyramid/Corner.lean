module

public import MinimalityExtra.PentagonalBipyramid.Cases

@[expose] public section

/-!
# The corner case: a smaller region

`BipyramidWithTheRingAndAQuadrilateralIsLocallyRupert`, applied in the numbering `1 0 4 3 2 6 5`, closes the part `m ≤ b s0` of the case `Nums.LowFCorner`, and
more. In this numbering most hypotheses of the theorem are, up to a positive factor, hypotheses of the case.
-/

open Finset MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.EdgeViewOfABipyramid (rename)
open scoped RealInnerProductSpace

namespace MinimalityExtra.PentagonalBipyramid

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}

/-- The ring from `0` to `1` with the quadrilateral `2 6 0 5`: alternative A, `K > 0`, `J (f - d) ≤ (1 - i) (1 - c - k)`, `c + k ≥ 1`, `H > 0`, the inequality that
`J_outline60` leaves, and one inequality `behind`. The last one holds if `m ≤ b s0`. -/
theorem J_ringAndQuadrilateral {N : Nums} (R : N.Ring x U V) (L : N.Label) (A : N.AltA) (K : 0 < N.K) (fd : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k))
    (ck : 1 ≤ N.c + N.k) (H0 : 0 < N.H)
    (wall : (N.d * (N.a - N.m) - N.b * (1 - N.f)) * ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) ≤ N.a * N.k * (N.i * N.b - N.d))
    (behind : (N.m - N.b * N.s0) * (N.k * N.d + N.f * N.c) < N.H * ((N.m - N.b * N.s1) * (N.c * (1 - N.i) + N.d * (1 - N.J)))) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have k0 := L.k0
  have c0 := L.c0
  have d0 := L.d0
  have f0 := L.f0
  have i0 := L.i0
  have J0 := L.J0
  have i1 := L.i1
  have cd : N.c * (1 - N.i) < N.J * N.d := J_cd L fd
  have e := L.e1
  have e' := L.e2
  have q0 : 0 < N.J * N.d + N.c * N.i := by positivity
  unfold Nums.K at K
  -- `c (a - 1) < b J`
  have r1 : N.c * (N.a - 1) < N.b * N.J := by
    refine lt_of_mul_lt_mul_right (a := N.d) ?_ d0.le
    linarith [mul_lt_mul_of_pos_left K c0, mul_lt_mul_of_pos_left cd b0]
  have i1' : N.b * N.k + N.c * N.m < N.b := by linarith [A.2.2.2]
  have h0 : 0 < 1 - N.H := by
    refine pos_of_mul_pos_right (a := N.J) ?_ J0.le
    linarith [L.R1, mul_pos c0 (sub_pos.2 L.s01)]
  have n1 : 0 < N.a - 1 + N.b * N.s0 - N.m := by
    have : 0 < N.c * (N.a - 1 + N.b * N.s1 - N.m) := by linarith [A.2.2.2, mul_pos b0 (sub_pos.2 L.R1)]
    linarith [pos_of_mul_pos_right this c0.le, mul_pos b0 (sub_pos.2 L.s01)]
  have J1' : 0 < N.b * (1 - N.f) + N.d * N.m := by
    linarith [mul_nonneg d0.le (sub_nonneg.2 A.2.2.1), mul_pos H0 (sub_pos.2 L.di), congrArg (N.b * ·) e']
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  obtain ⟨τ, F⟩ := bipyramidFaces_of (x := fun i => x (σ i)) (U := ![V 0, V 4, V 3, V 2, V 1]) (V := ![U 0, U 4, U 3, U 2, U 1])
    ⟨by intro i; fin_cases i
        exacts [rename R.b0 σ (by decide), rename R.b4 σ (by decide), rename R.b3 σ (by decide), rename R.b2 σ (by decide), rename R.b1 σ (by decide)],
      by intro i; fin_cases i
         exacts [rename R.a0 σ (by decide), rename R.a4 σ (by decide), rename R.a3 σ (by decide), rename R.a2 σ (by decide), rename R.a1 σ (by decide)]⟩
  have vec : ∀ {A B C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → A = N.J • p + N.c • e + N.k • g → B = N.i • p - N.d • e + N.f • g →
      g = (N.b / N.m) • e + (N.a / N.m) • C - (1 / N.m) • p ∧
      B = (N.f - N.d * N.m / N.b) • g + (N.d * N.a / N.b) • C + (N.i - N.d / N.b) • p ∧
      A = (N.k + N.c * N.m / N.b) • g - (N.c * N.a / N.b) • C + (N.J + N.c / N.b) • p := fun {A B C p e g} hm hA hB => by
    subst hB hA
    refine ⟨?_, ?_, ?_⟩ <;> rw [hm] <;> match_scalars <;> field_simp <;> ring
  obtain ⟨v1, v2, v3⟩ := vec R.hm R.hA R.hB
  refine Loc.of_comp hσ (bipyramidWithTheRingAndAQuadrilateralIsLocallyRupert (fun i => x (σ i)) τ (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b)
    (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b) (N.i - N.d / N.b) v1 v2 v3 ?_ F (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    ?_ (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · change det3 (x 6 - x 3) (x 2 - x 3) (x 5 - x 3) ≠ 0
    have key : ∀ {C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → N.a * det3 g C p = N.b * det3 p e g := fun {C p e g} hm => by
      have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by rw [hm]; match_scalars <;> field_simp <;> ring
      clear hm; subst hC
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    exact fun h => (mul_ne_zero b0.ne' R.pos.2.2.2.2.2.2.2) (by rw [← key R.hm, h, mul_zero])
  · have : N.f - N.d * N.m / N.b = (N.b * N.f - N.d * N.m) / N.b := by field_simp
    rw [this]; exact div_pos (sub_pos.2 L.L0) b0
  · have : N.i - N.d / N.b = (N.i * N.b - N.d) / N.b := by field_simp
    rw [this]; exact div_pos (sub_pos.2 L.di) b0
  · have : 1 - (N.k + N.c * N.m / N.b) = (N.b - (N.b * N.k + N.c * N.m)) / N.b := by field_simp
    exact sub_pos.1 (this ▸ div_pos (sub_pos.2 i1') b0)
  · have : 1 - (N.f - N.d * N.m / N.b) = (N.b * (1 - N.f) + N.d * N.m) / N.b := by field_simp; ring
    exact sub_pos.1 (this ▸ div_pos J1' b0)
  · have : (1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b) = (N.H + N.m - N.b * N.s0) * (N.J * N.d + N.c * N.i) / N.b := by
      linear_combination (norm := (field_simp; ring)) (N.i - N.d / N.b) * e - (N.J + N.c / N.b) * e'
    exact sub_nonneg.1 (this ▸ div_nonneg (mul_nonneg (sub_nonneg.2 A.2.2.1) q0.le) b0.le)
  · have : ((N.k + N.c * N.m / N.b) * (1 - (N.i - N.d / N.b)) - (N.f - N.d * N.m / N.b) * (1 - (N.J + N.c / N.b))) * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b))) -
        ((1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b)) * ((N.f - N.d * N.m / N.b) * (N.c * N.a / N.b) + N.d * N.a / N.b * (N.k + N.c * N.m / N.b)) =
        N.a * (N.J * N.d + N.c * N.i) * (N.H * ((N.m - N.b * N.s1) * (N.c * (1 - N.i) + N.d * (1 - N.J))) - (N.m - N.b * N.s0) * (N.k * N.d + N.f * N.c)) / N.b ^ 2 := by
      have hk : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith
      have hf : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith
      have es := L.es
      rw [hk, hf] at es ⊢
      linear_combination (norm := (field_simp; ring)) (N.a / N.b * (N.J * N.d + N.c * N.i) * N.H) * es
    exact sub_pos.1 (this ▸ div_pos (mul_pos (mul_pos a0 q0) (sub_pos.2 behind)) (by positivity))
  · have : N.c * N.a / N.b * (N.b / N.m - 1) - N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) = N.a * (N.c + N.k - 1) / N.m := by field_simp; ring
    exact sub_nonneg.1 (this ▸ div_nonneg (mul_nonneg a0.le (by linarith)) m0.le)
  · have : N.b / N.m * (N.k + N.c * N.m / N.b) + (N.J + N.c / N.b) - (N.k + N.c * N.m / N.b) * (1 / N.m) - 1 = -((1 - N.b) * N.k + N.m * (1 - N.J - N.c)) / N.m := by
      field_simp; ring
    exact sub_pos.1 (this ▸ div_pos (neg_pos.2 A.1) m0)
  · have : (N.f - N.d * N.m / N.b) * (N.J + N.c / N.b - N.c * N.a / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (1 - N.d * N.a / N.b - (N.i - N.d / N.b)) =
        ((N.b * N.i * (1 - N.H) + N.d * (N.a - 1 + N.b * N.s0 - N.m)) * (N.J * N.d - N.c * (1 - N.i)) + (N.b * (1 - N.i) - N.d * (N.a - 1)) * (1 - N.H) * (N.J * N.d + N.c * N.i)) / (N.b * N.d) := by
      have hk : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith
      have hf : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith
      rw [hk, hf]
      field_simp; ring
    refine sub_pos.1 (this ▸ div_pos ?_ (mul_pos b0 d0))
    exact add_pos (mul_pos (add_pos (mul_pos (mul_pos b0 i0) h0) (mul_pos d0 n1)) (sub_pos.2 cd)) (mul_pos (mul_pos (by linarith) h0) q0)
  · have : 1 - (N.k + N.c * N.m / N.b) + N.c * N.a / N.b - (N.J + N.c / N.b) = (N.c * (N.a - 1 + N.b - N.m) - N.b * (N.J + N.c + N.k - 1)) / N.b := by field_simp; ring
    exact sub_pos.1 (this ▸ div_pos (sub_pos.2 A.2.2.2) b0)
  · have : (N.i - N.d / N.b) * (N.a / N.m * (N.k + N.c * N.m / N.b) - N.c * N.a / N.b) - (N.f - N.d * N.m / N.b + N.d * N.a / N.b - 1) * (N.b / N.m * (N.k + N.c * N.m / N.b) + (N.J + N.c / N.b) - (N.k + N.c * N.m / N.b) * (1 / N.m) - 1) =
        (N.a * N.k * (N.i * N.b - N.d) - (N.d * (N.a - N.m) - N.b * (1 - N.f)) * ((N.b - 1) * N.k - N.m * (1 - N.J - N.c))) / (N.b * N.m) := by
      field_simp; ring
    exact sub_nonneg.1 (this ▸ div_nonneg (sub_nonneg.2 wall) (by positivity))

/-- What the label and `J (f - d) ≤ (1 - i) (1 - c - k)` give for `0 < H`, `1 < c + k`: `s0 < 1`. -/
theorem Nums.Label.s0_lt_one {N : Nums} (L : N.Label) (H0 : 0 < N.H) (ck : 1 ≤ N.c + N.k) : N.s0 < 1 := by
  refine lt_of_mul_lt_mul_left (a := N.c) ?_ L.c0.le
  linarith [L.e1, mul_pos L.J0 H0]

/-- The second side inequality of `Nums.Pentagon`: `m (1 - i) < (a - 1) f`. -/
theorem side_lt {N : Nums} (L : N.Label) (A : N.AltA) (fd : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) (g : 1 < (N.b * N.J + N.c) * N.s0)
    (short : N.b ^ 2 * N.s1 * (1 - N.i) ≤ N.d * (N.m - N.b * N.s1)) : N.m * (1 - N.i) < (N.a - 1) * N.f := by
  have b0 := L.b0
  have c0 := L.c0
  have d0 := L.d0
  have J0 := L.J0
  have j0 := sub_pos.2 L.i1
  have t0 := sub_pos.2 L.J1
  have s1 := L.s10
  have s0 := s1.trans L.s01
  have δ0 := sub_pos.2 L.s01
  have cd : 0 < N.J * N.d - N.c * (1 - N.i) := sub_pos.2 (J_cd L fd)
  have w0 : 0 < N.c * N.s1 - (1 - N.J - N.k) := by linarith [L.R1]
  have h0 : 0 < 1 - N.H := by
    refine pos_of_mul_pos_right (a := N.J) ?_ J0.le
    linarith [L.R1, mul_pos c0 δ0, L.e1]
  obtain ⟨w, hw⟩ : ∃ w, w = N.c * N.s1 - (1 - N.J - N.k) := ⟨_, rfl⟩
  rw [← hw] at w0
  -- `w` in the numbers of the face `126`
  have ew : (1 - N.i) * w = (1 - N.J) * (N.d * (N.s0 - N.s1) + N.i * (1 - N.H)) := by
    linear_combination (1 - N.i) * hw + L.es + (1 - N.J) * L.e2
  have n0 : 0 < N.m - N.b * N.s1 := sub_pos.2 L.mb
  -- `c (a - 1) > c (m - b s1) + b w`
  have r : 0 < N.c * (N.a - 1) - N.c * (N.m - N.b * N.s1) - N.b * w := by rw [hw]; linarith [A.2.2.2]
  have a1 : 0 < N.a - 1 := pos_of_mul_pos_right (a := N.c) (by linarith [mul_pos c0 n0, mul_pos b0 w0]) c0.le
  have r2 : 0 < N.d * (N.m - N.b * N.s1) * N.J * N.s0 - N.b * N.s1 * (1 - N.i) * (1 - N.c * N.s0) := by
    refine pos_of_mul_pos_right (a := N.b) ?_ b0.le
    rcases le_or_gt 0 (1 - N.c * N.s0) with q | q
    · linarith [mul_le_mul_of_nonneg_right short q, mul_pos (mul_pos d0 n0) (sub_pos.2 g)]
    · linarith [mul_pos (mul_pos (mul_pos (mul_pos b0 d0) n0) J0) s0, mul_pos (mul_pos (mul_pos (mul_pos b0 b0) s1) j0) (neg_pos.2 q)]
  have r3 : 0 ≤ (1 - N.i) * (N.J * w - (1 - N.J) * N.c * (N.s0 - N.s1)) := by
    have : (1 - N.i) * (N.J * w - (1 - N.J) * N.c * (N.s0 - N.s1)) = (1 - N.J) * ((N.s0 - N.s1) * (N.J * N.d - N.c * (1 - N.i)) + N.J * (N.i * (1 - N.H))) := by
      linear_combination N.J * ew
    rw [this]
    exact (mul_pos t0 (add_pos (mul_pos δ0 cd) (mul_pos J0 (mul_pos L.i0 h0)))).le
  have main : 0 < N.c * N.J * ((N.a - 1) * N.f - N.m * (1 - N.i)) := by
    have e : N.c * N.J * ((N.a - 1) * N.f - N.m * (1 - N.i)) =
        (N.J * (1 - N.i) + N.J * N.d * N.s0) * (N.c * (N.a - 1) - N.c * (N.m - N.b * N.s1) - N.b * w) + N.c * N.J * (N.a - 1) * (N.i * (1 - N.H)) +
        N.c * (N.d * (N.m - N.b * N.s1) * N.J * N.s0 - N.b * N.s1 * (1 - N.i) * (1 - N.c * N.s0)) +
        N.b * w * N.s0 * (N.J * N.d - N.c * (1 - N.i)) + N.b * ((1 - N.i) * (N.J * w - (1 - N.J) * N.c * (N.s0 - N.s1))) + N.b * (1 - N.i) * (N.c * N.s0 * N.k) := by
      rw [show N.f = 1 - N.i * N.H + N.d * N.s0 by linarith [L.e2]]
      linear_combination (N.b * (1 - N.i) * N.c * N.s0) * hw
    rw [e]
    have := L.k0
    have := L.i0
    have := mul_nonneg b0.le r3
    have := mul_pos c0 r2
    have := mul_pos (add_pos (mul_pos J0 j0) (mul_pos (mul_pos J0 d0) s0)) r
    have : 0 < N.c * N.J * (N.a - 1) * (N.i * (1 - N.H)) := by positivity
    have : 0 < N.b * w * N.s0 * (N.J * N.d - N.c * (1 - N.i)) := by positivity
    have : 0 < N.b * (1 - N.i) * (N.c * N.s0 * N.k) := by positivity
    linarith
  linarith [pos_of_mul_pos_right main (mul_pos c0 J0).le]

/-- In the case `Nums.LowFCorner` with `b s0 < m`, `J_pentagon` needs one inequality only. -/
theorem pentagon_of_corner {N : Nums} (L : N.Label) (A : N.AltA) (K : 0 < N.K) (fd : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) (g : 1 < (N.b * N.J + N.c) * N.s0)
    (ck : 1 < N.c + N.k) (bs : N.b * N.s1 < 1) (H0 : 0 < N.H) (P : N.b * (1 - N.f) + N.d * (N.m - N.a) ≤ 0) (mb : N.m ≤ N.b)
    (short : N.b ^ 2 * N.s1 * (1 - N.i) ≤ N.d * (N.m - N.b * N.s1)) (up : N.b * N.s0 < N.m)
    (main : ((1 - N.J) * (N.m - N.b * N.s0) + (N.c + N.k) * (N.b - N.m) * N.s0) * (N.c + N.k - 1) < N.k * N.J * (1 - N.s0) * (N.b - N.m)) : N.Pentagon := by
  have b0 := L.b0
  have c0 := L.c0
  have d0 := L.d0
  have k0 := L.k0
  have J0 := L.J0
  have j0 := sub_pos.2 L.i1
  have ck0 := sub_pos.2 ck
  have s1 := sub_pos.2 (L.s0_lt_one H0 ck.le)
  have di := sub_pos.2 L.di
  unfold Nums.K at K
  have df : N.f < N.d := by
    refine lt_of_mul_lt_mul_left (a := N.J) ?_ J0.le
    linarith [mul_pos j0 ck0]
  have am : 0 < N.a - N.m := by
    refine pos_of_mul_pos_right (a := N.c) ?_ c0.le
    linarith [A.2.2.2, mul_pos b0 (sub_pos.2 L.R1), mul_pos c0 (sub_pos.2 bs)]
  have c1 : (N.a - 1) * (N.c + N.k - 1) < N.J * (N.b - N.m) := by
    refine lt_of_mul_lt_mul_left (a := N.d) ?_ d0.le
    linarith [mul_pos ck0 K, mul_le_mul_of_nonneg_left fd b0.le, mul_pos J0 (sub_pos.2 L.L0)]
  have cd := J_cd L fd
  have r1 : N.c * (N.a - 1) < N.b * N.J := by
    refine lt_of_mul_lt_mul_right (a := N.d) ?_ d0.le
    linarith [mul_lt_mul_of_pos_left K c0, mul_lt_mul_of_pos_left cd b0]
  have c2 : (N.m - N.b * N.s0) * (N.c + N.k - 1) < N.H * (N.J * (N.b - N.m)) := by
    have := mul_pos s1 (show 0 < N.b * (1 - N.k) - N.c * N.m by linarith [A.2.2.2])
    linarith [congrArg ((N.b - N.m) * ·) L.e1]
  obtain ⟨Y, h1, h2⟩ : ∃ Y, max (max (N.a - 1) ((N.m - N.b * N.s0) / N.H)) (((1 - N.J) * (N.m - N.b * N.s0) + (N.c + N.k) * (N.b - N.m) * N.s0) / (N.k * (1 - N.s0))) < Y ∧
      Y < N.J * (N.b - N.m) / (N.c + N.k - 1) := by
    refine exists_between (max_lt (max_lt ?_ ?_) ?_)
    · rwa [lt_div_iff₀ ck0]
    · rw [div_lt_div_iff₀ H0 ck0]; linarith
    · rw [div_lt_div_iff₀ (mul_pos k0 s1) ck0]; linarith
  simp only [max_lt_iff] at h1
  obtain ⟨⟨y1, y2⟩, y3⟩ := h1
  rw [div_lt_iff₀ H0] at y2
  rw [div_lt_iff₀ (mul_pos k0 s1)] at y3
  rw [lt_div_iff₀ ck0] at h2
  have Y0 : 0 < Y := pos_of_mul_pos_left ((sub_pos.2 up).trans y2) H0.le
  have hX : N.b * (Y / N.b) = Y := mul_div_cancel₀ _ b0.ne'
  have M0 : (N.b * (1 - N.f) + N.d * (N.m - N.a)) / (N.i * N.b - N.d) ≤ 0 := div_nonpos_of_nonpos_of_nonneg P di.le
  refine ⟨?_, side_lt L A fd g short, up, mb, ?_, (N.b * (1 - N.f) + N.d * (N.m - N.a)) / (N.i * N.b - N.d), Y / N.b, div_mul_cancel₀ _ di.ne', by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · linarith [L.i1]
  · refine nonneg_of_mul_nonneg_right (a := N.b) ?_ b0
    linarith [L.L0, mul_nonneg di.le (sub_nonneg.2 mb)]
  · linarith [congrArg (N.H * ·) hX]
  · linarith [congrArg ((1 - N.c - N.k) * ·) hX]
  · have : N.b * ((N.b * (1 - N.f) + N.d * (N.m - N.a)) / (N.i * N.b - N.d) * (Y / N.b)) = (N.b * (1 - N.f) + N.d * (N.m - N.a)) / (N.i * N.b - N.d) * Y := by rw [mul_left_comm, hX]
    rw [this]
    linarith [mul_nonpos_of_nonpos_of_nonneg M0 Y0.le, L.a0]
  · linarith [congrArg (N.k * (1 - N.s0) * ·) hX]

/-- What is left of the case `Nums.LowFCorner`: `b s0 < m`, `J_ringAndQuadrilateral` fails, and `J_pentagon` fails, by one inequality each. -/
def Nums.CornerLeft (N : Nums) : Prop :=
  N.b * N.s0 < N.m ∧ N.H * ((N.m - N.b * N.s1) * (N.c * (1 - N.i) + N.d * (1 - N.J))) ≤ (N.m - N.b * N.s0) * (N.k * N.d + N.f * N.c) ∧
    N.k * N.J * (1 - N.s0) * (N.b - N.m) ≤ ((1 - N.J) * (N.m - N.b * N.s0) + (N.c + N.k) * (N.b - N.m) * N.s0) * (N.c + N.k - 1)

/-- The hypotheses of `Nums.LowFCorner`, and that the solid is not locally Rupert, give `Nums.CornerLeft`. -/
theorem lowFCorner_left {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : ¬ Loc x) (A : N.AltA) (K : 0 < N.K) (fd : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k))
    (g : 1 < (N.b * N.J + N.c) * N.s0) (bs : N.b * N.s1 < 1) (H0 : 0 < N.H) (ck : 1 < N.c + N.k)
    (wall : (N.d * (N.a - N.m) - N.b * (1 - N.f)) * ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) < N.a * N.k * (N.i * N.b - N.d))
    (P : N.b * (1 - N.f) + N.d * (N.m - N.a) ≤ 0) : N.CornerLeft := by
  have q := not_lt.1 fun q => h (J_ringAndQuadrilateral R L A K fd ck.le H0 wall.le q)
  have up : N.b * N.s0 < N.m := by
    by_contra! u
    have h1 : 0 < N.H * ((N.m - N.b * N.s1) * (N.c * (1 - N.i) + N.d * (1 - N.J))) :=
      mul_pos H0 (mul_pos (sub_pos.2 L.mb) (add_pos (mul_pos L.c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1))))
    linarith [mul_nonneg (sub_nonneg.2 u) (add_pos (mul_pos L.k0 L.d0) (mul_pos L.f0 L.c0)).le]
  exact ⟨up, q, not_lt.1 fun t => h (J_pentagon R L (pentagon_of_corner L A K fd g ck bs H0 P (noOne R L h).1 ((noTwo R L h).D A K) up t))⟩

/-- The hypotheses of the corner case. -/
def Nums.LowFCorner : Nums → Prop := fun ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ =>
    ((1 - b) * k + m * (1 - J - c) < 0 ∧ 1 - c - k + J * (m - b) < 0 ∧ b * s0 ≤ H + m ∧ b * (J + c + k - 1) < c * (a - 1 + b - m)) ∧ 0 < b * (1 - i) - d * (a - 1) ∧ k < J * m ∧ J * (f - d) ≤ (1 - i) * (1 - c - k) ∧ 1 ≤ J + c ∧
      1 < (b * J + c) * s0 ∧ J + k < 1 ∧ c < 1 ∧ b * s1 < 1 ∧ 0 < H ∧
      (1 < c + k ∧ (d * (a - m) - b * (1 - f)) * ((b - 1) * k - m * (1 - J - c)) < a * k * (i * b - d) ∧
          (0 < (b * (1 - f) + d * (m - a)) * (b * J - (1 - c)) + (i * b - d) * (b * k + (a - m) * (1 - c)) →
            b ^ 2 * ((c * s1 - (1 - J - k)) * (1 - s1 + (c * s1 - (1 - J - k)))) ≤ c * (1 - c) * ((1 + m - b * s1) * (a - 1 - m + b * s1)) ∧
              (c * s1 - (1 - J - k)) * (1 - s1 + (c * s1 - (1 - J - k))) ≤ c * (1 - c) * (s1 * (1 - s1)))) ∧
      b * (1 - f) + d * (m - a) ≤ 0

/-- **The case `Nums.LowFCorner` may assume `Nums.CornerLeft`.** -/
theorem lowFCorner_of_left (h : JLeafAT fun N => N.LowFCorner ∧ N.CornerLeft) : JLeafAT Nums.LowFCorner :=
  fun y U V N R L ⟨p0, p1, p2, p3, p4, p5, q⟩ => Classical.byContradiction fun hR =>
    have ⟨A, K, _, fd, _, g, _, _, bs, H0, ⟨ck, wall, _⟩, P⟩ := q
    hR (h y U V N R L ⟨p0, p1, p2, p3, p4, p5, q, lowFCorner_left R L (fun l => hR (Loc.rup l)) A K fd g bs H0 ck wall P⟩)

/-- What is left is not empty: these numbers satisfy the label, the piece and `Nums.CornerLeft`. -/
example : ∃ N : Nums, N.Label ∧ N.LowFCorner ∧ N.CornerLeft :=
  ⟨⟨(878/5), (928/5), (701/4), (1/122), (447/424), (510/511), (178/195), (31/32), (21/256), (19386379805/19398720992), (86039617/14549040744), (310641745/57879126312)⟩, by constructor <;> norm_num, by norm_num [Nums.LowFCorner], by norm_num [Nums.CornerLeft]⟩

end MinimalityExtra.PentagonalBipyramid
