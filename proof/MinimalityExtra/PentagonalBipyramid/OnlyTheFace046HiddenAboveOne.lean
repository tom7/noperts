module

public import MinimalityExtra.PentagonalBipyramid.OnlyTheFace046HiddenInTheMirrorNumbering
public import MinimalityExtra.PentagonalBipyramid.FaceForms
public import MinimalityExtra.BipyramidWithTwoHeightTestsAtAShortEdge
public import MinimalityExtra.TiedSides

@[expose] public section

/-!
# Only the face `046` hidden, `b J + c > 1`

As in `OnlyTheFace046HiddenInTheMirrorNumbering`, by the sign of `A3 = c (a - 1 - m) - b (J + k - 1)`. `A3 > 0`: a height test at a short edge.
`A3 = 0`: a ring vertex in the plane of the apexes. `A3 < 0`: the quadrilateral in the mirrored numbering, a view along an apex edge, two mirror
labels, or (`X4 = 0`) a side parallel to a face.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.RingAndQuadrilateral
open MinimalityExtra.SweepThroughAFace

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

namespace LoneHiddenFace

/-- **`A3 > 0`**: the height test at the short edge. -/
private theorem tall (R : N.Ring x U V) (L : N.Label) (F : Facts N) (K : 0 < N.K) (km : N.J * N.m < N.k) (g : 1 < N.b * N.J + N.c)
    (e : 1 + N.d < N.i + N.f) (A3 : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m)) : Loc x := by
  have j0 : 0 < 1 - N.i := by linarith [L.iJ, L.J1]
  have J0 : 0 < 1 - N.J := by linarith [L.J1]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (1 - N.i) * r = N.f - N.d * N.s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  have eR : (1 - N.J) * r = N.k + N.c * N.s1 := by
    have h : (1 - N.i) * ((1 - N.J) * r - (N.k + N.c * N.s1)) = 0 := by linear_combination (1 - N.J) * hr - L.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  have r1 : 1 < r := by
    have : (1 - N.J) * 1 < (1 - N.J) * r := by linarith [L.R1]
    exact lt_of_mul_lt_mul_left this J0.le
  have bs : N.b * N.s1 ≤ r := by
    have := mul_le_mul_of_nonneg_right F.b1 L.s10.le
    linarith [L.s11]
  have w : N.m - N.b * N.s1 < N.a - 1 := by
    have h1 : 0 < N.b * (1 - N.J) * (r - 1) := mul_pos (mul_pos L.b0 J0) (by linarith)
    have h2 : N.c * (N.a - 1 - (N.m - N.b * N.s1)) - N.b * (1 - N.J) * (r - 1) =
        N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1) := by linear_combination (-N.b) * eR
    have h3 : 0 < N.c * (N.a - 1 - (N.m - N.b * N.s1)) := by linarith
    linarith [pos_of_mul_pos_right h3 L.c0.le]
  have fd : (1 - N.i) * (1 - N.c - N.k) < N.J * (N.f - N.d) := by
    have h1 : (1 - N.i) * (1 - N.c - N.k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos j0.le (by linarith [F.ck])
    have h2 : 0 < N.J * (N.f - N.d) := mul_pos (L.i0.trans L.iJ) (by linarith [L.iJ, L.J1])
    linarith
  have test : (N.m - N.b * N.s1) * (1 - N.i + N.d) ≤ (N.a - 1) * N.f :=
    mul_le_mul w.le (by linarith) (by linarith [L.d0]) (by linarith [F.a1])
  unfold Nums.K at K
  exact bipyramidWithAHeightTestAtAShortEdgeIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 r
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.es hr L.s10 L.mb bs km F.Jc g.le
    (by linarith) (by linarith) fd test

/-- **`X4 = 0`, `S0 > 0`, `A3 ≤ 0`**: the side `23` is parallel to the face `045`. -/
private theorem parallelSide (R : N.Ring x U V) (L : N.Label) (F : Facts N) (g : 1 < N.b * N.J + N.c)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) = 0) (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (S0 : N.b * N.s0 < N.H + N.m)
    (A3 : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1)) : Loc x := by
  have j0 : 0 < 1 - N.J := by linarith [L.J1]
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have a0 : N.a ≠ 0 := L.a0.ne'
  have k0 : N.k ≠ 0 := L.k0.ne'
  have J0' : N.J ≠ 0 := J0.ne'
  have B0 : N.b ≠ 0 := L.b0.ne'
  obtain ⟨F4, hF⟩ : ∃ z : ℝ, z * N.k = 1 - N.J - N.c := ⟨_, div_mul_cancel₀ _ k0⟩
  obtain ⟨I, hI⟩ : ∃ z : ℝ, z * N.J = 1 - N.c - N.k := ⟨_, div_mul_cancel₀ _ J0'⟩
  obtain ⟨r, hR⟩ : ∃ r : ℝ, r * (1 - N.J) = N.c * N.s1 + N.k := ⟨_, div_mul_cancel₀ _ j0.ne'⟩
  have r1 : 1 < r := by
    have : 1 * (1 - N.J) < r * (1 - N.J) := by linarith [L.R1]
    exact lt_of_mul_lt_mul_right this j0.le
  have h2 : x 2 - x 3 = view x (1 / N.a) (-N.b / N.a) (N.m / N.a) := by
    have := from_three R 2
    simpa [cp, ce, cg] using this
  have h32 : x 3 - x 2 = view x (-(1 / N.a)) (-(-N.b / N.a)) (-(N.m / N.a)) := by
    rw [← neg_sub (x 2) (x 3), h2]; unfold view; module
  have U4 : ⟪U 4, x 3 - x 2⟫ = 0 := by
    obtain ⟨t, -, h⟩ := f4 R hF
    have z : 1 - N.b + F4 * N.m = 0 := by
      have : N.k * (1 - N.b + F4 * N.m) = 0 := by linear_combination X + N.m * hF
      exact (mul_eq_zero.1 this).resolve_left k0
    rw [h32, h]
    dsimp only
    rw [show (1 : ℝ) * -(1 / N.a) + 1 * -(-N.b / N.a) + F4 * -(N.m / N.a) = -(1 - N.b + F4 * N.m) / N.a by ring, z]
    simp
  have V4 : 0 < ⟪V 4, x 3 - x 2⟫ := by
    rw [h32]
    refine form_pos (g4 R hI) ?_
    have y : I - N.b + N.m < 0 := by
      have : N.J * (I - N.b + N.m) < 0 := by
        have e : N.J * (I - N.b + N.m) = 1 - N.c - N.k + N.J * (N.m - N.b) := by linear_combination hI
        linarith
      exact neg_of_mul_neg_right this J0.le
    rw [show I * -(1 / N.a) + 1 * -(-N.b / N.a) + 1 * -(N.m / N.a) = -(I - N.b + N.m) / N.a by ring]
    exact div_pos (by linarith) L.a0
  have U0 : ⟪U 0, x 3 - x 2⟫ < 0 := by
    rw [h32]
    refine form_neg (f0 R L.es hR) ?_
    have : 0 < r - N.s1 * N.b + N.m := by
      have := mul_le_mul_of_nonneg_left F.b1 L.s10.le
      linarith [L.s11, L.m0]
    rw [show r * -(1 / N.a) + N.s1 * -(-N.b / N.a) + 1 * -(N.m / N.a) = -((r - N.s1 * N.b + N.m) / N.a) by ring]
    exact neg_neg_of_pos (div_pos this L.a0)
  have V0 : ⟪V 0, x 3 - x 2⟫ < 0 := by
    rw [h32]
    refine form_neg (g0 R L.e1 L.e2) ?_
    rw [show N.H * -(1 / N.a) + N.s0 * -(-N.b / N.a) + 1 * -(N.m / N.a) = -((N.H + N.m - N.b * N.s0) / N.a) by ring]
    exact neg_neg_of_pos (div_pos (by linarith) L.a0)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = N.b * (N.J + N.k - 1) + N.c * (1 + N.m) := ⟨_, rfl⟩
  have ac : N.a * N.c ≤ q := by rw [hq]; linarith
  have q0 : 0 < q := (mul_pos L.a0 L.c0).trans_le ac
  have q0' : q ≠ 0 := q0.ne'
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ * q = N.a * N.c := ⟨_, div_mul_cancel₀ _ q0'⟩
  have τ0 : 0 ≤ τ := by
    have : 0 ≤ τ * q := hτ ▸ (mul_pos L.a0 L.c0).le
    exact nonneg_of_mul_nonneg_left this q0
  have τ1 : τ ≤ 1 := by
    have : τ * q ≤ 1 * q := by rw [hτ, one_mul]; exact ac
    exact le_of_mul_le_mul_right this q0
  have hσ : Function.Injective (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) := by decide
  have e1 : ({0, 1, 5} : Finset (Fin 7)).image (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) = {0, 4, 5} ∧ ({1, 2, 5} : Finset (Fin 7)).image (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) = {3, 4, 5} ∧
      ({2, 3, 5} : Finset (Fin 7)).image (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) = {2, 3, 5} ∧ ({3, 4, 5} : Finset (Fin 7)).image (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) = {1, 2, 5} ∧
      ({0, 4, 5} : Finset (Fin 7)).image (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) = {0, 1, 5} := by decide
  have e2 : ({0, 1, 6} : Finset (Fin 7)).image (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) = {0, 4, 6} ∧ ({1, 2, 6} : Finset (Fin 7)).image (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) = {3, 4, 6} ∧
      ({2, 3, 6} : Finset (Fin 7)).image (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) = {2, 3, 6} ∧ ({3, 4, 6} : Finset (Fin 7)).image (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) = {1, 2, 6} ∧
      ({0, 4, 6} : Finset (Fin 7)).image (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) = {0, 1, 6} := by decide
  have P : ∀ {s : Finset (Fin 7)} {n : ℝ³} (s' : Finset (Fin 7)), IsOuterNormal x s n → s'.image (![0, 4, 3, 2, 1, 5, 6] : Fin 7 → Fin 7) = s →
      IsOuterNormal (fun j => x (![0, 4, 3, 2, 1, 5, 6] j)) s' n := by
    intro s n s' h e i hi j
    have m : ![0, 4, 3, 2, 1, 5, 6] i ∈ s := e ▸ mem_image_of_mem _ hi
    refine ⟨fun hj => (h _ m _).1 (e ▸ mem_image_of_mem _ hj), fun hj => (h _ m _).2 fun c => hj ?_⟩
    rw [← e, hσ.mem_finset_image] at c
    exact c
  refine Loc.of_comp hσ (bipyramidWithASideParallelToOneFaceIsLocallyRupert _ ![U 4, U 3, U 2, U 1, U 0] ![V 4, V 3, V 2, V 1, V 0]
    (1 - τ) (N.J + N.c / N.b) (N.k + N.c * N.m / N.b)
    (P _ R.a4 e1.1) (P _ R.a3 e1.2.1) (P _ R.a2 e1.2.2.1) (P _ R.a1 e1.2.2.2.1) (P _ R.a0 e1.2.2.2.2)
    (P _ R.b4 e2.1) (P _ R.b3 e2.2.1) (P _ R.b2 e2.2.2.1) (P _ R.b1 e2.2.2.2.1) (P _ R.b0 e2.2.2.2.2)
    U4 V4 U0 V0 (by linarith) (by linarith) ?_ ?_)
  · have c1 : x (![0, 4, 3, 2, 1, 5, 6] 0) = x 0 := rfl
    have c2 : x (![0, 4, 3, 2, 1, 5, 6] 2) = x 3 := rfl
    have c3 : x (![0, 4, 3, 2, 1, 5, 6] 3) = x 2 := rfl
    have c5 : x (![0, 4, 3, 2, 1, 5, 6] 5) = x 5 := rfl
    have c6 : x (![0, 4, 3, 2, 1, 5, 6] 6) = x 6 := rfl
    have M : ∀ s : Fin 7, x s - (x 2 + (1 - τ) • (x 3 - x 2)) = (x s - x 3) - τ • (x 2 - x 3) := fun s => by module
    simp only [c1, c2, c3, c5, c6]
    have k1 : (N.J + N.c / N.b + (N.k + N.c * N.m / N.b) - 1) * (τ / N.a) = N.c / N.b := by
      have e : N.J + N.c / N.b + (N.k + N.c * N.m / N.b) - 1 = q / N.b := by rw [hq]; field_simp; ring
      rw [e]; field_simp; linear_combination hτ
    have k2 : N.b * (N.c / N.b) = N.c := mul_div_cancel₀ _ B0
    have q1 : N.J - τ * (1 / N.a) = (N.J + N.c / N.b) * (1 - τ * (1 / N.a)) + (N.k + N.c * N.m / N.b) * (0 - τ * (1 / N.a)) := by
      linear_combination k1
    have q2 : N.c - τ * (-N.b / N.a) = (N.J + N.c / N.b) * (0 - τ * (-N.b / N.a)) + (N.k + N.c * N.m / N.b) * (0 - τ * (-N.b / N.a)) := by
      linear_combination (-N.b) * k1 - k2
    have q3 : N.k - τ * (N.m / N.a) = (N.J + N.c / N.b) * (0 - τ * (N.m / N.a)) + (N.k + N.c * N.m / N.b) * (1 - τ * (N.m / N.a)) := by
      linear_combination N.m * k1
    have v0 : x 0 - x 3 = view x N.J N.c N.k := by rw [R.hA]; rfl
    have v5 : x 5 - x 3 = view x 1 0 0 := by unfold view; module
    have v6 : x 6 - x 3 = view x 0 0 1 := by unfold view; module
    have lin : ∀ p e g : ℝ, view x p e g - τ • view x (1 / N.a) (-N.b / N.a) (N.m / N.a) =
        view x (p - τ * (1 / N.a)) (e - τ * (-N.b / N.a)) (g - τ * (N.m / N.a)) := fun p e g => by unfold view; module
    have lin2 : ∀ α' β' p e g p' e' g' : ℝ, α' • view x p e g + β' • view x p' e' g' = view x (α' * p + β' * p') (α' * e + β' * e') (α' * g + β' * g') :=
      fun _ _ _ _ _ _ _ _ => by unfold view; module
    rw [M 0, M 5, M 6, h2, v0, v5, v6, lin, lin, lin, lin2, ← q1, ← q2, ← q3]
  · have : 1 - N.J < N.c / N.b := by
      rw [lt_div_iff₀ L.b0]
      have := mul_le_mul_of_nonneg_left F.b1 J0.le
      linarith [F.b1]
    linarith

set_option maxHeartbeats 2000000 in
/-- **`A3 < 0`, `LA ≤ 0`, `V ≤ 0`, `E1 ≤ 0`**: a view along an apex edge. -/
private theorem alongEdge (R : N.Ring x U V) (L : N.Label) (F : Facts N) (g : 1 < N.b * N.J + N.c) (e : 1 + N.d < N.i + N.f)
    (X : 0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c)) (A3 : N.c * (N.a - 1 - N.m) < N.b * (N.J + N.k - 1))
    (M v : ℝ) (hM : M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a)) (hv : v * N.b = M + N.m - N.a)
    (LA : N.J * M + N.k - (1 - N.c) * v ≤ 0)
    (Vs : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) + (N.J + N.c - 1) * (N.H + N.m - N.b * N.s0) ≤ 0)
    (E1 : (N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d) ≤ 0) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have j0 : 0 < 1 - N.J := by linarith [L.J1]
  have a1 := F.a1
  have b1 := F.b1
  have s01 := F.s01
  have a0 : N.a ≠ 0 := L.a0.ne'
  have k0 : N.k ≠ 0 := L.k0.ne'
  have J0' : N.J ≠ 0 := J0.ne'
  have B0 : N.b ≠ 0 := L.b0.ne'
  have A0 : 0 < N.J + N.c - 1 := by
    have := mul_le_mul_of_nonneg_right b1 J0.le
    linarith
  have H1 : N.H < 1 := by
    have h1 := mul_pos L.c0 (L.s10.trans L.s01)
    have : N.J * N.H < N.J * 1 := by
      have := mul_lt_mul_of_pos_left L.s01 L.c0
      linarith [L.e1, L.R1]
    exact lt_of_mul_lt_mul_left this J0.le
  have D0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  obtain ⟨F4, hF⟩ : ∃ z : ℝ, z * N.k = 1 - N.J - N.c := ⟨_, div_mul_cancel₀ _ k0⟩
  obtain ⟨I, hI⟩ : ∃ z : ℝ, z * N.J = 1 - N.c - N.k := ⟨_, div_mul_cancel₀ _ J0'⟩
  obtain ⟨r, hR⟩ : ∃ r : ℝ, r * (1 - N.J) = N.c * N.s1 + N.k := ⟨_, div_mul_cancel₀ _ j0.ne'⟩
  obtain ⟨G, hG⟩ : ∃ z : ℝ, z * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) := ⟨_, div_mul_cancel₀ _ D0.ne'⟩
  obtain ⟨u, hu⟩ : ∃ z : ℝ, z * N.b = N.m * G + 1 - N.a := ⟨_, div_mul_cancel₀ _ B0⟩
  have F0 : F4 < 0 := by
    have : F4 * N.k < 0 := by linarith
    exact neg_of_mul_neg_left this L.k0.le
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
    have h1 := mul_neg_of_neg_of_pos F0 L.f0
    have : N.i < 1 := L.iJ.trans L.J1
    linarith [L.d0]
  have βF : F4 ≤ β := by
    have h : N.k * (β - F4) = -((N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d)) := by
      rw [hβ]; linear_combination (N.f - 1) * hF
    have : 0 ≤ N.k * (β - F4) := by linarith
    linarith [nonneg_of_mul_nonneg_right this L.k0]
  have vneg : v < 0 := by
    have am : 0 < N.a - N.m := by linarith [F.mb]
    have h : N.J * M + N.k - (1 - N.c) * v = N.J * (N.a - N.m) + N.k + (N.b * N.J + N.c - 1) * v := by
      have : M = v * N.b + N.a - N.m := by linarith
      rw [this]; ring
    have h1 : (N.b * N.J + N.c - 1) * v < 0 := by
      have := mul_pos J0 am
      linarith [L.k0]
    exact neg_of_mul_neg_right h1 (by linarith)
  -- the direction `w₀`
  obtain ⟨wx, hx⟩ : ∃ z : ℝ, z = (1 - β) * (0 - N.i) + (β - F4) * (N.J - N.i) := ⟨_, rfl⟩
  obtain ⟨wy, hy⟩ : ∃ z : ℝ, z = (1 - β) * N.d + (β - F4) * (N.c + N.d) := ⟨_, rfl⟩
  obtain ⟨wz, hz⟩ : ∃ z : ℝ, z = (1 - β) * (1 - N.f) + (β - F4) * (N.k - N.f) := ⟨_, rfl⟩
  have wx0 : wx < 0 := by
    have h : wx = -(N.i * (1 - N.J) + N.J * N.d) * 1 + F4 * (N.J * (N.f - 1) + N.i) := by rw [hx, hβ]; ring
    have h1 : 0 < N.J * (N.f - 1) + N.i := by
      have h2 := mul_lt_mul_of_pos_left (show N.d - N.i < N.f - 1 by linarith) J0
      linarith [mul_pos L.i0 j0, mul_pos J0 L.d0]
    linarith [mul_neg_of_neg_of_pos F0 h1, mul_pos L.i0 j0, mul_pos J0 L.d0]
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
    have := mul_neg_of_neg_of_pos F0 (L.s10.trans L.s01)
    linarith
  have cz : wz * (1 - F4 * N.s0) = wx * (N.s0 - N.H) := by linear_combination W0 - N.s0 * W4
  have cy : wy * (1 - F4 * N.s0) = -wx * (1 - N.H * F4) := by linear_combination (1 - F4 * N.s0) * W4 - F4 * cz
  -- the two rows that can be tied
  have V2w : 0 ≤ (-1) * wx + (-(1 / N.b)) * wy + 0 * wz := by
    have h : ((-1) * wx + (-(1 / N.b)) * wy + 0 * wz) * (N.b * N.k * (1 - F4 * N.s0)) =
        wx * ((1 - N.b) * N.k + N.m * (1 - N.J - N.c) + (N.J + N.c - 1) * (N.H + N.m - N.b * N.s0)) := by
      field_simp
      linear_combination (-N.k) * cy + wx * (N.b * N.s0 - N.H) * hF
    have := h ▸ mul_nonneg_of_nonpos_of_nonpos wx0.le Vs
    exact nonneg_of_mul_nonneg_left this (mul_pos (mul_pos L.b0 L.k0) Fs)
  have U2w : 0 ≤ 0 * wx + (-(N.m / N.b)) * wy + (-1) * wz := by
    have h : (0 * wx + (-(N.m / N.b)) * wy + (-1) * wz) * (N.b * N.k * (1 - F4 * N.s0)) =
        (-wx) * (N.b * N.k * (N.s0 - N.H) - N.m * (N.k + (N.J + N.c - 1) * N.H)) := by
      field_simp
      linear_combination (-(N.m * N.k)) * cy - N.b * N.k * cz - wx * N.m * N.H * hF
    have q : 0 ≤ N.b * N.k * (N.s0 - N.H) - N.m * (N.k + (N.J + N.c - 1) * N.H) := by
      rcases le_or_gt (N.k + (N.J + N.c - 1) * N.H) 0 with c | c
      · have H0 : N.H < 0 := by
          have : (N.J + N.c - 1) * N.H < 0 := by linarith [L.k0]
          exact neg_of_mul_neg_right this A0.le
        have h1 := mul_nonneg (mul_pos L.b0 L.k0).le (show 0 ≤ N.s0 - N.H by linarith [L.s10, L.s01])
        have h2 := mul_nonpos_of_nonneg_of_nonpos L.m0.le c
        linarith
      · have h1 : (N.J + N.c - 1) * N.m * (N.k + (N.J + N.c - 1) * N.H) ≤ (1 - N.b) * N.k * (N.k + (N.J + N.c - 1) * N.H) :=
          mul_le_mul_of_nonneg_right (by linarith) c.le
        have h2 : (1 - N.b) * N.k ≤ (N.J + N.c - 1) * (N.b * N.s0 - N.H) := by
          have h3 := mul_nonneg A0.le L.m0.le
          linarith
        have h4 := mul_le_mul_of_nonneg_left h2 L.k0.le
        have : 0 ≤ (N.J + N.c - 1) * (N.b * N.k * (N.s0 - N.H) - N.m * (N.k + (N.J + N.c - 1) * N.H)) := by linarith
        exact nonneg_of_mul_nonneg_right this A0
    have := h ▸ mul_nonneg (show 0 ≤ -wx by linarith) q
    exact nonneg_of_mul_nonneg_left this (mul_pos (mul_pos L.b0 L.k0) Fs)
  -- the rows at `Q - B`
  have QV2 : 0 < N.i - N.d / N.b := by
    rw [sub_pos, div_lt_iff₀ L.b0]; exact L.di
  have QU2 : β = F4 → 0 < N.f - 1 - N.m * N.d / N.b := by
    intro h
    have e1 : (N.J + N.c - 1) * (N.f - 1) = N.k * (N.i - N.d) := by
      rw [hβ] at h
      linear_combination (-N.k) * h + (N.f - 1) * hF
    have b2 : N.b < 1 := by
      rcases b1.lt_or_eq with q | q
      · exact q
      rw [q] at X
      linarith [mul_pos L.m0 A0]
    have id : 0 < N.i - N.d := by
      have := mul_lt_mul_of_pos_left b2 L.i0
      linarith [L.di]
    have h1 : N.m * (N.J + N.c - 1) ≤ (1 - N.b) * N.k := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 id.le
    have h3 : (1 - N.b) * N.m * N.d < (1 - N.b) * (N.f - 1) * N.b := by
      have h4 : (1 - N.b) * (N.f - 1) * (N.J + N.c - 1) = (1 - N.b) * N.k * (N.i - N.d) := by linear_combination (1 - N.b) * e1
      have h5 : N.m * (N.i - N.d) ≤ (1 - N.b) * (N.f - 1) := by
        have : (N.J + N.c - 1) * (N.m * (N.i - N.d)) ≤ (N.J + N.c - 1) * ((1 - N.b) * (N.f - 1)) := by linarith
        exact le_of_mul_le_mul_left this A0
      have h6 : (1 - N.b) * N.d < N.b * (N.i - N.d) := by linarith [L.di]
      have h7 := mul_lt_mul_of_pos_left h6 L.m0
      have h8 := mul_le_mul_of_nonneg_right h5 L.b0.le
      linarith
    have h9 : N.m * N.d < (N.f - 1) * N.b := by
      have : (1 - N.b) * (N.m * N.d) < (1 - N.b) * ((N.f - 1) * N.b) := by linarith
      exact lt_of_mul_lt_mul_left this (by linarith)
    rw [sub_pos, div_lt_iff₀ L.b0]; exact h9
  -- the direction `u`
  have H1' : 0 < 1 - N.H := by linarith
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
        refine V2w.trans_eq ?_
        rw [← q1, ← q2, ← q3]; ring
      · refine nonneg_of_mul_nonneg_left (b := β - F4) ?_ c0
        refine U2w.trans_eq ?_
        rw [← q1, ← q2, ← q3]; ring
    · have P := QU2 c.symm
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
        (0 < (-1) * wx + (-(1 / N.b)) * wy + 0 * wz ∨ 0 < (-(1 / N.b)) * dy) →
        (0 < 0 * wx + (-(N.m / N.b)) * wy + (-1) * wz ∨ 0 < (-(N.m / N.b)) * dy - dz) →
        ∃ px py pz : ℝ, M * px + v * py + 1 * pz < 0 ∧ 1 * px + u * py + G * pz < 0 ∧ N.H * px + N.s0 * py + 1 * pz < 0 ∧
          r * px + N.s1 * py + 1 * pz < 0 ∧ 0 < I * px + 1 * py + 1 * pz ∧ 0 < 1 * px + 1 * py + F4 * pz ∧
          0 < (-1) * px + (-(1 / N.b)) * py + 0 * pz ∧ 0 < 0 * px + (-(N.m / N.b)) * py + (-1) * pz := by
      intro dy dz h0 h4 h1 h2 h3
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
      have E7 := ev (α := (-1) * wx + (-(1 / N.b)) * wy + 0 * wz) (β' := (-(1 / N.b)) * dy) (by
        rcases h2 with h | h
        · exact .inl h
        rcases V2w.lt_or_eq with q | q
        · exact .inl q
        · exact .inr ⟨q.symm, h⟩)
      have E8 := ev (α := 0 * wx + (-(N.m / N.b)) * wy + (-1) * wz) (β' := (-(N.m / N.b)) * dy - dz) (by
        rcases h3 with h | h
        · exact .inl h
        rcases U2w.lt_or_eq with q | q
        · exact .inl q
        · exact .inr ⟨q.symm, h⟩)
      obtain ⟨ε, c1, c2, c3, c4, c5, c6, c7, c8⟩ := (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and (E7.and E8))))))).exists
      exact ⟨wx, wy + dy * ε, wz + dz * ε, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
    have delta : ∀ p q : ℝ, ∃ dy dz : ℝ, dy * (1 - F4 * N.s0) = q + F4 * p ∧ N.s0 * dy + dz = -p ∧ dy + F4 * dz = q := by
      intro p q
      obtain ⟨dy, h⟩ : ∃ z : ℝ, z * (1 - F4 * N.s0) = q + F4 * p := ⟨_, div_mul_cancel₀ _ Fs.ne'⟩
      exact ⟨dy, -p - N.s0 * dy, h, by ring, by linear_combination h⟩
    rcases βF.lt_or_eq with c | c
    · have V1s : M * wx + v * wy + 1 * wz < 0 := V1w ▸ mul_neg_of_pos_of_neg (sub_pos.2 c) V1A
      have mb : 0 < 1 - F4 * (N.m / N.b) := by
        have := mul_neg_of_neg_of_pos F0 (div_pos L.m0 L.b0)
        linarith
      obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ 0 < -F4 + (-1) * η ∧ 0 < (1 - F4 * (N.m / N.b)) + (N.s0 - N.m / N.b) * η := by
        have A := small (-F4) (-1) (by linarith)
        have B := small _ (N.s0 - N.m / N.b) mb
        obtain ⟨η, a, b, c⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and (A.and B)).exists
        exact ⟨η, a, b, c⟩
      obtain ⟨dy, dz, h, p, q⟩ := delta 1 η
      have dy0 : dy < 0 := by
        have : dy * (1 - F4 * N.s0) < 0 := by linarith
        exact neg_of_mul_neg_left this Fs.le
      refine next dy dz (by linarith) (by linarith) (.inl V1s) (.inr ?_) (.inr ?_)
      · exact mul_pos_of_neg_of_neg (neg_neg_of_pos (one_div_pos.2 L.b0)) dy0
      · have e : ((-(N.m / N.b)) * dy - dz) * (1 - F4 * N.s0) = (1 - F4 * (N.m / N.b)) + (N.s0 - N.m / N.b) * η := by
          have hz : dz = -1 - N.s0 * dy := by linarith
          rw [hz]; linear_combination (N.s0 - N.m / N.b) * h
        exact pos_of_mul_pos_left (e ▸ η2) Fs.le
    · have P := QU2 c.symm
      have vs : v < N.s0 := by
        -- `V 1` lies in the span of `V 0` and `U 4`
        have z : 1 - M * N.i + v * N.d - N.f = 0 := by
          have : N.b * (1 - M * N.i + v * N.d - N.f) = 0 := by linear_combination N.d * hv - hM
          exact (mul_eq_zero.1 this).resolve_left B0
        obtain ⟨γ, hγ⟩ : ∃ z : ℝ, z * (1 - F4 * N.s0) = v - N.s0 := ⟨_, div_mul_cancel₀ _ Fs.ne'⟩
        have F1 : 0 < 1 - F4 := by linarith
        have MH : M = (1 - γ * F4) * N.H + γ := by
          have hb : N.i - N.d + F4 * N.f = F4 := by rw [← hβ, ← c]
          have D : (N.i - N.d * F4) ≠ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg F0.le L.d0.le
            exact (show 0 < N.i - N.d * F4 by linarith [L.i0]).ne'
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
        linarith
      obtain ⟨dy, dz, h, p, q⟩ := delta 0 1
      have dy0 : 0 < dy := by
        have : 0 < dy * (1 - F4 * N.s0) := by linarith
        exact pos_of_mul_pos_left this Fs.le
      have V1d : v * dy + 1 * dz < 0 := by
        have : v * dy + 1 * dz = (v - N.s0) * dy := by linear_combination p
        rw [this]; exact mul_neg_of_neg_of_pos (by linarith) dy0
      -- for `p = 0` the row of `V 0` is tied: move a little further
      obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ 0 < -(v * dy + 1 * dz) + (1 - (v - N.s0) * F4 / (1 - F4 * N.s0)) * η ∧
          0 < 1 + F4 * η := by
        have A := small _ (1 - (v - N.s0) * F4 / (1 - F4 * N.s0)) (neg_pos.2 V1d)
        have B := small 1 F4 one_pos
        obtain ⟨η, a, b, c⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and (A.and B)).exists
        exact ⟨η, a, b, c⟩
      obtain ⟨ey, ez, h', p', q'⟩ := delta η 1
      have ey0 : 0 < ey * (1 - F4 * N.s0) := by linarith
      have V1e : v * ey + 1 * ez < 0 := by
        have e : (v * ey + 1 * ez) = (v - N.s0) * ey - η := by linear_combination p'
        have e2 : ey = dy + F4 * η / (1 - F4 * N.s0) := by
          have hd : dy = 1 / (1 - F4 * N.s0) := by
            rw [eq_div_iff Fs.ne']; linear_combination h
          have he : ey = (1 + F4 * η) / (1 - F4 * N.s0) := by
            rw [eq_div_iff Fs.ne']; exact h'
          rw [hd, he]; ring
        have e3 : v * dy + 1 * dz = (v - N.s0) * dy := by linear_combination p
        have e4 : v * ey + 1 * ez = (v * dy + 1 * dz) - (1 - (v - N.s0) * F4 / (1 - F4 * N.s0)) * η := by
          rw [e, e3, e2]; ring
        linarith
      refine next ey ez (by linarith) (by linarith) (.inr V1e) (.inl ?_) (.inl ?_)
      · have : (-1) * wx + (-(1 / N.b)) * wy + 0 * wz = (1 - β) * (N.i - N.d / N.b) := by
          rw [hx, hy, ← c]; ring
        rw [this]; exact mul_pos (by linarith) QV2
      · have : 0 * wx + (-(N.m / N.b)) * wy + (-1) * wz = (1 - β) * (N.f - 1 - N.m * N.d / N.b) := by
          rw [hy, hz, ← c]; ring
        rw [this]; exact mul_pos (by linarith) P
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
    have am : 0 < N.a - N.m := by linarith [F.mb]
    have e : M = v * N.b + N.a - N.m := by linarith
    have h1 : 0 ≤ v * (N.b - 1) := mul_nonneg_of_nonpos_of_nonpos vneg.le (by linarith)
    have h2 : M - v = (N.a - N.m) + v * (N.b - 1) := by rw [e]; ring
    linarith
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
  have uU4 := upos FV2 V2w
  have uV4 := upos FU2 U2w
  refine Loc.of_comp hσ (bipyramidWithAViewAlongAnApexEdgeIsLocallyRupert _ ![V 1, V 0, V 4, V 3, V 2] ![U 1, U 0, U 4, U 3, U 2]
    (view x px py pz) n s
    (P _ R.b1 e1.1) (P _ R.b0 e1.2.1) (P _ R.b4 e1.2.2.1) (P _ R.b3 e1.2.2.2.1) (P _ R.b2 e1.2.2.2.2)
    (P _ R.a1 e2.1) (P _ R.a0 e2.2.1) (P _ R.a4 e2.2.2.1) (P _ R.a3 e2.2.2.2.1) (P _ R.a2 e2.2.2.2.2)
    ?_ m1 m2 m3 m4 m5 m6 m7 m8 n0 ?_ ?_ ?_ ?_ ?_ s0 ?_ ?_ ?_ ?_ ?_)
  · simpa only [c0, c1, c2, c5, c6] using o
  all_goals simp only [Matrix.cons_val]
  exacts [uU1, uV0, uU2, uU4, uV4, w4, w2, w2', last1, last2]

/-- **`Y4 < 0 ≤ X4`, `K > 0`, `b J + c > 1`.** -/
theorem J_beyondOne (R : N.Ring x U V) (L : N.Label) (K : 0 < N.K) (X : 0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c))
    (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (g : 1 < N.b * N.J + N.c) : Loc x := by
  by_contra h
  have F := facts R L h K X
  obtain ⟨b1, km⟩ := k_gt L F X g
  have e := e_pos R L h F b1
  have u := u_nonneg R L h F e km
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have bdj : N.d * (N.a - 1) ≤ N.b * (1 - N.i) := by
    have : 0 < N.b * (1 - N.i) - N.d * (N.a - 1) := K
    linarith
  rcases lt_trichotomy (N.c * (N.a - 1 - N.m)) (N.b * (N.J + N.k - 1)) with A3 | A3 | A3
  rotate_left
  · have Jm : N.J * N.m < N.b * N.J + N.c + N.k - 1 := by linarith
    exact h (bipyramidWithARingVertexInThePlaneOfTheApexesIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k
      R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 F.b1 g Jm bdj A3)
  · exact h (tall R L F K km g e A3)
  have M := mirror R L F X Y g A3 u e
  obtain ⟨Mv, hM⟩ : ∃ M : ℝ, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) :=
    ⟨_, div_mul_cancel₀ _ (sub_pos.2 L.di).ne'⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v * N.b = Mv + N.m - N.a := ⟨_, div_mul_cancel₀ _ L.b0.ne'⟩
  have j0 : 0 < 1 - N.i := by linarith [L.iJ, L.J1]
  have S0' : 0 < N.J + N.c + N.k - 1 := by linarith [F.ck]
  have D0 : 0 < (N.J + N.c - 1) * N.f + N.k * (1 - N.i + N.d) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [F.Jc]) L.f0.le) (mul_pos L.k0 (by linarith [L.d0]))
  have aS : 0 < N.a * (N.J + N.c + N.k - 1) := mul_pos L.a0 S0'
  have A0 : N.a ≠ 0 := L.a0.ne'
  have B0 : N.b ≠ 0 := L.b0.ne'
  have S' : N.J + N.c + N.k - 1 ≠ 0 := S0'.ne'
  have D' : (N.J + N.c - 1) * N.f + N.k * (1 - N.i + N.d) ≠ 0 := D0.ne'
  have ib : N.i * N.b - N.d ≠ 0 := (sub_pos.2 L.di).ne'
  have h1 : v * (N.i * N.b - N.d) = 1 - N.f + N.i * (N.m - N.a) := mul_left_cancel₀ B0 (by
    linear_combination (N.i * N.b - N.d) * hv + hM)
  have h2 : (N.J * Mv + N.k - (1 - N.c) * v) * (N.i * N.b - N.d) = N.J * (N.b * (1 - N.f) + N.d * (N.m - N.a)) + N.k * (N.i * N.b - N.d) -
      (1 - N.c) * (1 - N.f + N.i * (N.m - N.a)) := by linear_combination N.J * hM - (1 - N.c) * h1
  have key : (N.J + N.c + N.k - 1 + N.J * (N.a + N.b - N.m - 1)) / (N.a * (N.J + N.c + N.k - 1)) *
        ((N.J + N.c + N.k - 1) / ((N.J + N.c - 1) * N.f + N.k * (1 - N.i + N.d)) - 1) -
      (1 - (N.m * (N.J + N.c + N.k - 1) + N.k * (N.a + N.b - N.m - 1)) / (N.a * (N.J + N.c + N.k - 1))) *
        (((N.J + N.c + N.k - 1) * N.i - N.J * (N.i + N.f - 1 - N.d)) / ((N.J + N.c - 1) * N.f + N.k * (1 - N.i + N.d))) =
      (N.J * Mv + N.k - (1 - N.c) * v) * ((N.i * N.b - N.d) / (N.a * ((N.J + N.c - 1) * N.f + N.k * (1 - N.i + N.d)))) := by
    rw [← mul_div_assoc (N.J * Mv + N.k - (1 - N.c) * v), h2]; field_simp; ring
  have pos : 0 < (N.i * N.b - N.d) / (N.a * ((N.J + N.c - 1) * N.f + N.k * (1 - N.i + N.d))) := div_pos (sub_pos.2 L.di) (mul_pos L.a0 D0)
  rcases lt_or_ge 0 (N.J * Mv + N.k - (1 - N.c) * v) with LA | LA
  · refine h (side R M ?_ S0')
    linarith [mul_pos LA pos]
  have J1' : 0 < N.J + N.c - 1 := by
    have := mul_le_mul_of_nonneg_right F.b1 J0.le
    linarith
  rcases le_or_gt ((1 - N.b) * N.k + N.m * (1 - N.J - N.c) + (N.J + N.c - 1) * (N.H + N.m - N.b * N.s0)) 0 with Vs | Vs
  · have E1 : (N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d) ≤ 0 := by
      by_contra! E
      have bf : N.b + N.d * N.m < N.b * N.f := by
        by_contra! q
        have h1 := mul_le_mul_of_nonneg_left (show N.b * (N.f - 1) ≤ N.d * N.m by linarith) J1'.le
        have h2 := mul_le_mul_of_nonneg_left (show N.m * (N.J + N.c - 1) ≤ (1 - N.b) * N.k by linarith) L.d0.le
        have h3 := mul_lt_mul_of_pos_left E L.b0
        have h4 : N.k * (N.b * (N.i - N.d)) < N.k * ((1 - N.b) * N.d) := by linarith
        have h5 := lt_of_mul_lt_mul_left h4 L.k0.le
        linarith [L.di]
      have := (noTwo R L h).edge16 A3.le bf
      linarith
    exact h (alongEdge R L F g e X A3 Mv v hM hv LA Vs E1)
  have v0 : 1 - N.f ≤ N.i * (N.a - N.m) := by
    have am : 0 < N.a - N.m := by linarith [F.mb, F.a1, F.b1]
    have q : N.J * Mv + N.k - (1 - N.c) * v = N.J * (N.a - N.m) + N.k + (N.b * N.J + N.c - 1) * v := by
      have : Mv = v * N.b + N.a - N.m := by linarith
      rw [this]; ring
    have q1 : (N.b * N.J + N.c - 1) * v < 0 := by
      have := mul_pos J0 am
      linarith [L.k0]
    have vneg : v < 0 := neg_of_mul_neg_right q1 (by linarith)
    have := mul_neg_of_neg_of_pos vneg (sub_pos.2 L.di)
    linarith
  rcases X.lt_or_eq with X' | X'
  swap
  · have S0 : N.b * N.s0 < N.H + N.m := by
      have : 0 < (N.J + N.c - 1) * (N.H + N.m - N.b * N.s0) := by linarith
      linarith [pos_of_mul_pos_right this J1'.le]
    exact h (parallelSide R L F g X'.symm Y S0 A3.le)
  refine h (labels (s1 := (N.b * N.J + N.c - 1) / (N.b * N.J + N.c - N.b)) R L M u v0 e ?_ ?_ ?_ ?_ ?_)
  · rw [div_lt_div_iff₀ aS S0']
    have e12 : N.k * (N.a * (N.J + N.c + N.k - 1)) - (N.m * (N.J + N.c + N.k - 1) + N.k * (N.a + N.b - N.m - 1)) * (N.J + N.c + N.k - 1) =
        (N.J + N.c + N.k - 1) * ((1 - N.b) * N.k + N.m * (1 - N.J - N.c)) := by ring
    linarith [mul_pos S0' X']
  · have : 0 < N.b * N.J + N.c - N.b := by linarith [F.b1]
    have G' : N.b * N.J + N.c - N.b ≠ 0 := this.ne'
    field_simp
    ring
  · exact div_pos (by linarith) (by linarith [F.b1])
  · have G0 : 0 < N.b * N.J + N.c - N.b := by linarith [F.b1]
    rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos D0 G0) D0]
    have q : 0 < N.i * N.c + N.J * N.d := add_pos (mul_pos L.i0 L.c0) (mul_pos J0 L.d0)
    have e11 : ((N.J + N.c + N.k - 1) * N.i - N.J * (N.i + N.f - 1 - N.d)) * (N.b * N.J + N.c - N.b) -
        ((N.J + N.c + N.k - 1) * N.d + N.c * (N.i + N.f - 1 - N.d)) * (N.b * N.J + N.c - 1) =
        ((1 - N.b) * N.k + N.m * (1 - N.J - N.c) + (N.J + N.c - 1) * (N.H + N.m - N.b * N.s0)) * (N.i * N.c + N.J * N.d) := by
      linear_combination (N.J + N.c - 1) * (N.i * N.b - N.d) * L.e1 + (-(N.J * (N.b * N.J + N.c - N.b)) - N.c * (N.b * N.J + N.c - 1)) * L.e2
    have := mul_pos (mul_pos Vs q) D0
    rw [← e11] at this
    linarith
  · have := mul_nonpos_of_nonpos_of_nonneg LA pos.le
    linarith

end LoneHiddenFace

end MinimalityExtra.PentagonalBipyramid
