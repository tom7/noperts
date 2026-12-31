module

public import MinimalityExtra.PentagonalBipyramid.TwoHiddenFacesAndAVisibleOne
public import MinimalityExtra.PentagonalBipyramid.ViewNextToTheApexVertex
public import MinimalityExtra.PentagonalBipyramid.FaceForms
public import MinimalityExtra.EdgeShadowRules
public import MinimalityExtra.EdgeViewOfABipyramid
public import MinimalityExtra.PentagonAlongAnApexEdge
public import MinimalityExtra.StoppedWallShape
public import MinimalityExtra.BipyramidShortEdgeSharp
public import MinimalityExtra.PentagonalBipyramid.NarrowVertexNumbers

/-!
# A bipyramid over a pentagon with `K ≤ 0` and `c + k < 1`

The letters are those of `HasBipyramidNumbers`. Put `M = J d + i c`, `La = H M - c`, `K = b (1 - i) - d (a - 1)`,
`N (i b - d) = b (1 - f) - d (a - m)`, `I J = 1 - c - k`, `E2 = La (1 - s0) - (1 - H) (M s0 + J)`.

- `isLocallyRupert_of_narrow_vertex`: `I > 0`, `N > 0`.
- `isLocallyRupert_of_pentagon_shadow`: `f ≥ i m`, `N < a - m`, `m < b s0 < H + m`.
- `isLocallyRupert_of_stopped_wall`: `f < i m`, `N ≤ 0`, and two inequalities in the shape; `..._of_wall_sign`: `E2 ≤ 0`.
- `isLocallyRupert_of_short_edge`: `b (1 - k) (H + m - b s0) > c m H`.
- `remaining_cases`: what is left after all of these.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.RingAndQuadrilateral (f1 g1 g4 g0 form_pos form_neg from_three det_view cp ce cg)
open MinimalityExtra.SweepThroughAFace (view)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-! ## The inequalities in the letters -/

/-- `z La ≥ h J I`. -/
theorem wall_product {i d f J c k H s0 : ℝ} (H0 : 0 ≤ H) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (T : J * (f - d) ≤ (1 - i) * (1 - c - k)) : (1 - H) * (1 - c - k) ≤ (1 - s0) * (H * (J * d + i * c) - c) := by
  have e : J * (f - d) - (1 - i) * (1 - c - k) = J * (1 - H) - (1 - s0) * (J * d - (1 - i) * c) := by
    linear_combination J * e2 + (1 - i) * e1
  have h := mul_le_mul_of_nonneg_left (show J * (1 - H) ≤ (1 - s0) * (J * d - (1 - i) * c) by linarith) H0
  have e' : (1 - H) * (1 - c - k) = (1 - H) * (J * H - c * (1 - s0)) := by
    congr 1; linear_combination -e1
  rw [e']; linear_combination h

/-- `La > 0`. -/
theorem wall_pos {i d f J c k H s0 : ℝ} (H0 : 0 ≤ H) (H1 : H < 1) (s1 : s0 < 1) (ck : c + k < 1) (e1 : J * H + c * s0 + k = 1)
    (e2 : i * H - d * s0 + f = 1) (T : J * (f - d) ≤ (1 - i) * (1 - c - k)) : 0 < H * (J * d + i * c) - c := by
  have h := mul_pos (sub_pos.2 H1) (show 0 < 1 - c - k by linarith)
  exact pos_of_mul_pos_right (h.trans_le (wall_product H0 e1 e2 T)) (sub_pos.2 s1).le

/-- An identity for the fifth condition of the pentagon shadow. -/
theorem side_identity {a b m i d f J c k H s0 G u : ℝ} (b0 : b ≠ 0) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hu : u * b = m * G + 1 - a) :
    (b * f - d * m) * (J + c * u + (k - 1) * G)
      = (a - 1) * (H * (J * d + i * c) - c) + (b * J * (1 - H) + (b * s0 - m) * (J * d + i * c - c)) := by
  have hf : f = 1 - i * H + d * s0 := by linarith
  have hk : k = 1 - J * H - c * s0 := by linarith
  refine mul_left_cancel₀ b0 ?_
  subst hf hk
  linear_combination (c * (b * (1 - i * H + d * s0) - d * m)) * hu + (c * m - b * (1 - (1 - J * H - c * s0))) * hG

/-- `N ≤ 0` gives `f + i (a - m) > 1`, but for `m = a`, `f = 1`. -/
theorem tie_of_le {a b m i d f : ℝ} (b0 : 0 < b) (di : d < i * b) (am : m ≤ a) (n : b * (1 - f) ≤ d * (a - m))
    (l : f + i * (a - m) ≤ 1) : m = a ∧ f = 1 := by
  have h := mul_le_mul_of_nonneg_left (show i * (a - m) ≤ 1 - f by linarith) b0.le
  have h' : (i * b - d) * (a - m) ≤ 0 := by linear_combination h + n
  have am' : m = a := by
    rcases am.lt_or_eq with q | q
    · exact absurd h' (not_le.2 (mul_pos (sub_pos.2 di) (sub_pos.2 q)))
    · exact q
  refine ⟨am', le_antisymm ?_ ?_⟩
  · rw [am', sub_self, mul_zero] at l; linarith
  · rw [am', sub_self, mul_zero] at n
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right n b0)

/-! ## `N > 0` -/

/-- **`I > 0` and `N > 0`.** -/
theorem isLocallyRupert_of_narrow_vertex (R : N.Ring x U V) (L : N.Label) (nar : N.m ≤ N.a - 1 + N.b) (ck : N.c + N.k < 1)
    (n : N.d * (N.a - N.m) < N.b * (1 - N.f)) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  obtain ⟨Nv, hN⟩ : ∃ Nv, Nv * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 L.di).ne'⟩
  obtain ⟨v, hv⟩ : ∃ v, v * N.b = Nv + N.m - N.a := ⟨_, div_mul_cancel₀ _ b0.ne'⟩
  obtain ⟨I, hI⟩ : ∃ I, I * N.J = 1 - N.c - N.k := ⟨_, div_mul_cancel₀ _ L.J0.ne'⟩
  have N0 : 0 < Nv := by
    refine pos_of_mul_pos_left (b := N.i * N.b - N.d) ?_ (sub_pos.2 L.di).le
    rw [hN]; linarith
  have I0 : 0 < I := by
    refine pos_of_mul_pos_left (b := N.J) ?_ L.J0.le
    rw [hI]; linarith
  have p : x 5 - x 3 = view x 1 0 0 := by unfold view; module
  have q1 : 0 < ⟪V 1, x 5 - x 3⟫ := p ▸ form_pos (g1 R hN hv) (by linarith)
  have q4 : 0 < ⟪V 4, x 5 - x 3⟫ := p ▸ form_pos (g4 R hI) (by linarith)
  let σ : Fin 7 → Fin 7 := ![4, 3, 2, 1, 0, 5, 6]
  have hσ : Function.Injective σ := by decide
  refine Loc.of_comp hσ (bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert (fun j => x (σ j)) ![U 3, U 2, U 1, U 0, U 4] ![V 3, V 2, V 1, V 0, V 4]
    (EdgeViewOfABipyramid.rename R.a3 σ (by decide)) (EdgeViewOfABipyramid.rename R.a2 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b3 σ (by decide)) (EdgeViewOfABipyramid.rename R.b2 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b1 σ (by decide)) (EdgeViewOfABipyramid.rename R.b4 σ (by decide)) ?_ q1 q4)
  change 0 ≤ det3 (x 5 - x 4) (x 6 - x 4) (x 3 - x 4) * det3 (x 5 - x 4) (x 6 - x 4) (x 2 - x 4)
  have e5 : x 5 - x 4 = view x 1 (-1) 0 := by unfold view; module
  have e6 : x 6 - x 4 = view x 0 (-1) 1 := by unfold view; module
  have e3 : x 3 - x 4 = view x 0 (-1) 0 := by unfold view; module
  have e2 : x 2 - x 4 = view x (1 / N.a) (-N.b / N.a - 1) (N.m / N.a) := by
    have h2 : x 2 - x 3 = view x (1 / N.a) (-N.b / N.a) (N.m / N.a) := by
      rw [from_three R 2]; simp [cp, ce, cg]
    rw [← sub_sub_sub_cancel_right (x 2) (x 4) (x 3), h2]; unfold view; module
  rw [e5, e6, e3, e2, det_view, det_view]
  set D := det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) with hD
  have e : (1 : ℝ) * (-1 * (N.m / N.a) - 1 * (-N.b / N.a - 1)) - -1 * (0 * (N.m / N.a) - 1 * (1 / N.a)) + 0 * (0 * (-N.b / N.a - 1) - -1 * (1 / N.a))
      = (N.a - 1 + N.b - N.m) / N.a := by field_simp; ring
  rw [e]
  have h : 0 ≤ (N.a - 1 + N.b - N.m) / N.a := div_nonneg (by linarith) a0.le
  have := mul_nonneg (sq_nonneg D) h
  linear_combination this

/-! ## The numbers in the other numbering -/

/-- The vertex `0` and `1` in the numbering `B A E D C Q P`. -/
theorem other_numbering {A B C p e g : ℝ³} (m0 : N.m ≠ 0) (b0 : N.b ≠ 0) (hm : p = N.a • C + N.b • e - N.m • g) (hA : A = N.J • p + N.c • e + N.k • g)
    (hB : B = N.i • p - N.d • e + N.f • g) : g = (N.b / N.m) • e + (N.a / N.m) • C - (1 / N.m) • p ∧
      B = (N.f - N.d * N.m / N.b) • g + (N.d * N.a / N.b) • C + (N.i - N.d / N.b) • p ∧
      A = (N.k + N.c * N.m / N.b) • g - (N.c * N.a / N.b) • C + (N.J + N.c / N.b) • p := by
  subst hB hA
  refine ⟨?_, ?_, ?_⟩ <;> rw [hm] <;> match_scalars <;> field_simp <;> ring

/-- `0 < i' < J' < 1` there. -/
theorem other_bounds (L : N.Label) (H0 : 0 < N.H) (r : N.m < N.b * N.s0) (S0 : N.b * N.s0 < N.H + N.m) :
    N.k + N.c * N.m / N.b < N.f - N.d * N.m / N.b ∧ N.f - N.d * N.m / N.b < 1 := by
  have b0 := L.b0
  refine ⟨lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le, lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le⟩
  · have e : N.b * (N.f - N.d * N.m / N.b) - N.b * (N.k + N.c * N.m / N.b) = N.b * (N.J - N.i) * N.H + (N.c + N.d) * (N.b * N.s0 - N.m) := by
      field_simp
      linear_combination N.b * L.e2 - N.b * L.e1
    linarith [mul_pos (mul_pos b0 (sub_pos.2 L.iJ)) H0, mul_pos (add_pos L.c0 L.d0) (sub_pos.2 r)]
  · have e : N.b * (N.f - N.d * N.m / N.b) = N.b - N.b * N.i * N.H + N.d * (N.b * N.s0 - N.m) := by
      field_simp
      linear_combination N.b * L.e2
    have h := mul_lt_mul_of_pos_left (show N.b * N.s0 - N.m < N.H by linarith) L.d0
    have h' := mul_lt_mul_of_pos_right L.di H0
    linarith

/-! ## The pentagon shadow -/

/-- **The pentagon shadow.** The fifth condition, on `G`, puts a vertex strictly on one side in the view. -/
theorem isLocallyRupert_of_pentagon_shadow_of_side (R : N.Ring x U V) (L : N.Label) (H0 : 0 < N.H) (r : N.m < N.b * N.s0)
    (S0 : N.b * N.s0 < N.H + N.m) (fim : N.i * N.m ≤ N.f) (tie : 1 < N.f + N.i * (N.a - N.m)) (hz : 1 - N.H ≤ N.b * (1 - N.s0))
    {G u : ℝ} (hG : G * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1)) (hu : u * N.b = N.m * G + 1 - N.a)
    (side : 0 < N.J + N.c * u + (N.k - 1) * G) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  obtain ⟨Nv, hN⟩ : ∃ Nv, Nv * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 L.di).ne'⟩
  obtain ⟨v, hv⟩ : ∃ v, v * N.b = Nv + N.m - N.a := ⟨_, div_mul_cancel₀ _ b0.ne'⟩
  have v0 : v < 0 := by
    have e : (Nv + N.m - N.a) * (N.i * N.b - N.d) = N.b * (1 - N.f - N.i * (N.a - N.m)) := by linear_combination hN
    have h : (Nv + N.m - N.a) * (N.i * N.b - N.d) < 0 := by
      rw [e]; exact mul_neg_of_pos_of_neg b0 (by linarith)
    have h' := neg_of_mul_neg_left h (sub_pos.2 L.di).le
    rw [← hv] at h'
    exact neg_of_mul_neg_left h' b0.le
  obtain ⟨hij, hJ1⟩ := other_bounds L H0 r S0
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  obtain ⟨v1, v2, v3⟩ := other_numbering (N := N) m0.ne' b0.ne' R.hm R.hA R.hB
  have h2 : x 2 - x 3 = view x (1 / N.a) (-N.b / N.a) (N.m / N.a) := by
    rw [from_three R 2]; simp [cp, ce, cg]
  have k1 : ⟪V 1, x 4 - x 3⟫ < 0 := by
    have p : x 4 - x 3 = view x 0 1 0 := by unfold view; module
    exact p ▸ form_neg (g1 R hN hv) (by linarith)
  have k2 : 0 < ⟪U 1, x 0 - x 6⟫ := by
    have p : x 0 - x 6 = view x N.J N.c (N.k - 1) := by rw [← sub_sub_sub_cancel_right (x 0) (x 6) (x 3), R.hA]; unfold view; module
    exact p ▸ form_pos (f1 R hG hu) (by linear_combination side)
  have F0 := g0 R L.e1 L.e2
  have k3 : 0 < ⟪V 0, x 2 - x 3⟫ := by
    refine h2 ▸ form_pos F0 ?_
    have e : N.H * (1 / N.a) + N.s0 * (-N.b / N.a) + 1 * (N.m / N.a) = (N.H + N.m - N.b * N.s0) / N.a := by field_simp; ring
    rw [e]; exact div_pos (by linarith) a0
  have k4 : ⟪V 0, (N.a / N.m) • (x 2 - x 3) - (1 / N.m) • (x 5 - x 3)⟫ ≤ 0 := by
    have p : (N.a / N.m) • (x 2 - x 3) - (1 / N.m) • (x 5 - x 3) = view x 0 (-N.b / N.m) 1 := by
      rw [h2]; unfold view; match_scalars <;> field_simp <;> ring
    refine le_of_lt (p ▸ form_neg F0 ?_)
    have e : N.H * 0 + N.s0 * (-N.b / N.m) + 1 * 1 = (N.m - N.b * N.s0) / N.m := by field_simp; ring
    rw [e]; exact div_neg_of_neg_of_pos (by linarith) m0
  have k5 : 0 ≤ ⟪V 0, (N.a / N.m) • (x 2 - x 3) - (1 + 1 / N.m - N.b / N.m) • (x 6 - x 3)⟫ := by
    have p : (N.a / N.m) • (x 2 - x 3) - (1 + 1 / N.m - N.b / N.m) • (x 6 - x 3) = view x (1 / N.m) (-N.b / N.m) ((N.b - 1) / N.m) := by
      rw [h2]; unfold view; match_scalars <;> field_simp <;> ring
    obtain ⟨t, t0, F⟩ := F0
    rw [p, F]; dsimp only
    have e : N.H * (1 / N.m) + N.s0 * (-N.b / N.m) + 1 * ((N.b - 1) / N.m) = (N.b * (1 - N.s0) - (1 - N.H)) / N.m := by field_simp; ring
    rw [e]; exact mul_nonneg t0.le (div_nonneg (by linarith) m0.le)
  refine Loc.of_comp hσ (bipyramidWithAPentagonShadowAlongAnApexEdgeBySignsIsLocallyRupert (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1] ![U 0, U 4, U 3, U 2, U 1]
    (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b) (N.i - N.d / N.b)
    (EdgeViewOfABipyramid.rename R.b0 σ (by decide)) (EdgeViewOfABipyramid.rename R.b4 σ (by decide)) (EdgeViewOfABipyramid.rename R.b3 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b2 σ (by decide)) (EdgeViewOfABipyramid.rename R.b1 σ (by decide)) (EdgeViewOfABipyramid.rename R.a0 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a4 σ (by decide)) (EdgeViewOfABipyramid.rename R.a3 σ (by decide)) (EdgeViewOfABipyramid.rename R.a2 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a1 σ (by decide))
    v1 v2 v3 (by have := L.d0; positivity) (by have := L.c0; positivity) hij.le hJ1 ?_ k1 k2 k3 (.inr k4) k5)
  refine le_of_mul_le_mul_left ?_ (mul_pos b0 m0)
  have e : N.b * N.m * (N.i - N.d / N.b) = N.m * (N.i * N.b - N.d) := by field_simp
  have e' : N.b * N.m * ((N.f - N.d * N.m / N.b) * (1 / N.m)) = N.f * N.b - N.d * N.m := by field_simp
  rw [e, e']
  linarith [mul_le_mul_of_nonneg_left fim b0.le]

/-- **The pentagon shadow, in the case `K ≤ 0`** (here only `1 ≤ a` is used). The fifth condition follows. -/
theorem isLocallyRupert_of_pentagon_shadow (R : N.Ring x U V) (L : N.Label) (a1 : 1 ≤ N.a) (ck : N.c + N.k < 1)
    (T : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) (r : N.m < N.b * N.s0) (S0 : N.b * N.s0 < N.H + N.m) (fim : N.i * N.m ≤ N.f)
    (tie : 1 < N.f + N.i * (N.a - N.m)) : Loc x := by
  have b0 := L.b0
  have s01 := s0_lt_one_of_faces R L
  have H0 := apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck
  have H1 := L.H1
  have La := wall_pos H0.le H1 s01 ck L.e1 L.e2 T
  have D : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  obtain ⟨G, hG⟩ : ∃ G, G * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) := ⟨_, div_mul_cancel₀ _ D.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u * N.b = N.m * G + 1 - N.a := ⟨_, div_mul_cancel₀ _ b0.ne'⟩
  have hz : 1 - N.H ≤ N.b * (1 - N.s0) := by
    have e : N.J * (N.f - N.d) - (1 - N.i) * (1 - N.c - N.k) = N.J * (1 - N.H) - (1 - N.s0) * (N.J * N.d - (1 - N.i) * N.c) := by
      linear_combination N.J * L.e2 + (1 - N.i) * L.e1
    have h1 := mul_nonneg (sub_pos.2 s01).le (mul_nonneg (sub_pos.2 L.i1).le L.c0.le)
    have h2 : N.J * (1 - N.H) ≤ N.J * (N.d * (1 - N.s0)) := by linarith
    have h3 := le_of_mul_le_mul_left h2 L.J0
    have db : N.d ≤ N.b := L.di.le.trans (mul_le_of_le_one_left b0.le L.i1.le)
    exact h3.trans (mul_le_mul_of_nonneg_right db (sub_pos.2 s01).le)
  refine isLocallyRupert_of_pentagon_shadow_of_side R L H0 r S0 fim tie hz hG hu ?_
  refine pos_of_mul_pos_right (a := N.b * N.f - N.d * N.m) ?_ D.le
  rw [side_identity b0.ne' L.e1 L.e2 hG hu]
  have h1 := mul_nonneg (sub_nonneg.2 a1) La.le
  have h2 := mul_pos (mul_pos b0 L.J0) (sub_pos.2 H1)
  have h3 : 0 < N.J * N.d + N.i * N.c - N.c := by
    have := mul_lt_of_lt_one_left (add_pos (mul_pos L.J0 L.d0) (mul_pos L.i0 L.c0)) H1
    linarith
  have h4 := mul_pos (sub_pos.2 r) h3
  linear_combination h1 + h2 + h4

/-! ## The stopped wall -/

/-- **The stopped wall.** The last two conditions are at `y = 0` and at `y = (b s0 - m) / H`. -/
theorem isLocallyRupert_of_stopped_wall (R : N.Ring x U V) (L : N.Label) (am : N.m ≤ N.a) (ck : N.c + N.k < 1)
    (K : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0) (front : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (sum : N.i + N.f < 1 + N.d) (n : N.b * (1 - N.f) ≤ N.d * (N.a - N.m)) (strict : N.m < N.a ∨ N.b * (1 - N.f) < N.d * (N.a - N.m))
    (r : N.m < N.b * N.s0) (S0 : N.b * N.s0 < N.H + N.m) (fim : N.f < N.i * N.m) (La : 0 ≤ N.H * (N.J * N.d + N.i * N.c) - N.c)
    {Rv : ℝ} (hR : Rv * (1 - N.J) = N.c * N.s1 + N.k)
    (W : ∀ y : ℝ, y = 0 ∨ y = (N.b * N.s0 - N.m) / N.H →
      ((N.H * (N.J * N.d + N.i * N.c) - N.c) * (1 - N.s0) - (1 - N.H) * ((N.J * N.d + N.i * N.c) * N.s0 + N.J)) * max (Rv * y) (N.s1 * (N.b - N.m))
        < (1 - N.k) * N.s1 * ((N.b - N.m) * (1 - N.i) + (N.d - N.f) * y)) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have d0 := L.d0
  have c0 := L.c0
  have k0 := L.k0
  have H0 := apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck
  have H1 := L.H1
  have a1 : 1 < N.a := by
    have := lt_of_lt_of_le (mul_pos b0 (sub_pos.2 L.i1)) (sub_nonpos.1 K)
    exact sub_pos.1 (pos_of_mul_pos_right this d0.le)
  have j0 : 0 < 1 - N.J := sub_pos.2 L.J1
  have R0 : 0 < Rv := by
    refine pos_of_mul_pos_left (b := 1 - N.J) ?_ j0.le
    rw [hR]; exact add_pos (mul_pos c0 L.s10) k0
  have V0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  have hfR : (1 - N.i) * Rv = N.f - N.d * N.s1 := by
    refine mul_right_cancel₀ j0.ne' ?_
    linear_combination (1 - N.i) * hR + L.es
  obtain ⟨hij, hJ1⟩ := other_bounds L H0 r S0
  have i0' : 0 < N.k + N.c * N.m / N.b := by positivity
  have c'0 : 0 < N.d * N.a / N.b := by positivity
  have d'0 : 0 < N.c * N.a / N.b := by positivity
  obtain ⟨s, hs'⟩ : ∃ s, N.a * N.H * s = N.H + N.m - N.b * N.s0 := ⟨_, mul_div_cancel₀ _ (mul_pos a0 H0).ne'⟩
  have s0 : 0 < s := by
    refine pos_of_mul_pos_right (a := N.a * N.H) ?_ (mul_pos a0 H0).le
    rw [hs']; linarith
  obtain ⟨t, ht⟩ : ∃ t, N.a * Rv * t = Rv - N.b * N.s1 + N.m := ⟨_, mul_div_cancel₀ _ (mul_pos a0 R0).ne'⟩
  have X1 : N.b - N.b * N.k - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e1
  have e1' : (N.f - N.d * N.m / N.b) * (1 / Rv) + N.d * N.a / N.b * t + (N.i - N.d / N.b) = 1 := by
    refine mul_left_cancel₀ (mul_pos b0 R0).ne' ?_
    have e : N.b * Rv * ((N.f - N.d * N.m / N.b) * (1 / Rv) + N.d * N.a / N.b * t + (N.i - N.d / N.b)) =
        N.b * N.f - N.d * N.m + N.d * (N.a * Rv * t) + (N.i * N.b - N.d) * Rv := by field_simp
    rw [e, ht]; linear_combination -N.b * hfR
  have e2' : (N.k + N.c * N.m / N.b) * (1 / Rv) - N.c * N.a / N.b * t + (N.J + N.c / N.b) = 1 := by
    refine mul_left_cancel₀ (mul_pos b0 R0).ne' ?_
    have e : N.b * Rv * ((N.k + N.c * N.m / N.b) * (1 / Rv) - N.c * N.a / N.b * t + (N.J + N.c / N.b)) =
        N.k * N.b + N.c * N.m - N.c * (N.a * Rv * t) + (N.J * N.b + N.c) * Rv := by field_simp
    rw [e, ht]; linear_combination -N.b * hR
  have es' : s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b))) =
      (1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b) := by
    have X2 : N.b - N.b * N.f + N.d * N.m = N.b * N.i * N.H - N.d * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e2
    refine mul_left_cancel₀ (mul_pos (mul_pos b0 b0) H0).ne' ?_
    have e : N.b * N.b * N.H * (s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b)))) =
        N.a * N.H * s * (N.d * (N.b - N.b * N.k - N.c * N.m) + N.c * (N.b - N.b * N.f + N.d * N.m)) := by field_simp; ring
    have e' : N.b * N.b * N.H * ((1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b)) =
        N.H * ((N.b - N.b * N.f + N.d * N.m) * (N.J * N.b + N.c) - (N.b - N.b * N.k - N.c * N.m) * (N.i * N.b - N.d)) := by field_simp; ring
    rw [e, e', hs', X1, X2]; ring
  have J'1 : 0 < 1 - (N.f - N.d * N.m / N.b) := sub_pos.2 hJ1
  have i'1 : 0 < 1 - (N.k + N.c * N.m / N.b) := by linarith
  have pos' : 0 < (1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b) := by
    rw [← es']; exact mul_pos s0 (add_pos (mul_pos c'0 i'1) (mul_pos d'0 J'1))
  have bs' : N.a / N.m * s < 1 / N.m := by
    refine lt_of_mul_lt_mul_left (a := N.m * N.H) ?_ (mul_pos m0 H0).le
    have e : N.m * N.H * (N.a / N.m * s) = N.a * N.H * s := by field_simp
    have e' : N.m * N.H * (1 / N.m) = N.H := by field_simp
    rw [e, e', hs']; linarith
  have v1' : 1 - (N.J + N.c / N.b) - (N.k + N.c * N.m / N.b) * (N.b / N.m - 1 / N.m) < ((N.k + N.c * N.m / N.b) * (N.a / N.m) - N.c * N.a / N.b) * s := by
    refine lt_of_mul_lt_mul_left (a := N.m * N.H) ?_ (mul_pos m0 H0).le
    have e : N.m * N.H * (1 - (N.J + N.c / N.b) - (N.k + N.c * N.m / N.b) * (N.b / N.m - 1 / N.m)) =
        N.H * ((1 - N.b) * N.k + N.m * (1 - N.J - N.c)) := by field_simp; ring
    have e' : N.m * N.H * (((N.k + N.c * N.m / N.b) * (N.a / N.m) - N.c * N.a / N.b) * s) = N.k * (N.a * N.H * s) := by field_simp; ring
    rw [e, e', hs']
    exact (mul_neg_of_pos_of_neg H0 front).trans (mul_pos k0 (by linarith))
  have b1' : 1 ≤ N.a / N.m := (one_le_div m0).2 am
  have Jc' : 1 ≤ N.f - N.d * N.m / N.b + N.d * N.a / N.b := by
    have e : N.f - N.d * N.m / N.b + N.d * N.a / N.b = 1 + (N.d * (N.a - N.m) - N.b * (1 - N.f)) / N.b := by field_simp; ring
    rw [e]; exact le_add_of_nonneg_right (div_nonneg (by linarith) b0.le)
  have K' : 0 < N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.b / N.m - 1) := by
    have e : N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.b / N.m - 1) = N.a * (1 - N.c - N.k) / N.m := by field_simp; ring
    rw [e]; exact div_pos (mul_pos a0 (by linarith)) m0
  have front' : N.a / N.m * t < 1 / Rv + 1 / N.m := by
    have e : 1 / Rv + 1 / N.m - N.a / N.m * t = N.b * N.s1 / (N.m * Rv) := by
      refine mul_left_cancel₀ (mul_pos m0 R0).ne' ?_
      have e' : N.m * Rv * (1 / Rv + 1 / N.m - N.a / N.m * t) = N.m + Rv - N.a * Rv * t := by field_simp
      rw [e', ht]; field_simp; ring
    have := div_pos (mul_pos b0 L.s10) (mul_pos m0 R0)
    linarith
  have two' : 2 < N.a / N.m + (N.f - N.d * N.m / N.b) + N.d * N.a / N.b := by
    rcases strict with h | h
    · have := (one_lt_div m0).2 h
      linarith
    · have e : N.f - N.d * N.m / N.b + N.d * N.a / N.b = 1 + (N.d * (N.a - N.m) - N.b * (1 - N.f)) / N.b := by field_simp; ring
      have := div_pos (sub_pos.2 h) b0
      linarith
  have Jm' : (N.f - N.d * N.m / N.b) * (1 / N.m) < N.i - N.d / N.b := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (N.i - N.d / N.b) = N.m * (N.i * N.b - N.d) := by field_simp
    have e' : N.b * N.m * ((N.f - N.d * N.m / N.b) * (1 / N.m)) = N.f * N.b - N.d * N.m := by field_simp
    rw [e, e']
    linarith [mul_lt_mul_of_pos_left fim b0]
  have J'0 : 0 < N.f - N.d * N.m / N.b := i0'.trans hij
  have T' : (1 - (N.k + N.c * N.m / N.b)) * (1 - N.d * N.a / N.b - (N.i - N.d / N.b)) <
      (N.f - N.d * N.m / N.b) * (N.J + N.c / N.b - N.c * N.a / N.b) := by
    have La' : 0 ≤ N.d * (1 - N.k) - N.c * N.f := by
      have e : N.d * (1 - N.k) - N.c * N.f = N.H * (N.J * N.d + N.i * N.c) - N.c := by
        linear_combination -N.d * L.e1 - N.c * L.e2
      rw [e]; exact La
    have M0 : N.c < N.J * N.d + N.i * N.c := by
      have := mul_lt_of_lt_one_left (add_pos (mul_pos L.J0 L.d0) (mul_pos L.i0 L.c0)) H1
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
  have Jb' : 1 - N.d * N.a / N.b - (N.i - N.d / N.b) + (N.f - N.d * N.m / N.b) * (1 / N.m) < (N.f - N.d * N.m / N.b) * (N.a / N.m) := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (1 - N.d * N.a / N.b - (N.i - N.d / N.b) + (N.f - N.d * N.m / N.b) * (1 / N.m))
        = N.m * (N.b * (1 - N.i) - N.d * (N.a - 1)) + (N.b * N.f - N.d * N.m) := by field_simp; ring
    have e' : N.b * N.m * ((N.f - N.d * N.m / N.b) * (N.a / N.m)) = N.a * (N.b * N.f - N.d * N.m) := by field_simp
    rw [e, e']
    have h := mul_nonpos_of_nonneg_of_nonpos m0.le K
    have h' := mul_lt_mul_of_pos_right a1 V0
    linarith
  have delta' : N.a / N.m * (N.f - N.d * N.m / N.b + N.d * N.a / N.b + (N.i - N.d / N.b) - 1) <
      N.d * N.a / N.b * (N.b / N.m - 1 + N.a / N.m - 1 / N.m) := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (N.a / N.m * (N.f - N.d * N.m / N.b + N.d * N.a / N.b + (N.i - N.d / N.b) - 1))
        = N.a * (N.b * (N.f + N.i - 1) + N.d * (N.a - N.m - 1)) := by field_simp; ring
    have e' : N.b * N.m * (N.d * N.a / N.b * (N.b / N.m - 1 + N.a / N.m - 1 / N.m)) = N.a * (N.d * (N.b - N.m + N.a - 1)) := by
      field_simp
    rw [e, e']
    refine mul_lt_mul_of_pos_left ?_ a0
    have := mul_lt_mul_of_pos_left (show N.f + N.i - 1 < N.d by linarith) b0
    linarith
  have R' : (1 - (N.k + N.c * N.m / N.b)) * (1 / N.H) = N.J + N.c / N.b - N.c * N.a / N.b * s := by
    refine mul_left_cancel₀ (mul_pos b0 H0).ne' ?_
    have e : N.b * N.H * ((1 - (N.k + N.c * N.m / N.b)) * (1 / N.H)) = N.b - N.b * N.k - N.c * N.m := by field_simp; ring
    have e' : N.b * N.H * (N.J + N.c / N.b - N.c * N.a / N.b * s) = N.H * (N.J * N.b + N.c) - N.c * (N.a * N.H * s) := by field_simp
    rw [e, e', hs', X1]; ring
  have case1 : N.c * N.a / N.b * (N.f - N.d * N.m / N.b) ≤ N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) := by
    have e : N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.f - N.d * N.m / N.b)
        = N.a * (N.H * (N.J * N.d + N.i * N.c) - N.c) / N.b := by
      have hf : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith [L.e2]
      have hk : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith [L.e1]
      rw [hf, hk]; field_simp; ring
    have := div_nonneg (mul_nonneg a0.le La) b0.le
    linarith
  have m1 : max 0 (1 / N.m - N.a / N.m * t) = 0 := by
    refine max_eq_left ?_
    have e : 1 / N.m - N.a / N.m * t = (N.b * N.s1 - N.m) / (N.m * Rv) := by
      refine mul_left_cancel₀ (mul_pos m0 R0).ne' ?_
      have e' : N.m * Rv * (1 / N.m - N.a / N.m * t) = Rv - N.a * Rv * t := by field_simp
      rw [e', ht]; field_simp; ring
    rw [e]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 L.mb.le) (mul_pos m0 R0).le
  have m2 : 1 / N.m - N.a / N.m * s = (N.b * N.s0 - N.m) / N.H / N.m := by
    refine mul_left_cancel₀ (mul_pos m0 H0).ne' ?_
    have e : N.m * N.H * (1 / N.m - N.a / N.m * s) = N.H - N.a * N.H * s := by field_simp
    rw [e, hs']; field_simp; ring
  -- the inequality of the wall
  have main : ∀ y : ℝ, y = 0 ∨ y = (N.b * N.s0 - N.m) / N.H →
      ((N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.f - N.d * N.m / N.b)) * (N.b / N.m - 1 / N.H - 1 / N.m + N.a / N.m * s)
          - (1 / N.H - 1) * (N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b)) * (N.a / N.m) *
        max (N.b / N.m * (y / N.m)) ((1 / Rv + 1 / N.m - N.a / N.m * t) * (N.b / N.m - 1)) <
      (N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b) * (1 / Rv + 1 / N.m - N.a / N.m * t) *
        ((N.b / N.m - 1) * (N.a / N.m * (1 - (N.i - N.d / N.b)) - N.d * N.a / N.b * (1 / N.m))
          + (N.d * N.a / N.b * (N.b / N.m - 1) - N.a / N.m * (N.f - N.d * N.m / N.b)) * (y / N.m)) := by
    intro y hy
    have f1' : (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.f - N.d * N.m / N.b)) * (N.b / N.m - 1 / N.H - 1 / N.m + N.a / N.m * s)
          - (1 / N.H - 1) * (N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b)
        = N.a / N.m * ((N.H * (N.J * N.d + N.i * N.c) - N.c) * (1 - N.s0) - (1 - N.H) * ((N.J * N.d + N.i * N.c) * N.s0 + N.J)) := by
      have e : N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.f - N.d * N.m / N.b)
          = N.a * (N.H * (N.J * N.d + N.i * N.c) - N.c) / N.b := by
        have hf : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith [L.e2]
        have hk : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith [L.e1]
        rw [hf, hk]; field_simp; ring
      have e' : N.b / N.m - 1 / N.H - 1 / N.m + N.a / N.m * s = N.b * (N.H - N.s0) / (N.m * N.H) := by
        refine mul_left_cancel₀ (mul_pos m0 H0).ne' ?_
        have g : N.m * N.H * (N.b / N.m - 1 / N.H - 1 / N.m + N.a / N.m * s) = N.b * N.H - N.m - N.H + N.a * N.H * s := by field_simp
        rw [g, hs']; field_simp; ring
      have e'' : N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b = N.a * (1 - N.k) / N.m := by field_simp; ring
      have hk : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith [L.e1]
      rw [e, e', e'', hk]; field_simp; ring
    have e'' : N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b = N.a / N.m * (1 - N.k) := by field_simp; ring
    have g1' : 1 / Rv + 1 / N.m - N.a / N.m * t = N.b * N.s1 / (N.m * Rv) := by
      refine mul_left_cancel₀ (mul_pos m0 R0).ne' ?_
      have e' : N.m * Rv * (1 / Rv + 1 / N.m - N.a / N.m * t) = N.m + Rv - N.a * Rv * t := by field_simp
      rw [e', ht]; field_simp; ring
    have g2' : max (N.b / N.m * (y / N.m)) (N.b * N.s1 / (N.m * Rv) * (N.b / N.m - 1))
        = N.b / (N.m ^ 2 * Rv) * max (Rv * y) (N.s1 * (N.b - N.m)) := by
      rw [mul_max_of_nonneg _ _ (div_nonneg b0.le (mul_pos (pow_pos m0 2) R0).le)]
      congr 1 <;> field_simp
    have g3' : (N.b / N.m - 1) * (N.a / N.m * (1 - (N.i - N.d / N.b)) - N.d * N.a / N.b * (1 / N.m))
          + (N.d * N.a / N.b * (N.b / N.m - 1) - N.a / N.m * (N.f - N.d * N.m / N.b)) * (y / N.m)
        = N.a / N.m ^ 2 * ((N.b - N.m) * (1 - N.i) + (N.d - N.f) * y) := by field_simp; ring
    rw [f1', e'', g1', g2', g3']
    have K0 : 0 < N.a ^ 2 * N.b / (N.m ^ 4 * Rv) := div_pos (mul_pos (pow_pos a0 2) b0) (mul_pos (pow_pos m0 4) R0)
    have h := mul_lt_mul_of_pos_left (W y hy) K0
    refine lt_of_eq_of_lt ?_ (h.trans_eq ?_)
    · field_simp
    · field_simp
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  obtain ⟨v1, v2, v3⟩ := other_numbering (N := N) m0.ne' b0.ne' R.hm R.hA R.hB
  refine Loc.of_comp hσ (bipyramidWithAStoppedWallOfAGoodShapeIsLocallyRupert (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1] ![U 0, U 4, U 3, U 2, U 1]
    (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b) (N.i - N.d / N.b)
    (1 / Rv) t s (1 / N.H)
    (EdgeViewOfABipyramid.rename R.b0 σ (by decide)) (EdgeViewOfABipyramid.rename R.b4 σ (by decide)) (EdgeViewOfABipyramid.rename R.b3 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b2 σ (by decide)) (EdgeViewOfABipyramid.rename R.b1 σ (by decide)) (EdgeViewOfABipyramid.rename R.a0 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a4 σ (by decide)) (EdgeViewOfABipyramid.rename R.a3 σ (by decide)) (EdgeViewOfABipyramid.rename R.a2 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a1 σ (by decide))
    v1 v2 v3 c'0 d'0 hij hJ1 e1' e2' es' pos' bs' v1' b1' Jc' K' front' two' Jm' T' Jb' delta' R' ?_ ?_)
  · intro _ h hh
    rw [m1, m2] at hh
    rcases hh with rfl | rfl
    · have := main 0 (.inl rfl)
      rwa [zero_div] at this
    · exact main _ (.inr rfl)
  · intro h
    exact absurd h (not_lt.2 case1)

/-- **The stopped wall with `E2 ≤ 0`.** The other conditions of the two inequalities follow. -/
theorem isLocallyRupert_of_wall_sign (R : N.Ring x U V) (L : N.Label) (am : N.m ≤ N.a) (ck : N.c + N.k < 1)
    (K : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0) (front : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (far : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (T : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k))
    (n : N.b * (1 - N.f) ≤ N.d * (N.a - N.m)) (strict : N.m < N.a ∨ N.b * (1 - N.f) < N.d * (N.a - N.m))
    (r : N.m < N.b * N.s0) (S0 : N.b * N.s0 < N.H + N.m) (fim : N.f < N.i * N.m)
    (E : (N.H * (N.J * N.d + N.i * N.c) - N.c) * (1 - N.s0) - (1 - N.H) * ((N.J * N.d + N.i * N.c) * N.s0 + N.J) ≤ 0) : Loc x := by
  have s01 := s0_lt_one_of_faces R L
  have H0 := apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck
  have H1 := L.H1
  have J0 := L.J0
  have La := wall_pos H0.le H1 s01 ck L.e1 L.e2 T
  have mb : N.m < N.b := by
    have h : 0 < N.J * (N.b - N.m) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right h J0.le)
  have fd : N.f - N.d < (1 - N.i) * (N.b - N.m) := by
    refine lt_of_mul_lt_mul_left (a := N.J) ?_ J0.le
    have := mul_lt_mul_of_pos_left (show 1 - N.c - N.k < N.J * (N.b - N.m) by linarith) (sub_pos.2 L.i1)
    linarith
  have sum : N.i + N.f < 1 + N.d := by
    have e : N.J * (N.f - N.d) - (1 - N.i) * (1 - N.c - N.k) = N.J * (1 - N.H) - (1 - N.s0) * (N.J * N.d - (1 - N.i) * N.c) := by
      linear_combination N.J * L.e2 + (1 - N.i) * L.e1
    have h1 := mul_nonneg (sub_pos.2 s01).le (mul_nonneg (sub_pos.2 L.i1).le L.c0.le)
    have h2 : N.J * (1 - N.H) ≤ N.J * (N.d * (1 - N.s0)) := by linarith
    have h3 := le_of_mul_le_mul_left h2 J0
    have := mul_pos (sub_pos.2 L.i1) (sub_pos.2 H1)
    linarith [L.e2]
  have R0 : 0 < (N.c * N.s1 + N.k) / (1 - N.J) := div_pos (add_pos (mul_pos L.c0 L.s10) L.k0) (sub_pos.2 L.J1)
  refine isLocallyRupert_of_stopped_wall R L am ck K front sum n strict r S0 fim La.le
    (Rv := (N.c * N.s1 + N.k) / (1 - N.J)) (div_mul_cancel₀ _ (sub_pos.2 L.J1).ne') fun y hy => ?_
  have y0 : 0 ≤ y := by
    rcases hy with h | h
    · exact h.ge
    · rw [h]; exact div_nonneg (sub_pos.2 r).le H0.le
  have y1 : y ≤ 1 := by
    rcases hy with h | h
    · rw [h]; exact zero_le_one
    · rw [h, div_le_one H0]; linarith
  refine lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg E ((mul_nonneg R0.le y0).trans (le_max_left _ _))) ?_
  have k1 : 0 < 1 - N.k := by linarith [L.c0]
  refine mul_pos (mul_pos k1 L.s10) ?_
  have p : 0 < (1 - N.i) * (N.b - N.m) := mul_pos (sub_pos.2 L.i1) (sub_pos.2 mb)
  rcases le_or_gt N.f N.d with h | h
  · have := mul_nonneg (sub_nonneg.2 h) y0
    linarith
  · have := mul_le_of_le_one_right (sub_pos.2 h).le y1
    linarith

/-! ## The short edge -/

/-- **The short edge `23`.** `H > 0` and `b s0 < H + m` follow. -/
theorem isLocallyRupert_of_short_edge (R : N.Ring x U V) (L : N.Label) (l : N.i + N.f < 1 + N.d) (ck : N.c + N.k < 1)
    (r : N.m < N.b * N.s0) (D : N.c * N.m * N.H < N.b * (1 - N.k) * (N.H + N.m - N.b * N.s0))
    (tie : 1 < N.f + N.i * (N.a - N.m)) (K : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0) : Loc x := by
  have H0 := L.H0 l ck
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have j0 : 0 < 1 - N.i := sub_pos.2 L.i1
  have a1 : 1 < N.a := by
    have := lt_of_lt_of_le (mul_pos b0 j0) (sub_nonpos.1 K)
    exact sub_pos.1 (pos_of_mul_pos_right this L.d0.le)
  have h2 : (1 - N.i) * N.m < N.f * (N.a - 1) := by
    refine lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le
    have h := mul_le_mul_of_nonneg_right (sub_nonpos.1 K) m0.le
    have h' := mul_lt_mul_of_pos_right L.L0 (sub_pos.2 a1)
    linarith
  have S0 : 0 < N.H + N.m - N.b * N.s0 :=
    pos_of_mul_pos_right (a := N.b * (1 - N.k)) ((mul_pos (mul_pos L.c0 m0) H0).trans D) (mul_pos b0 (by linarith [L.c0])).le
  have X1 : N.b - N.b * N.k - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e1
  obtain ⟨hij, hJ1⟩ := other_bounds (N := N) L H0 r (by linarith)
  obtain ⟨s, hs'⟩ : ∃ s, N.a * N.H * s = N.H + N.m - N.b * N.s0 := ⟨_, mul_div_cancel₀ _ (mul_pos a0 H0).ne'⟩
  have s00 : 0 < s := by
    refine pos_of_mul_pos_right (a := N.a * N.H) ?_ (mul_pos a0 H0).le
    rw [hs']; exact S0
  have R0 : 0 < N.f - N.d * N.s1 := by linarith [L.T1]
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  obtain ⟨v1, v2, v3⟩ := other_numbering (N := N) m0.ne' b0.ne' R.hm R.hA R.hB
  refine Loc.of_comp hσ (bipyramidWithASharperShortEdgeTestIsLocallyRupert (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1] ![U 0, U 4, U 3, U 2, U 1]
    (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b) (N.i - N.d / N.b) s (1 / N.H)
    (EdgeViewOfABipyramid.rename R.b0 σ (by decide)) (EdgeViewOfABipyramid.rename R.b4 σ (by decide)) (EdgeViewOfABipyramid.rename R.b3 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b2 σ (by decide)) (EdgeViewOfABipyramid.rename R.b1 σ (by decide)) (EdgeViewOfABipyramid.rename R.a0 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a4 σ (by decide)) (EdgeViewOfABipyramid.rename R.a3 σ (by decide)) (EdgeViewOfABipyramid.rename R.a2 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a1 σ (by decide))
    v1 v2 v3 (by have := L.d0; positivity) (by have := L.c0; positivity) hij hJ1 ?_ s00 ?_ ?_ ?_ ?_ ?_ ?_)
  · have X2 : N.b - N.b * N.f + N.d * N.m = N.b * N.i * N.H - N.d * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e2
    refine mul_left_cancel₀ (mul_pos (mul_pos b0 b0) H0).ne' ?_
    have e : N.b * N.b * N.H * (s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b)))) =
        N.a * N.H * s * (N.d * (N.b - N.b * N.k - N.c * N.m) + N.c * (N.b - N.b * N.f + N.d * N.m)) := by field_simp; ring
    have e' : N.b * N.b * N.H * ((1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b)) =
        N.H * ((N.b - N.b * N.f + N.d * N.m) * (N.J * N.b + N.c) - (N.b - N.b * N.k - N.c * N.m) * (N.i * N.b - N.d)) := by field_simp; ring
    rw [e, e', hs', X1, X2]; ring
  · refine lt_of_mul_lt_mul_left (a := N.m * N.H) ?_ (mul_pos m0 H0).le
    have e : N.m * N.H * (N.a / N.m * s) = N.a * N.H * s := by field_simp
    have e' : N.m * N.H * (1 / N.m) = N.H := by field_simp
    rw [e, e', hs']; linarith
  · refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (N.c * N.a / N.b * (N.b / N.m - 1)) = N.a * (N.c * (N.b - N.m)) := by field_simp
    have e' : N.b * N.m * (N.a / N.m * (1 - (N.k + N.c * N.m / N.b))) = N.a * (N.b - N.b * N.k - N.c * N.m) := by field_simp; ring
    rw [e, e']
    exact mul_lt_mul_of_pos_left (by linarith [mul_pos b0 (sub_pos.2 ck)]) a0
  · refine mul_left_cancel₀ (mul_pos b0 H0).ne' ?_
    have e : N.b * N.H * ((1 - (N.k + N.c * N.m / N.b)) * (1 / N.H)) = N.b - N.b * N.k - N.c * N.m := by field_simp; ring
    have e' : N.b * N.H * (N.J + N.c / N.b - N.c * N.a / N.b * s) = N.H * (N.J * N.b + N.c) - N.c * (N.a * N.H * s) := by field_simp
    rw [e, e', hs', X1]; ring
  · refine lt_of_mul_lt_mul_left (a := N.b * N.m * N.H) ?_ (mul_pos (mul_pos b0 m0) H0).le
    have e : N.b * N.m * N.H * (N.a / N.m * (1 - (N.f - N.d * N.m / N.b)) * (1 / N.H - 1)) = N.a * ((N.b - N.b * N.f + N.d * N.m) * (1 - N.H)) := by field_simp; ring
    have e' : N.b * N.m * N.H * (N.d * N.a / N.b * (N.b / N.m - 1 - (1 / N.m - N.a / N.m * s))) = N.a * N.d * ((N.b - N.m) * N.H - N.H + N.a * N.H * s) := by field_simp; ring
    rw [e, e', hs', mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ a0
    have := mul_pos (mul_pos b0 H0) (sub_pos.2 l)
    linarith [congrArg (N.b * N.H * ·) L.e2, congrArg (N.b * ·) L.e2]
  · have t1 : N.m * ((N.i - N.d / N.b) * (1 - N.a / N.m) + 1 / N.m * (1 - (N.f - N.d * N.m / N.b) - N.d * N.a / N.b)) = 1 - N.f - N.i * (N.a - N.m) := by field_simp; ring
    have t2 : N.m * (1 - N.d * N.a / N.b - (N.i - N.d / N.b) - (N.f - N.d * N.m / N.b) * (N.a / N.m - 1 / N.m)) = (1 - N.i) * N.m - N.f * (N.a - 1) := by field_simp; ring
    refine .inl ⟨neg_of_mul_neg_right (a := N.m) (by linarith) m0.le, sub_neg.1 (neg_of_mul_neg_right (a := N.m) (by linarith) m0.le),
      (1 - N.i) / (N.f - N.d * N.s1), ((N.f - N.d * N.s1) + (1 - N.i) * (N.m - N.b * N.s1)) / (N.a * (N.f - N.d * N.s1)), ?_, ?_, ?_⟩
    · field_simp; ring
    · have h := L.R_eq (R := (N.f - N.d * N.s1) / (1 - N.i)) (mul_div_cancel₀ _ j0.ne')
      have h' : (1 - N.J) * (N.f - N.d * N.s1) = (1 - N.i) * (N.k + N.c * N.s1) := by field_simp at h; linarith
      field_simp
      linear_combination -N.b * h'
    · have := L.s10
      have e : N.a / N.m * (((N.f - N.d * N.s1) + (1 - N.i) * (N.m - N.b * N.s1)) / (N.a * (N.f - N.d * N.s1))) =
        (1 - N.i) / (N.f - N.d * N.s1) + 1 / N.m - (1 - N.i) * (N.b * N.s1) / (N.m * (N.f - N.d * N.s1)) := by field_simp; ring
      rw [e]
      have : 0 ≤ (1 - N.i) * (N.b * N.s1) / (N.m * (N.f - N.d * N.s1)) := by positivity
      linarith
  · refine lt_of_mul_lt_mul_left (a := N.m * N.m * N.b * N.H) ?_ (by positivity)
    have e : N.m * N.m * N.b * N.H * (N.c * N.a / N.b * (1 / N.m - N.a / N.m * s)) = N.a * (N.c * N.m * (N.H - N.a * N.H * s)) := by field_simp
    have e' : N.m * N.m * N.b * N.H * ((N.a / N.m) ^ 2 * s * (1 - (N.k + N.c * N.m / N.b))) = N.a * ((N.a * N.H * s) * (N.b - N.b * N.k - N.c * N.m)) := by field_simp; ring
    rw [e, e', hs']
    exact mul_lt_mul_of_pos_left (by linarith) a0

/-! ## What is left -/

/-- `m ≥ b s0` is closed (`BipyramidWithAVisibleFaceAtTheApexVertexIsLocallyRupert`). -/
theorem isLocallyRupert_of_behind (R : N.Ring x U V) (L : N.Label) (ck : N.c + N.k < 1) (front : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (mb : N.m < N.b) (r : N.b * N.s0 ≤ N.m) : Loc x := by
  obtain ⟨Rv, H, s0, s1, G, Nv, u, v, F, I, Lt⟩ := RingAndQuadrilateral.exists_faceLetters R
  have J0 := L.J0
  have D : N.J * N.d + N.i * N.c ≠ 0 := (add_pos (mul_pos J0 L.d0) (mul_pos L.i0 L.c0)).ne'
  have eH : H = N.H := mul_right_cancel₀ D (by linear_combination N.d * Lt.e016A + N.c * Lt.e016B - N.d * L.e1 - N.c * L.e2)
  have es : s0 = N.s0 := mul_right_cancel₀ D (by linear_combination N.i * Lt.e016A - N.J * Lt.e016B - N.i * L.e1 + N.J * L.e2)
  have D' : N.c * (1 - N.i) + N.d * (1 - N.J) ≠ 0 :=
    (add_pos (mul_pos L.c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1))).ne'
  have es1 : s1 = N.s1 := mul_right_cancel₀ D' (by rw [Lt.e015s, L.es])
  have I0 : 0 < I := by
    refine pos_of_mul_pos_left (b := N.J) ?_ J0.le
    rw [Lt.e046]; linarith
  have mF : N.m * F < N.b := by
    refine lt_of_mul_lt_mul_right (a := N.k) ?_ L.k0.le
    have e : N.m * F * N.k = N.m * (1 - N.J - N.c) := by rw [mul_assoc, Lt.e045]
    linarith [L.k0]
  exact bipyramidWithAVisibleFaceAtTheApexVertexIsLocallyRupert x N.a N.b N.m N.i N.d N.f N.J N.c N.k Rv H s0 s1 G Nv u v F I Lt I0 mb mF
    (es1 ▸ L.mb) (es ▸ r) (.inl (eH ▸ apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck))

/-- **What is left.** `K ≤ 0`, `I > 0` and the case inequalities: the solid is locally Rupert, or `m = a` and `f = 1`, or `b s0 > m`, `N ≤ 0`,
`W1 ≤ 0`, and either `b s0 = H + m` or (`f < i m` and `E2 > 0`). -/
theorem remaining_cases (R : N.Ring x U V) (L : N.Label) (A : N.AltA) (ck : N.c + N.k < 1) (K : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0)
    (am : N.m ≤ N.a) (T : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) (hx : ¬ Loc x) :
    (N.m = N.a ∧ N.f = 1) ∨ N.m < N.b * N.s0 ∧ N.b * (1 - N.f) ≤ N.d * (N.a - N.m) ∧
      N.b * (1 - N.k) * (N.H + N.m - N.b * N.s0) - N.c * N.m * N.H ≤ 0 ∧
      (N.b * N.s0 = N.H + N.m ∨ N.f < N.i * N.m ∧
        0 < (N.H * (N.J * N.d + N.i * N.c) - N.c) * (1 - N.s0) - (1 - N.H) * ((N.J * N.d + N.i * N.c) * N.s0 + N.J)) := by
  obtain ⟨front, far, side, narrow⟩ := id A
  by_cases tie : N.m = N.a ∧ N.f = 1
  · exact .inl tie
  have J0 := L.J0
  have s01 := s0_lt_one_of_faces R L
  have H0 := apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck
  have H1 := L.H1
  have mb : N.m < N.b := by
    have h : 0 < N.J * (N.b - N.m) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right h J0.le)
  have r : N.m < N.b * N.s0 := lt_of_not_ge fun r => hx (isLocallyRupert_of_behind R L ck front mb r)
  have n : N.b * (1 - N.f) ≤ N.d * (N.a - N.m) :=
    not_lt.1 fun n => hx (isLocallyRupert_of_narrow_vertex R L (AltA.narrow L A) ck n)
  have g : 1 < N.f + N.i * (N.a - N.m) := lt_of_not_ge fun g => tie (tie_of_le L.b0 L.di am n g)
  have sum : N.i + N.f < 1 + N.d := by
    have e : N.J * (N.f - N.d) - (1 - N.i) * (1 - N.c - N.k) = N.J * (1 - N.H) - (1 - N.s0) * (N.J * N.d - (1 - N.i) * N.c) := by
      linear_combination N.J * L.e2 + (1 - N.i) * L.e1
    have h1 := mul_nonneg (sub_pos.2 s01).le (mul_nonneg (sub_pos.2 L.i1).le L.c0.le)
    have h2 : N.J * (1 - N.H) ≤ N.J * (N.d * (1 - N.s0)) := by linarith
    have h3 := le_of_mul_le_mul_left h2 J0
    have := mul_pos (sub_pos.2 L.i1) (sub_pos.2 H1)
    linarith [L.e2]
  have W1 : N.b * (1 - N.k) * (N.H + N.m - N.b * N.s0) - N.c * N.m * N.H ≤ 0 :=
    not_lt.1 fun w => hx (isLocallyRupert_of_short_edge R L sum ck r (by linarith) g K)
  refine .inr ⟨r, n, W1, ?_⟩
  rcases side.lt_or_eq with S0 | S0
  swap
  · exact .inl S0
  have a1 : 1 ≤ N.a := by
    have := lt_of_lt_of_le (mul_pos L.b0 (sub_pos.2 L.i1)) (sub_nonpos.1 K)
    exact (sub_pos.1 (pos_of_mul_pos_right this L.d0.le)).le
  have fim : N.f < N.i * N.m := lt_of_not_ge fun h => hx (isLocallyRupert_of_pentagon_shadow R L a1 ck T r S0 h g)
  have strict : N.m < N.a ∨ N.b * (1 - N.f) < N.d * (N.a - N.m) := by
    rcases am.lt_or_eq with h | h
    · exact .inl h
    refine .inr (n.lt_of_ne fun e => tie ⟨h, ?_⟩)
    rw [h, sub_self, mul_zero] at e
    have := (mul_eq_zero.1 e).resolve_left L.b0.ne'
    linarith
  exact .inr ⟨fim, lt_of_not_ge fun E => hx (isLocallyRupert_of_wall_sign R L am ck K front far T n strict r S0 fim E)⟩

end MinimalityExtra.PentagonalBipyramid
