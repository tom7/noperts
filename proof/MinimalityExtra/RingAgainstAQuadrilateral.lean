module

public import MinimalityExtra
public import MinimalityExtra.SmallCoefficientAtAnApexEdge
public import MinimalityExtra.ApexEdgeHeights

/-!
# A bipyramid over a pentagon with the ring against a quadrilateral

Proof of `BipyramidWithTheRingAgainstAQuadrilateralIsLocallyRupert`.

- `same_sign`: the turns of an outline have one sign on a convex set of views.
- `quad_rows`, `turn_one`: in a view with the outline `0 5 2 6`, the vertex `6` is at least as high as `0` and as `2`, and `5` as `0`.
- `solid_row`: the second theorem, `BipyramidWithARingRowAgainstAQuadrilateralIsLocallyRupert`.
- `solid`, `solid_loc`: the theorem for one solid (the outline `0 1 2 3 4` gives the contradiction).
- `ex_isLocallyRupert`, `row_isLocallyRupert`: examples that satisfy all hypotheses of the two theorems.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace RingAgainstQuadrilateral

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of exists_view)
open PairOfOutlines (turn turn_pos)
open PentagonOutline (turns_of_outline)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 : ℝ}

/-- If all views of a convex cone have the outline `r`, each turn has the same sign at all of them. -/
private theorem same_sign {n l : ℕ} {x : Fin n → ℝ³} {r : Fin (l + 3) → Fin n} (hr : Function.Injective r) {S : Set ℝ³} (hS : ∀ w ∈ S, HasOutline x w r)
    (conv : ∀ (s t : ℝ) (v w : ℝ³), 0 < s → 0 < t → v ∈ S → w ∈ S → s • v + t • w ∈ S) {v w : ℝ³} (hv : v ∈ S) (hw : w ∈ S) (j : Fin (l + 3)) :
    0 < turn x r j w * turn x r j v := by
  have ne : ∀ z ∈ S, turn x r j z ≠ 0 := fun z hz e => by
    obtain ⟨s, hs⟩ := turns_of_outline (k := l + 2) (by omega) hr (hS z hz)
    have := turn_pos hr hs j
    rw [e, mul_zero] at this; exact lt_irrefl _ this
  have lin : ∀ (s t : ℝ) (p q : ℝ³), turn x r j (s • p + t • q) = s * turn x r j p + t * turn x r j q := fun s t p q => by
    simp only [turn, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  by_contra h
  have h' : turn x r j w * turn x r j v < 0 := lt_of_le_of_ne (not_lt.1 h) (mul_ne_zero (ne w hw) (ne v hv))
  refine ne _ (conv _ _ w v (abs_pos.2 (ne v hv)) (abs_pos.2 (ne w hw)) hw hv) ?_
  rw [lin]
  rcases mul_neg_iff.1 h' with ⟨p, q⟩ | ⟨p, q⟩
  · rw [abs_of_neg q, abs_of_pos p]; ring
  · rw [abs_of_pos q, abs_of_neg p]; ring

/-- A view `u` near which the outline is the quadrilateral `0 5 2 6`, with the orientation of the view along the edge `23` of the frame. All turns of this outline against the chords from `0` to `6`, from `2` to
`6` and from `0` to `5` have the right sign. -/
private theorem quad_rows (W : Ring x U V a b m i d f J c k) {u : ℝ³} (t1 : turn x ![0, 5, 2, 6] (1 : Fin 4) u * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) < 0)
    (wall : b * (J + c + k - 1) < c * (a - 1 + b - m)) (hL : ¬ IsLocallyRupert (univ.image x))
    (near : ∀ O : Set ℝ³, IsOpen O → u ∈ O → ∃ w ∈ O, HasOutline x w ![0, 5, 2, 6]) :
    0 ≤ ⟪u, x 6 - x 0⟫ ∧ 0 ≤ ⟪u, x 6 - x 2⟫ ∧ 0 ≤ ⟪u, x 5 - x 0⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have r4 : Function.Injective (![0, 5, 2, 6] : Fin 4 → Fin 7) := by decide
  obtain ⟨p, hp⟩ : ∃ p, x 5 - x 3 = p := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ p, x 4 - x 3 = p := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ p, x 6 - x 3 = p := ⟨_, rfl⟩
  have e2 : x 2 - x 3 = a⁻¹ • (p - b • e + m • g) := by
    rw [eq_inv_smul_iff₀ a0.ne', ← hp, ← he, ← hg]
    conv_rhs => rw [W.hm]
    module
  have e0 : x 0 - x 3 = J • p + c • e + k • g := by rw [W.hA, hp, he, hg]
  have s : ∀ q q' : Fin 7, x q - x q' = (x q - x 3) - (x q' - x 3) := fun q q' => (sub_sub_sub_cancel_right _ _ _).symm
  rw [hp, he, hg] at Δ t1
  obtain ⟨D, hD⟩ : ∃ D, det3 p e g = D := ⟨_, rfl⟩
  rw [hD] at t1
  have D2 : 0 < D * D := mul_self_pos.2 (hD ▸ Δ)
  -- the volume of the four corners
  obtain ⟨Q, hQ⟩ : ∃ Q, det3 (x 5 - x 0) (x 2 - x 0) (x 6 - x 0) = Q := ⟨_, rfl⟩
  have eQ : Q * a = -(c * (a - 1 + b - m) - b * (J + c + k - 1)) * D := by
    rw [← hQ, ← hD, s 5 0, s 2 0, s 6 0, hp, hg, e2, e0]
    simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
  have QD : Q * D < 0 := by
    have h : Q * D * a = -((c * (a - 1 + b - m) - b * (J + c + k - 1)) * (D * D)) := by linear_combination D * eQ
    have := mul_pos (sub_pos.2 wall) D2
    exact neg_of_mul_neg_left (a := Q * D) (by linarith) a0.le
  have O1 : IsOpen {w : ℝ³ | turn x ![0, 5, 2, 6] (1 : Fin 4) w * D < 0} := by
    refine isOpen_lt ?_ continuous_const
    unfold turn det3
    fun_prop
  have main : ∀ z : ℝ³, (∀ j : Fin 4, turn x ![0, 5, 2, 6] j z = 0 ∨ turn x ![0, 5, 2, 6] j z = Q) → 0 ≤ ⟪u, z⟫ := by
    intro z hz
    refine (consecutiveCornersOfAnOutline 7 1 x ![0, 5, 2, 6] r4 hL z).2 u (mem_closure_iff.2 fun O oO uO => ?_)
    obtain ⟨w, ⟨wO, wt⟩, wo⟩ := near _ (oO.inter O1) ⟨uO, t1⟩
    refine ⟨w, wO, wo, fun j => ?_⟩
    change 0 ≤ turn x ![0, 5, 2, 6] j w * turn x ![0, 5, 2, 6] j z
    rcases hz j with h | h
    · rw [h, mul_zero]
    obtain ⟨σ, hσ⟩ := turns_of_outline (k := 3) (by omega) r4 wo
    have p1 := turn_pos (k := 1) r4 hσ (1 : Fin 4)
    have pj := turn_pos (k := 1) r4 hσ j
    have same : 0 < turn x ![0, 5, 2, 6] j w * turn x ![0, 5, 2, 6] (1 : Fin 4) w := by
      have ss : σ * σ = 1 := by rcases hσ.1 with h | h <;> rw [h] <;> norm_num
      have := mul_pos pj p1
      linear_combination this + (turn x ![0, 5, 2, 6] j w * turn x ![0, 5, 2, 6] (1 : Fin 4) w) * ss
    have jD : turn x ![0, 5, 2, 6] j w * D < 0 := by
      refine neg_of_mul_neg_left (a := turn x ![0, 5, 2, 6] j w * D) (b := turn x ![0, 5, 2, 6] (1 : Fin 4) w * turn x ![0, 5, 2, 6] (1 : Fin 4) w) ?_ (mul_self_nonneg _)
      have := mul_neg_of_pos_of_neg same wt
      linear_combination this
    have := mul_pos_of_neg_of_neg jD QD
    rw [h]
    exact (pos_of_mul_pos_left (b := D * D) (by linear_combination this) D2.le).le
  refine ⟨?_, ?_, ?_⟩
  · refine main _ fun j => ?_
    rw [← hQ]
    fin_cases j
    · right; change det3 (x 5 - x 0) (x 2 - x 5) (x 6 - x 0) = _
      simp only [det3, PiLp.sub_apply]; ring
    · right; change det3 (x 2 - x 5) (x 6 - x 2) (x 6 - x 0) = _
      simp only [det3, PiLp.sub_apply]; ring
    · left; change det3 (x 6 - x 2) (x 0 - x 6) (x 6 - x 0) = 0
      simp only [det3, PiLp.sub_apply]; ring
    · left; change det3 (x 0 - x 6) (x 5 - x 0) (x 6 - x 0) = 0
      simp only [det3, PiLp.sub_apply]; ring
  · refine main _ fun j => ?_
    rw [← hQ]
    fin_cases j
    · right; change det3 (x 5 - x 0) (x 2 - x 5) (x 6 - x 2) = _
      simp only [det3, PiLp.sub_apply]; ring
    · left; change det3 (x 2 - x 5) (x 6 - x 2) (x 6 - x 2) = 0
      simp only [det3, PiLp.sub_apply]; ring
    · left; change det3 (x 6 - x 2) (x 0 - x 6) (x 6 - x 2) = 0
      simp only [det3, PiLp.sub_apply]; ring
    · right; change det3 (x 0 - x 6) (x 5 - x 0) (x 6 - x 2) = _
      simp only [det3, PiLp.sub_apply]; ring
  · refine main _ fun j => ?_
    rw [← hQ]
    fin_cases j
    · left; change det3 (x 5 - x 0) (x 2 - x 5) (x 5 - x 0) = 0
      simp only [det3, PiLp.sub_apply]; ring
    · right; change det3 (x 2 - x 5) (x 6 - x 2) (x 5 - x 0) = _
      simp only [det3, PiLp.sub_apply]; ring
    · right; change det3 (x 6 - x 2) (x 0 - x 6) (x 5 - x 0) = _
      simp only [det3, PiLp.sub_apply]; ring
    · left; change det3 (x 0 - x 6) (x 5 - x 0) (x 5 - x 0) = 0
      simp only [det3, PiLp.sub_apply]; ring

/-- The turn at `2` of the outline `0 5 2 6` in the view `x 5 - x 3 - b (x 4 - x 3) + m (x 6 - x 3) + κ (x 6 - x 3)`. -/
private theorem turn_one (W : Ring x U V a b m i d f J c k) {u : ℝ³} {κ : ℝ} (κ0 : 0 ≤ κ) (hu : u = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) + κ • (x 6 - x 3)) :
    turn x ![0, 5, 2, 6] (1 : Fin 4) u * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) < 0 := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  obtain ⟨p, hp⟩ : ∃ p, x 5 - x 3 = p := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ p, x 4 - x 3 = p := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ p, x 6 - x 3 = p := ⟨_, rfl⟩
  have e2 : x 2 - x 3 = a⁻¹ • (p - b • e + m • g) := by
    rw [eq_inv_smul_iff₀ a0.ne', ← hp, ← he, ← hg]
    conv_rhs => rw [W.hm]
    module
  have s : ∀ q q' : Fin 7, x q - x q' = (x q - x 3) - (x q' - x 3) := fun q q' => (sub_sub_sub_cancel_right _ _ _).symm
  rw [hp, he, hg] at Δ hu ⊢
  have h : turn x ![0, 5, 2, 6] (1 : Fin 4) u = -(b * (1 + κ / a) * det3 p e g) := by
    change det3 (x 2 - x 5) (x 6 - x 2) u = _
    rw [s 2 5, s 6 2, hp, hg, e2, hu]
    simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
  have h1 : 0 < b * (1 + κ / a) := mul_pos b0 (add_pos_of_pos_of_nonneg one_pos (div_nonneg κ0 a0.le))
  have := mul_pos h1 (mul_self_pos.2 Δ)
  rw [h]; linear_combination this

set_option maxHeartbeats 1000000 in
theorem solid (W : Ring x U V a b m i d f J c k) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 ≤ s1) (n0 : b * s1 ≤ m)
    (I : (1 - b) * k + m * (1 - J - c) < 0) (wide : 1 - c - k + J * m < J * b) (low : b * s0 ≤ H + m) (wall : b * (J + c + k - 1) < c * (a - 1 + b - m))
    (km : J * m ≤ k) (cj : c * (1 - i) ≤ J * d) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have i1 : i < 1 := iJ.trans J1
  have J0 : 0 < J := i0.trans iJ
  have ev := W.ev
  have sh := fun (n : ℝ³) (p q : Fin 7) => PentagonAlongAnApexEdge.shift n (x p) (x q) (x 3)
  -- the face `015`
  obtain ⟨p0, hp0⟩ : ∃ y, y = ⟪U 0, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P0 : 0 < p0 := hp0 ▸ off' W.a0 5 3
  obtain ⟨t, ht⟩ : ∃ t, ⟪U 0, x 4 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  obtain ⟨ρ, hρ⟩ : ∃ t, ⟪U 0, x 6 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  have lv : ∀ j : Fin 7, j ∈ ({0, 1, 5} : Finset (Fin 7)) → ⟪U 0, x j - x 3⟫ = p0 := fun j hj => by
    have := on W.a0 j 5 hj
    rw [sh, ← hp0] at this; linarith
  have A1 : J + c * t + k * ρ = 1 := by
    have e := (ev (U 0)).2.1
    rw [lv 0 (by decide), ← hp0, ht, hρ] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have B1 : i - d * t + f * ρ = 1 := by
    have e := (ev (U 0)).2.2
    rw [lv 1 (by decide), ← hp0, ht, hρ] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have N0 : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
  have eg : ρ * (c * f + d * k) = c * (1 - i) + d * (1 - J) := by linear_combination d * A1 + c * B1
  have et : t * (c * f + d * k) = (1 - J) * f - (1 - i) * k := by linear_combination f * A1 - k * B1
  have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1))
  have ρ0 : 0 < ρ := pos_of_mul_pos_left (b := c * f + d * k) (eg ▸ D0) N0.le
  have ts : t = s1 * ρ := by
    refine mul_right_cancel₀ N0.ne' ?_
    linear_combination et - es - s1 * eg
  have t0 : 0 ≤ t := ts ▸ mul_nonneg s10 ρ0.le
  have ρ1 : ρ < 1 := by
    have h1 : ⟪U 0, x 6 - x 5⟫ < 0 := off W.a0 6 5
    rw [sh, hρ, ← hp0] at h1
    exact lt_of_mul_lt_mul_right (a := p0) (by linarith) P0.le
  have t1 : t < 1 := by
    have h1 : ⟪U 0, x 4 - x 5⟫ < 0 := off W.a0 4 5
    rw [sh, ht, ← hp0] at h1
    exact lt_of_mul_lt_mul_right (a := p0) (by linarith) P0.le
  -- the face `016`
  obtain ⟨q0, hq0⟩ : ∃ y, y = ⟪V 0, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q0 : 0 < q0 := hq0 ▸ off' W.b0 6 3
  obtain ⟨H', hH⟩ : ∃ t, ⟪V 0, x 5 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  obtain ⟨s', hs'⟩ : ∃ t, ⟪V 0, x 4 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  have lw : ∀ j : Fin 7, j ∈ ({0, 1, 6} : Finset (Fin 7)) → ⟪V 0, x j - x 3⟫ = q0 := fun j hj => by
    have := on W.b0 j 6 hj
    rw [sh, ← hq0] at this; linarith
  have A2 : J * H' + c * s' + k = 1 := by
    have e := (ev (V 0)).2.1
    rw [lw 0 (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have B2 : i * H' - d * s' + f = 1 := by
    have e := (ev (V 0)).2.2
    rw [lw 1 (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have es0 : s' = s0 := by
    have h : (s' - s0) * (J * d + c * i) = 0 := by linear_combination i * A2 - i * e1 - J * B2 + J * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (add_pos (mul_pos J0 d0) (mul_pos c0 i0)).ne')
  have HH : H' = H := by
    have h : J * (H' - H) = 0 := by rw [es0] at A2; linear_combination A2 - e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left J0.ne')
  have eH : ⟪V 0, x 5 - x 3⟫ = H * q0 := hH.trans (by rw [HH])
  have es' : ⟪V 0, x 4 - x 3⟫ = s0 * q0 := hs'.trans (by rw [es0])
  have H1 : H < 1 := by
    have h1 : ⟪V 0, x 5 - x 6⟫ < 0 := off W.b0 5 6
    rw [sh, eH, ← hq0] at h1
    exact lt_of_mul_lt_mul_right (a := q0) (by linarith) Q0.le
  have s01 : s0 < 1 := by
    have h1 : ⟪V 0, x 4 - x 6⟫ < 0 := off W.b0 4 6
    rw [sh, es', ← hq0] at h1
    exact lt_of_mul_lt_mul_right (a := q0) (by linarith) Q0.le
  -- inequalities between the numbers
  have K : 0 < i * c + J * d := add_pos (mul_pos i0 c0) (mul_pos J0 d0)
  have eδ : (i * c + J * d) * (s0 - s1) * ρ = (J - i) * (1 - ρ) := by
    linear_combination (-J * ρ) * e2 + (i * ρ) * e1 + J * B1 - i * A1 + (i * c + J * d) * ts
  have s1s0 : s1 < s0 := by
    have h1 : 0 < (i * c + J * d) * (s0 - s1) * ρ := eδ ▸ mul_pos (sub_pos.2 iJ) (sub_pos.2 ρ1)
    exact sub_pos.1 (pos_of_mul_pos_right (pos_of_mul_pos_left h1 ρ0.le) K.le)
  have ts0 : t < s0 := by
    have h1 := mul_le_of_le_one_right s10 ρ1.le
    linarith
  have eH1 : ρ * (1 - H) * (i * c + J * d) = (1 - ρ) * (d * (1 - J) + c * (1 - i)) := by
    linear_combination (-(ρ * d)) * e1 - (ρ * c) * e2 + d * A1 + c * B1
  have fρ : 1 - i ≤ f * ρ := by
    have := mul_nonneg d0.le t0
    linarith
  have imf : i * m < f := by
    have h1 : k * ρ < f * ρ := by
      have := mul_nonneg c0.le t0
      linarith
    have h2 := mul_le_mul_of_nonneg_right iJ.le m0.le
    linarith [lt_of_mul_lt_mul_right h1 ρ0.le]
  have n0' : 0 ≤ m - b * s1 := by linarith
  have inρ : i * (m - b * s1) * ρ ≤ 1 - i := by
    have h1 := mul_le_mul_of_nonneg_right imf.le ρ0.le
    have h2 : d * t ≤ i * b * t := mul_le_mul_of_nonneg_right di.le t0
    have e : i * (m - b * s1) * ρ = i * m * ρ - i * b * t := by rw [ts]; ring
    linarith
  have βn : m - b * s1 < a - 1 := by
    have hk : 0 ≤ J + k - 1 + c * s1 := by
      have h : ρ * (J + k - 1 + c * s1) = (1 - J) * (1 - ρ) := by rw [ts] at A1; linear_combination A1
      exact nonneg_of_mul_nonneg_right (h ▸ mul_nonneg (sub_pos.2 J1).le (sub_pos.2 ρ1).le) ρ0
    have h : c * (a - 1 - (m - b * s1)) = (c * (a - 1 + b - m) - b * (J + c + k - 1)) + b * (J + k - 1 + c * s1) := by ring
    have := mul_nonneg b0.le hk
    exact sub_pos.1 (pos_of_mul_pos_right (a := c) (by rw [h]; linarith) c0.le)
  obtain ⟨n, hn⟩ : ∃ n, m - b * s1 = n := ⟨_, rfl⟩
  rw [hn] at n0' inρ βn
  have nρ : n * ρ ≤ n := mul_le_of_le_one_right n0' ρ1.le
  have nρ0 : 0 ≤ n * ρ := mul_nonneg n0' ρ0.le
  have S1 : H - b * s0 + m < 1 + n * ρ := by
    have key : n * ρ * (i * c + J * d) < c * (1 - i) + d * (1 - J) + b * (J - i) := by
      have h1 := mul_le_mul_of_nonneg_right inρ K.le
      have h2 := mul_pos (sub_pos.2 iJ) (sub_pos.2 di)
      refine lt_of_mul_lt_mul_left (a := i) ?_ i0.le
      linear_combination h1 + h2
    have h : ρ * (1 + n * ρ - (H - b * s0 + m)) * (i * c + J * d)
        = (1 - ρ) * (c * (1 - i) + d * (1 - J) + b * (J - i) - n * ρ * (i * c + J * d)) := by
      rw [← hn]; linear_combination eH1 + b * eδ
    have h1 := mul_pos (sub_pos.2 ρ1) (sub_pos.2 key)
    rw [← h] at h1
    exact sub_pos.1 (pos_of_mul_pos_right (pos_of_mul_pos_left h1 K.le) ρ0.le)
  have βρ : 0 < a - 1 - n * ρ := by linarith
  have aS : 0 < a - (H - b * s0 + m) := by linarith
  -- the other faces at `u`
  obtain ⟨u, hu⟩ : ∃ u, u = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) := ⟨_, rfl⟩
  have eu : ∀ z : ℝ³, ⟪z, u⟫ = ⟪z, x 5 - x 3⟫ - b * ⟪z, x 4 - x 3⟫ + m * ⟪z, x 6 - x 3⟫ := fun z => by
    rw [hu]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  have uC : u = a • (x 2 - x 3) := by rw [hu, W.hm]; module
  have eC : ∀ z : ℝ³, ⟪z, u⟫ = a * ⟪z, x 2 - x 3⟫ := fun z => by rw [uC, real_inner_smul_right]
  have U0u : ⟪U 0, u⟫ = (1 + n * ρ) * p0 := by rw [eu, ← hp0, ht, hρ, ← hn, ts]; ring
  have V0u : ⟪V 0, u⟫ = (H - b * s0 + m) * q0 := by rw [eu, eH, es', ← hq0]; ring
  have U1u : 0 < ⟪U 1, u⟫ := eC (U 1) ▸ mul_pos a0 (off' W.a1 2 3)
  have V1u : 0 < ⟪V 1, u⟫ := eC (V 1) ▸ mul_pos a0 (off' W.b1 2 3)
  have U2u : ⟪U 2, u⟫ = 0 := by
    have h : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
    rw [eC, h, mul_zero]
  have V2u : ⟪V 2, u⟫ = 0 := by
    have h : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
    rw [eC, h, mul_zero]
  -- the face `045`
  obtain ⟨p4, hp4⟩ : ∃ y, y = ⟪U 4, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P4 : 0 < p4 := hp4 ▸ off' W.a4 5 3
  obtain ⟨g4, hg4⟩ : ∃ y, y = ⟪U 4, x 6 - x 3⟫ := ⟨_, rfl⟩
  have eE4 : ⟪U 4, x 4 - x 3⟫ = p4 := by
    have := on W.a4 4 5
    rw [sh, ← hp4] at this; linarith
  have kg4 : k * g4 = (1 - J - c) * p4 := by
    have eA : ⟪U 4, x 0 - x 3⟫ = p4 := by
      have := on W.a4 0 5
      rw [sh, ← hp4] at this; linarith
    have e := (ev (U 4)).2.1
    rw [eA, eE4, ← hp4, ← hg4] at e
    linear_combination -e
  have U4u : ⟪U 4, u⟫ < 0 := by
    have h : k * ⟪U 4, u⟫ = ((1 - b) * k + m * (1 - J - c)) * p4 := by
      rw [eu, eE4, ← hp4, ← hg4]; linear_combination m * kg4
    exact neg_of_mul_neg_right (h ▸ mul_neg_of_neg_of_pos I P4) k0.le
  -- the face `046`
  obtain ⟨q4, hq4⟩ : ∃ y, y = ⟪V 4, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q4 : 0 < q4 := hq4 ▸ off' W.b4 6 3
  have eE : ⟪V 4, x 4 - x 3⟫ = q4 := by
    have := on W.b4 4 6
    rw [sh, ← hq4] at this; linarith
  have eA4 : ⟪V 4, x 0 - x 3⟫ = q4 := by
    have := on W.b4 0 6
    rw [sh, ← hq4] at this; linarith
  have V4u : ⟪V 4, u⟫ < 0 := by
    have h : J * ⟪V 4, u⟫ = (1 - c - k + J * m - J * b) * q4 := by
      have e := (ev (V 4)).2.1
      rw [eA4, eE, ← hq4] at e
      rw [eu, eE, ← hq4]; linear_combination -e
    exact neg_of_mul_neg_right (h ▸ mul_neg_of_neg_of_pos (sub_neg.2 wide) Q4) J0.le
  -- the outline `0 5 2 6` near `u`
  have U2g : ⟪U 2, x 6 - x 3⟫ < 0 := off W.a2 6 3
  have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
  have V2g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
  have V2p : ⟪V 2, x 5 - x 3⟫ < 0 := off W.b2 5 3
  have near : ∀ O : Set ℝ³, IsOpen O → u ∈ O → ∃ w ∈ O, HasOutline x w ![0, 5, 2, 6] := by
    intro O oO uO
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 / (1 + |H|) := ⟨_, rfl⟩
    have τ0 : 0 < τ := hτ ▸ by positivity
    have τH : 0 < 1 + τ * H := by
      have h : τ * (1 + |H|) = 1 := by rw [hτ]; field_simp
      have := mul_le_mul_of_nonneg_left (neg_abs_le H) τ0.le
      linarith
    obtain ⟨v, hv⟩ : ∃ v, v = (x 6 - x 3) + τ • (x 5 - x 3) := ⟨_, rfl⟩
    have ev' : ∀ z : ℝ³, ⟪z, v⟫ = ⟪z, x 6 - x 3⟫ + τ * ⟪z, x 5 - x 3⟫ := fun z => by rw [hv, inner_add_right, real_inner_smul_right]
    obtain ⟨w, wO, hw⟩ := exists_view ![U 0, U 1, -U 2, -U 4, V 0, V 1, -V 2, -V 4] u v (fun j => by
      fin_cases j
      · left; change 0 < ⟪U 0, u⟫
        rw [U0u]; exact mul_pos (by linarith) P0
      · left; exact U1u
      · right; change ⟪-U 2, u⟫ = 0 ∧ 0 < ⟪-U 2, v⟫
        rw [inner_neg_left, inner_neg_left, U2u, ev', U2p]; exact ⟨neg_zero, by linarith⟩
      · left; change 0 < ⟪-U 4, u⟫
        rw [inner_neg_left]; exact neg_pos.2 U4u
      · change 0 < ⟪V 0, u⟫ ∨ ⟪V 0, u⟫ = 0 ∧ 0 < ⟪V 0, v⟫
        rcases lt_or_eq_of_le (show 0 ≤ H - b * s0 + m by linarith) with h | h
        · left; rw [V0u]; exact mul_pos h Q0
        · right
          rw [V0u, ← h, zero_mul, ev', eH, ← hq0]
          exact ⟨rfl, by linear_combination mul_pos τH Q0⟩
      · left; exact V1u
      · right; change ⟪-V 2, u⟫ = 0 ∧ 0 < ⟪-V 2, v⟫
        rw [inner_neg_left, inner_neg_left, V2u, ev', V2g, zero_add]
        exact ⟨neg_zero, neg_pos.2 (mul_neg_of_pos_of_neg τ0 V2p)⟩
      · left; change 0 < ⟪-V 4, u⟫
        rw [inner_neg_left]; exact neg_pos.2 V4u) oO uO
    have h0 : 0 < ⟪U 0, w⟫ := hw 0
    have h1 : 0 < ⟪U 1, w⟫ := hw 1
    have h2 : 0 < ⟪-U 2, w⟫ := hw 2
    have h4 : 0 < ⟪-U 4, w⟫ := hw 3
    have g0 : 0 < ⟪V 0, w⟫ := hw 4
    have g1 : 0 < ⟪V 1, w⟫ := hw 5
    have g2 : 0 < ⟪-V 2, w⟫ := hw 6
    have g4' : 0 < ⟪-V 4, w⟫ := hw 7
    rw [inner_neg_left, neg_pos] at h2 h4 g2 g4'
    have w0 : w ≠ 0 := fun e => by rw [e, inner_zero_right] at h0; exact lt_irrefl _ h0
    refine ⟨w, wO, outline_of W w0 _ ![0, 1, 6, 5] ![4, 2, 7, 9] (fun j => ?_) (fun j => ?_) (by decide)⟩
    · fin_cases j
      exacts [h0, h1, g1, g0]
    · fin_cases j
      exacts [h4, h2, g2, g4']
  obtain ⟨q06, q26, -⟩ := quad_rows W (turn_one W le_rfl (by rw [hu, zero_smul, add_zero])) wall hL near
  have ug : 0 < ⟪u, x 6 - x 3⟫ := by
    have h : x 6 - x 2 = (x 6 - x 3) - (x 2 - x 3) := (sub_sub_sub_cancel_right _ _ _).symm
    rw [h, inner_sub_right] at q26
    have C0 : x 2 - x 3 ≠ 0 := fun e => by
      have h : u = 0 := by rw [uC, e, smul_zero]
      rw [h, inner_zero_right] at U0u
      exact (mul_pos (by linarith : 0 < 1 + n * ρ) P0).ne U0u
    have h1 : 0 < ⟪u, x 2 - x 3⟫ := by
      have e : ⟪u, x 2 - x 3⟫ = a * ⟪x 2 - x 3, x 2 - x 3⟫ := by rw [uC, real_inner_smul_left]
      rw [e]; exact mul_pos a0 (real_inner_self_pos.2 C0)
    linarith
  -- the view of the ring
  obtain ⟨w0, hw0⟩ : ∃ w, w = (x 6 - x 3) - ρ • (x 0 - x 3) := ⟨_, rfl⟩
  have ew : ∀ z : ℝ³, ⟪z, w0⟫ = ⟪z, x 6 - x 3⟫ - ρ * ⟪z, x 0 - x 3⟫ := fun z => by rw [hw0, inner_sub_right, real_inner_smul_right]
  have w0u : 0 < ⟪w0, u⟫ := by
    have h : ⟪u, x 6 - x 0⟫ = ⟪u, x 6 - x 3⟫ - ⟪u, x 0 - x 3⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right]
    have e : ⟪w0, u⟫ = ρ * ⟪u, x 6 - x 0⟫ + (1 - ρ) * ⟪u, x 6 - x 3⟫ := by
      rw [real_inner_comm, ew, h]; ring
    rw [e]
    have := mul_nonneg ρ0.le q06
    have := mul_pos (sub_pos.2 ρ1) ug
    linarith
  obtain ⟨g, hg⟩ : ∃ g, g = x 6 - x 5 := ⟨_, rfl⟩
  have Ug : ∀ j : Fin 5, ⟪U j, g⟫ < 0 := fun j => by
    rw [hg]
    fin_cases j
    exacts [off W.a0 6 5, off W.a1 6 5, off W.a2 6 5, off W.a3 6 5, off W.a4 6 5]
  have Vg : ∀ j : Fin 5, 0 < ⟪V j, g⟫ := fun j => by
    rw [hg]
    fin_cases j
    exacts [off' W.b0 6 5, off' W.b1 6 5, off' W.b2 6 5, off' W.b3 6 5, off' W.b4 6 5]
  have U0w : ⟪U 0, w0⟫ = 0 := by rw [ew, hρ, lv 0 (by decide), sub_self]
  have U1w : ⟪U 1, w0⟫ ≤ 0 := by
    obtain ⟨p1, hp1⟩ : ∃ y, y = ⟪U 1, x 5 - x 3⟫ := ⟨_, rfl⟩
    have P1 : 0 < p1 := hp1 ▸ off' W.a1 5 3
    obtain ⟨y, hy⟩ : ∃ t, ⟪U 1, x 4 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
    obtain ⟨G, hG⟩ : ∃ t, ⟪U 1, x 6 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
    have l1 : ∀ j : Fin 7, j ∈ ({1, 2, 5} : Finset (Fin 7)) → ⟪U 1, x j - x 3⟫ = p1 := fun j hj => by
      have := on W.a1 j 5 hj
      rw [sh, ← hp1] at this; linarith
    have C4 : a = 1 - b * y + m * G := by
      have e := (ev (U 1)).1
      rw [l1 2 (by decide), ← hp1, hy, hG] at e
      exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
    have B4 : i - d * y + f * G = 1 := by
      have e := (ev (U 1)).2.2
      rw [l1 1 (by decide), ← hp1, hy, hG] at e
      exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
    have eK : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by linear_combination d * C4 + b * B4
    have by' : b * y = m * G - (a - 1) := by linear_combination C4
    have ρk : ρ * k = 1 - J - c * s1 * ρ := by rw [ts] at A1; linear_combination A1
    have ρf : ρ * f = 1 - i + d * s1 * ρ := by rw [ts] at B1; linear_combination B1
    have e1' : b * (ρ * (J + c * y + k * G) - G) = b * ρ * J - ρ * c * (a - 1) + G * (c * ρ * n - b * J) := by
      rw [← hn]; linear_combination (ρ * c) * by' + (b * G) * ρk
    have ρL : ρ * (b * f - d * m) = b * (1 - i) - ρ * d * n := by
      rw [← hn]; linear_combination b * ρf
    have h : b * ((ρ * (J + c * y + k * G) - G) * (b * f - d * m)) = b * ((J * d - c * (1 - i)) * (a - 1 - n * ρ)) := by
      linear_combination (b * f - d * m) * e1' + (b * J - c * (a - 1)) * ρL + (c * ρ * n - b * J) * eK
    have h' := mul_left_cancel₀ b0.ne' h
    have h1 : 0 ≤ ρ * (J + c * y + k * G) - G :=
      nonneg_of_mul_nonneg_left (h' ▸ mul_nonneg (sub_nonneg.2 cj) βρ.le) L0
    have e : ⟪U 1, w0⟫ = -((ρ * (J + c * y + k * G) - G) * p1) := by
      rw [ew, (ev (U 1)).2.1, ← hp1, hy, hG]; ring
    rw [e]; exact neg_nonpos.2 (mul_nonneg h1 P1.le)
  have U2w : ⟪U 2, w0⟫ < 0 := by
    have U2m : b * ⟪U 2, x 4 - x 3⟫ = m * ⟪U 2, x 6 - x 3⟫ := by
      have e := (ev (U 2)).1
      have U2C : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
      rw [U2p, U2C] at e; linarith
    have h : b * ⟪U 2, w0⟫ = (b * J - c * (n * ρ)) * ⟪U 2, x 6 - x 3⟫ := by
      have ρk : ρ * k = 1 - J - c * s1 * ρ := by rw [ts] at A1; linear_combination A1
      rw [ew, (ev (U 2)).2.1, U2p, ← hn]
      linear_combination (-(ρ * c)) * U2m - (b * ⟪U 2, x 6 - x 3⟫) * ρk
    have h1 : c * (n * ρ) < b * J := by
      refine lt_of_mul_lt_mul_left (a := i) ?_ i0.le
      have h2 := mul_le_mul_of_nonneg_left inρ c0.le
      have h3 := mul_lt_mul_of_pos_left di J0
      linear_combination h2 + cj + h3
    exact neg_of_mul_neg_right (h ▸ mul_neg_of_pos_of_neg (sub_pos.2 h1) U2g) b0.le
  have U3w : ⟪U 3, w0⟫ < 0 := by
    have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
    have U3e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
    have U3g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
    have h : ⟪U 3, w0⟫ = (1 - ρ * k) * ⟪U 3, x 6 - x 3⟫ := by
      rw [ew, (ev (U 3)).2.1, U3p, U3e]; ring
    have h1 : ρ * k < 1 := by
      have := mul_nonneg c0.le t0
      linarith
    exact h ▸ mul_neg_of_pos_of_neg (sub_pos.2 h1) U3g
  have U4w : ⟪U 4, w0⟫ < 0 := by
    have eA : ⟪U 4, x 0 - x 3⟫ = p4 := by
      have := on W.a4 0 5
      rw [sh, ← hp4] at this; linarith
    have h : k * ⟪U 4, w0⟫ = -(c * (1 - t) * p4) := by
      rw [ew, eA, ← hg4]; linear_combination kg4 - p4 * A1
    have h1 := mul_pos (mul_pos c0 (sub_pos.2 t1)) P4
    exact neg_of_mul_neg_right (a := k) (by linarith) k0.le
  have Vw : ∀ j : Fin 5, 0 < ⟪V j, w0⟫ := by
    have split : ∀ z : ℝ³, ⟪z, w0⟫ = (1 - ρ) * ⟪z, x 6 - x 3⟫ + ρ * ⟪z, x 6 - x 0⟫ := fun z => by
      have h : ⟪z, x 6 - x 0⟫ = ⟪z, x 6 - x 3⟫ - ⟪z, x 0 - x 3⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right]
      rw [ew, h]; ring
    have one : ∀ z : ℝ³, 0 < ⟪z, x 6 - x 3⟫ → 0 ≤ ⟪z, x 6 - x 0⟫ → 0 < ⟪z, w0⟫ := fun z p q => by
      rw [split]; exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ρ1) p) (mul_nonneg ρ0.le q)
    have two : ∀ z : ℝ³, ⟪z, x 6 - x 3⟫ = 0 → 0 < ⟪z, x 6 - x 0⟫ → 0 < ⟪z, w0⟫ := fun z p q => by
      rw [split, p, mul_zero, zero_add]; exact mul_pos ρ0 q
    have eq : ∀ {n : ℝ³} {t : Finset (Fin 7)}, IsOuterNormal x t n → 0 ∈ t → 6 ∈ t → ⟪n, x 6 - x 0⟫ = 0 := fun h h0 h6 => on h 6 0 h6 h0
    intro j
    fin_cases j
    · exact one _ (off' W.b0 6 3) (eq W.b0 (by decide) (by decide)).ge
    · exact one _ (off' W.b1 6 3) (off' W.b1 6 0).le
    · exact two _ V2g (off' W.b2 6 0)
    · exact two _ (on W.b3 6 3) (off' W.b3 6 0)
    · exact one _ (off' W.b4 6 3) (eq W.b4 (by decide) (by decide)).ge
  -- the strict views of the ring
  have r5 : Function.Injective (![0, 1, 2, 3, 4] : Fin 5 → Fin 7) := by decide
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ³, S = {w | (∀ j : Fin 5, ⟪U j, w⟫ < 0) ∧ ∀ j : Fin 5, 0 < ⟪V j, w⟫} := ⟨_, rfl⟩
  have out : ∀ w ∈ S, HasOutline x w ![0, 1, 2, 3, 4] := by
    intro w hw
    rw [hS] at hw
    have w0' : w ≠ 0 := fun e => by
      have := hw.1 0
      rw [e, inner_zero_right] at this; exact lt_irrefl _ this
    refine outline_of W w0' _ ![5, 6, 7, 8, 9] ![0, 1, 2, 3, 4] (fun j => ?_) (fun j => ?_) (by decide)
    · fin_cases j
      exacts [hw.2 0, hw.2 1, hw.2 2, hw.2 3, hw.2 4]
    · fin_cases j
      exacts [hw.1 0, hw.1 1, hw.1 2, hw.1 3, hw.1 4]
  have gS : g ∈ S := hS ▸ ⟨Ug, Vg⟩
  have conv : ∀ (s t : ℝ) (v w : ℝ³), 0 < s → 0 < t → v ∈ S → w ∈ S → s • v + t • w ∈ S := by
    intro s t v w s0' t0' hv hw
    rw [hS] at hv hw ⊢
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    · exact add_neg (mul_neg_of_pos_of_neg s0' (hv.1 j)) (mul_neg_of_pos_of_neg t0' (hw.1 j))
    · exact add_pos (mul_pos s0' (hv.2 j)) (mul_pos t0' (hw.2 j))
  -- the five turns at `g` and `-u`
  obtain ⟨p, hp⟩ : ∃ p, x 5 - x 3 = p := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ p, x 4 - x 3 = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ p, x 6 - x 3 = p := ⟨_, rfl⟩
  have s : ∀ q q' : Fin 7, x q - x q' = (x q - x 3) - (x q' - x 3) := fun q q' => (sub_sub_sub_cancel_right _ _ _).symm
  have eg' : g = q - p := by rw [hg, s 6 5, hp, hq]
  have eu' : -u = -(p - b • e + m • q) := by rw [hu, hp, he, hq]
  have eA' : x 0 - x 3 = J • p + c • e + k • q := by rw [W.hA, hp, he, hq]
  have eC' : x 2 - x 3 = a⁻¹ • (p - b • e + m • q) := by
    rw [eq_inv_smul_iff₀ a0.ne', ← uC, hu, hp, he, hq]
  have cram : ∀ (N e1 e2 : ℝ³), ⟪N, e1⟫ = 0 → ⟪N, e2⟫ = 0 → 0 < ⟪N, g⟫ → 0 ≤ ⟪N, -u⟫ → 0 ≤ det3 e1 e2 g * det3 e1 e2 (-u) := by
    intro N e1 e2 h1 h2 h3 h4
    have h := SmallApexCoefficient.cramer (u := g) (z := -u) h1 h2
    refine nonneg_of_mul_nonneg_left (b := ⟪N, g⟫) ?_ h3
    have h' := mul_nonneg (mul_self_nonneg (det3 e1 e2 g)) h4
    linear_combination h' - det3 e1 e2 g * h
  -- the normals along the edges `40, 01` and `01, 12`
  obtain ⟨u0, hu0⟩ : ∃ n : ℝ³, n = p0⁻¹ • U 0 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ n : ℝ³, n = q0⁻¹ • V 0 := ⟨_, rfl⟩
  have eu0 : ∀ z, ⟪u0, z⟫ = p0⁻¹ * ⟪U 0, z⟫ := fun z => by rw [hu0, real_inner_smul_left]
  have ev0 : ∀ z, ⟪v0, z⟫ = q0⁻¹ * ⟪V 0, z⟫ := fun z => by rw [hv0, real_inner_smul_left]
  have d53 : ∀ z : ℝ³, ⟪z, g⟫ = ⟪z, x 6 - x 3⟫ - ⟪z, x 5 - x 3⟫ := fun z => by
    rw [hg, ← inner_sub_right, sub_sub_sub_cancel_right]
  have ug0 : ⟪u0, g⟫ = ρ - 1 := by rw [eu0, d53, hρ, ← hp0]; field_simp
  have vg0 : ⟪v0, g⟫ = 1 - H := by rw [ev0, d53, ← hq0, eH]; field_simp
  have uu0 : ⟪u0, -u⟫ = -(1 + n * ρ) := by rw [inner_neg_right, eu0, U0u]; field_simp
  have vu0 : ⟪v0, -u⟫ = -(H - b * s0 + m) := by rw [inner_neg_right, ev0, V0u]; field_simp
  have uA : ⟪u0, x 0 - x 3⟫ = 1 := by rw [eu0, lv 0 (by decide)]; field_simp
  have uB : ⟪u0, x 1 - x 3⟫ = 1 := by rw [eu0, lv 1 (by decide)]; field_simp
  have uE : ⟪u0, x 4 - x 3⟫ = t := by rw [eu0, ht]; field_simp
  have vA : ⟪v0, x 0 - x 3⟫ = 1 := by rw [ev0, lw 0 (by decide)]; field_simp
  have vB : ⟪v0, x 1 - x 3⟫ = 1 := by rw [ev0, lw 1 (by decide)]; field_simp
  have vE : ⟪v0, x 4 - x 3⟫ = s0 := by rw [ev0, es']; field_simp
  have inr : ∀ (α β : ℝ) (z : ℝ³), ⟪α • v0 - β • u0, z⟫ = α * ⟪v0, z⟫ - β * ⟪u0, z⟫ := fun α β z => by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have inn : ∀ (N : ℝ³) (q q' : Fin 7), ⟪N, x q - x q'⟫ = ⟪N, x q - x 3⟫ - ⟪N, x q' - x 3⟫ := fun N q q' => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have turnA : 0 ≤ det3 (x 0 - x 4) (x 1 - x 0) g * det3 (x 0 - x 4) (x 1 - x 0) (-u) := by
    refine cram ((1 - t) • v0 - (1 - s0) • u0) _ _ ?_ ?_ ?_ ?_
    · rw [inr, inn v0 0 4, inn u0 0 4, uA, uE, vA, vE]; ring
    · rw [inr, inn v0 1 0, inn u0 1 0, uA, uB, vA, vB]; ring
    · rw [inr, ug0, vg0]
      have h1 := mul_pos (sub_pos.2 t1) (sub_pos.2 H1)
      have h2 := mul_pos (sub_pos.2 s01) (sub_pos.2 ρ1)
      linear_combination h1 + h2
    · rw [inr, uu0, vu0]
      have h : J * ((1 - t) * -(H - b * s0 + m) - (1 - s0) * -(1 + n * ρ))
          = (s0 - t) * (J * b - (1 - c - k + J * m)) + (k - J * m) * (1 - s0) * (1 - ρ) := by
        have nt : n * ρ = m * ρ - b * t := by rw [← hn, ts]; ring
        rw [nt]; linear_combination (-(1 - t)) * e1 + (1 - s0) * A1
      have h1 := mul_nonneg (sub_pos.2 ts0).le (sub_pos.2 wide).le
      have h2 := mul_nonneg (mul_nonneg (sub_nonneg.2 km) (sub_pos.2 s01).le) (sub_pos.2 ρ1).le
      exact nonneg_of_mul_nonneg_right (h ▸ add_nonneg h1 h2) J0
  have turnB : 0 ≤ det3 (x 1 - x 0) (x 2 - x 1) g * det3 (x 1 - x 0) (x 2 - x 1) (-u) := by
    have u2 : ∀ N : ℝ³, ⟪N, x 2 - x 1⟫ = a⁻¹ * ⟪N, u⟫ - ⟪N, x 1 - x 3⟫ := fun N => by
      rw [inn N 2 1, eC, inv_mul_cancel_left₀ a0.ne']
    have uu : ⟪u0, u⟫ = 1 + n * ρ := by have h := uu0; rw [inner_neg_right] at h; linarith
    have vu : ⟪v0, u⟫ = H - b * s0 + m := by have h := vu0; rw [inner_neg_right] at h; linarith
    refine cram ((a - 1 - n * ρ) • v0 - (a - (H - b * s0 + m)) • u0) _ _ ?_ ?_ ?_ ?_
    · rw [inr, inn v0 1 0, inn u0 1 0, uA, uB, vA, vB]; ring
    · rw [inr, u2, u2, uu, vu, uB, vB]; field_simp; ring
    · rw [inr, ug0, vg0]
      have h1 := mul_pos βρ (sub_pos.2 H1)
      have h2 := mul_pos aS (sub_pos.2 ρ1)
      linear_combination h1 + h2
    · rw [inr, uu0, vu0]
      have := mul_nonneg a0.le (sub_pos.2 S1).le
      linear_combination this
  have turns : ∀ j : Fin 5, 0 ≤ turn x ![0, 1, 2, 3, 4] (k := 2) j g * turn x ![0, 1, 2, 3, 4] (k := 2) j (-u) := by
    intro j
    fin_cases j
    · exact turnB
    · have h : det3 (x 2 - x 1) (x 3 - x 2) (-u) = 0 := by
        have u3 : x 3 - x 2 = -(x 2 - x 3) := by abel
        rw [u3, s 2 1, eC', eu']
        simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      change 0 ≤ det3 (x 2 - x 1) (x 3 - x 2) g * det3 (x 2 - x 1) (x 3 - x 2) (-u)
      rw [h, mul_zero]
    · have h : det3 (x 3 - x 2) (x 4 - x 3) (-u) = 0 := by
        have u3 : x 3 - x 2 = -(x 2 - x 3) := by abel
        rw [u3, eC', he, eu']
        simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      change 0 ≤ det3 (x 3 - x 2) (x 4 - x 3) g * det3 (x 3 - x 2) (x 4 - x 3) (-u)
      rw [h, mul_zero]
    · change 0 ≤ det3 (x 4 - x 3) (x 0 - x 4) g * det3 (x 4 - x 3) (x 0 - x 4) (-u)
      have h1 : det3 (x 4 - x 3) (x 0 - x 4) g = -(J + k) * det3 p e q := by
        rw [s 0 4, eA', he, eg']
        simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h2 : det3 (x 4 - x 3) (x 0 - x 4) (-u) = -(k - J * m) * det3 p e q := by
        rw [s 0 4, eA', he, eu']
        simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h1, h2]
      have := mul_nonneg (mul_nonneg (add_pos J0 k0).le (sub_nonneg.2 km)) (mul_self_nonneg (det3 p e q))
      linear_combination this
    · exact turnA
  have key : 0 ≤ ⟪w0, -u⟫ := by
    refine (consecutiveCornersOfAnOutline 7 2 x ![0, 1, 2, 3, 4] r5 hL (-u)).2 w0 (mem_closure_iff.2 fun O oO wO => ?_)
    obtain ⟨w, hwO, hw⟩ := exists_view ![-U 0, -U 1, -U 2, -U 3, -U 4, V 0, V 1, V 2, V 3, V 4] w0 g (fun j => by
      have neg : ∀ n : ℝ³, ⟪n, w0⟫ ≤ 0 → ⟪n, g⟫ < 0 → 0 < ⟪-n, w0⟫ ∨ ⟪-n, w0⟫ = 0 ∧ 0 < ⟪-n, g⟫ := fun n h h' => by
        simp only [inner_neg_left, neg_pos, neg_eq_zero]
        rcases lt_or_eq_of_le h with h | h
        exacts [.inl h, .inr ⟨h, h'⟩]
      fin_cases j
      exacts [neg _ U0w.le (Ug 0), neg _ U1w (Ug 1), neg _ U2w.le (Ug 2), neg _ U3w.le (Ug 3), neg _ U4w.le (Ug 4),
        .inl (Vw 0), .inl (Vw 1), .inl (Vw 2), .inl (Vw 3), .inl (Vw 4)]) oO wO
    have wS : w ∈ S := by
      rw [hS]
      have h0 : 0 < ⟪-U 0, w⟫ := hw 0
      have h1 : 0 < ⟪-U 1, w⟫ := hw 1
      have h2 : 0 < ⟪-U 2, w⟫ := hw 2
      have h3 : 0 < ⟪-U 3, w⟫ := hw 3
      have h4 : 0 < ⟪-U 4, w⟫ := hw 4
      rw [inner_neg_left, neg_pos] at h0 h1 h2 h3 h4
      refine ⟨fun j => ?_, fun j => ?_⟩
      · fin_cases j
        exacts [h0, h1, h2, h3, h4]
      · fin_cases j
        exacts [hw 5, hw 6, hw 7, hw 8, hw 9]
    refine ⟨w, hwO, out w wS, fun j => ?_⟩
    have h1 := same_sign r5 out conv gS wS j
    change 0 ≤ turn x ![0, 1, 2, 3, 4] (k := 2) j w * turn x ![0, 1, 2, 3, 4] (k := 2) j (-u)
    have h2 := mul_nonneg h1.le (turns j)
    exact nonneg_of_mul_nonneg_left (b := turn x ![0, 1, 2, 3, 4] (k := 2) j g * turn x ![0, 1, 2, 3, 4] (k := 2) j g)
      (by linear_combination h2) (mul_self_pos.2 (right_ne_zero_of_mul h1.ne'))
  rw [inner_neg_right] at key
  linarith

/-- The theorem for one solid and every linear image of it. -/
theorem solid_loc (W : Ring x U V a b m i d f J c k) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 ≤ s1) (n0 : b * s1 ≤ m)
    (I : (1 - b) * k + m * (1 - J - c) < 0) (wide : 1 - c - k + J * m < J * b) (low : b * s0 ≤ H + m) (wall : b * (J + c + k - 1) < c * (a - 1 + b - m))
    (km : J * m ≤ k) (cj : c * (1 - i) ≤ J * d) : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j)) := fun A =>
  solid (W.map A) e1 e2 es s10 n0 I wide low wall km cj

theorem _root_.MinimalityExtra.bipyramidWithTheRingAgainstAQuadrilateralIsLocallyRupert :
    BipyramidWithTheRingAgainstAQuadrilateralIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 n0 I wide low wall km cj A
  have W : Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solid_loc W e1 e2 es s10 n0 I wide low wall km cj A

/-! ### A ring row against the quadrilateral -/

set_option maxHeartbeats 1000000 in
theorem solid_row (W : Ring x U V a b m i d f J c k) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1) (mb : b * s1 < m) (v1 : 1 - f - i * (a - m) < (i * b - d) * s1)
    (I : (1 - b) * k + m * (1 - J - c) < 0) (wide : 1 - c - k + J * m < J * b) (low : b * s0 ≤ H + m) (wall : b * (J + c + k - 1) < c * (a - 1 + b - m))
    (Kp : 0 < b * (1 - i) - d * (a - 1)) (km : J * m < k) (cj : J * d < c * (1 - i)) (b1 : 1 ≤ b) (Jc : 1 ≤ J + c) {R Wd w : ℝ} (hR : (1 - J) * R = k + c * s1)
    (hW : J * Wd = J * (b - m) - (1 - c - k)) (hw : c * w = (1 - J) * b)
    (test : max 1 w * (a * (m - b * s1) * (a - 1 - (m - b * s1) - (R - 1))) < Wd * w * ((a - 1) * R - (m - b * s1))) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have i1 : i < 1 := iJ.trans J1
  have J0 : 0 < J := i0.trans iJ
  have ev := W.ev
  have sh := fun (n : ℝ³) (p q : Fin 7) => PentagonAlongAnApexEdge.shift n (x p) (x q) (x 3)
  -- the face `015`
  obtain ⟨p0, hp0⟩ : ∃ y, y = ⟪U 0, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P0 : 0 < p0 := hp0 ▸ off' W.a0 5 3
  obtain ⟨t, ht⟩ : ∃ t, ⟪U 0, x 4 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  obtain ⟨ρ, hρ⟩ : ∃ t, ⟪U 0, x 6 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  have lv : ∀ j : Fin 7, j ∈ ({0, 1, 5} : Finset (Fin 7)) → ⟪U 0, x j - x 3⟫ = p0 := fun j hj => by
    have := on W.a0 j 5 hj
    rw [sh, ← hp0] at this; linarith
  have A1 : J + c * t + k * ρ = 1 := by
    have e := (ev (U 0)).2.1
    rw [lv 0 (by decide), ← hp0, ht, hρ] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have B1 : i - d * t + f * ρ = 1 := by
    have e := (ev (U 0)).2.2
    rw [lv 1 (by decide), ← hp0, ht, hρ] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have N0 : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
  have eg : ρ * (c * f + d * k) = c * (1 - i) + d * (1 - J) := by linear_combination d * A1 + c * B1
  have et : t * (c * f + d * k) = (1 - J) * f - (1 - i) * k := by linear_combination f * A1 - k * B1
  have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1))
  have ρ0 : 0 < ρ := pos_of_mul_pos_left (b := c * f + d * k) (eg ▸ D0) N0.le
  have ts : t = s1 * ρ := by
    refine mul_right_cancel₀ N0.ne' ?_
    linear_combination et - es - s1 * eg
  have t0 : 0 ≤ t := ts ▸ mul_nonneg s10.le ρ0.le
  have ρ1 : ρ < 1 := by
    have h1 : ⟪U 0, x 6 - x 5⟫ < 0 := off W.a0 6 5
    rw [sh, hρ, ← hp0] at h1
    exact lt_of_mul_lt_mul_right (a := p0) (by linarith) P0.le
  have t1 : t < 1 := by
    have h1 : ⟪U 0, x 4 - x 5⟫ < 0 := off W.a0 4 5
    rw [sh, ht, ← hp0] at h1
    exact lt_of_mul_lt_mul_right (a := p0) (by linarith) P0.le
  -- the face `016`
  obtain ⟨q0, hq0⟩ : ∃ y, y = ⟪V 0, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q0 : 0 < q0 := hq0 ▸ off' W.b0 6 3
  obtain ⟨H', hH⟩ : ∃ t, ⟪V 0, x 5 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  obtain ⟨s', hs'⟩ : ∃ t, ⟪V 0, x 4 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  have lw : ∀ j : Fin 7, j ∈ ({0, 1, 6} : Finset (Fin 7)) → ⟪V 0, x j - x 3⟫ = q0 := fun j hj => by
    have := on W.b0 j 6 hj
    rw [sh, ← hq0] at this; linarith
  have A2 : J * H' + c * s' + k = 1 := by
    have e := (ev (V 0)).2.1
    rw [lw 0 (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have B2 : i * H' - d * s' + f = 1 := by
    have e := (ev (V 0)).2.2
    rw [lw 1 (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have es0 : s' = s0 := by
    have h : (s' - s0) * (J * d + c * i) = 0 := by linear_combination i * A2 - i * e1 - J * B2 + J * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (add_pos (mul_pos J0 d0) (mul_pos c0 i0)).ne')
  have HH : H' = H := by
    have h : J * (H' - H) = 0 := by rw [es0] at A2; linear_combination A2 - e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left J0.ne')
  have eH : ⟪V 0, x 5 - x 3⟫ = H * q0 := hH.trans (by rw [HH])
  have es' : ⟪V 0, x 4 - x 3⟫ = s0 * q0 := hs'.trans (by rw [es0])
  have H1 : H < 1 := by
    have h1 : ⟪V 0, x 5 - x 6⟫ < 0 := off W.b0 5 6
    rw [sh, eH, ← hq0] at h1
    exact lt_of_mul_lt_mul_right (a := q0) (by linarith) Q0.le
  have s01 : s0 < 1 := by
    have h1 : ⟪V 0, x 4 - x 6⟫ < 0 := off W.b0 4 6
    rw [sh, es', ← hq0] at h1
    exact lt_of_mul_lt_mul_right (a := q0) (by linarith) Q0.le
  -- inequalities between the numbers
  have K : 0 < i * c + J * d := add_pos (mul_pos i0 c0) (mul_pos J0 d0)
  have eδ : (i * c + J * d) * (s0 - s1) * ρ = (J - i) * (1 - ρ) := by
    linear_combination (-J * ρ) * e2 + (i * ρ) * e1 + J * B1 - i * A1 + (i * c + J * d) * ts
  have s1s0 : s1 < s0 := by
    have h1 : 0 < (i * c + J * d) * (s0 - s1) * ρ := eδ ▸ mul_pos (sub_pos.2 iJ) (sub_pos.2 ρ1)
    exact sub_pos.1 (pos_of_mul_pos_right (pos_of_mul_pos_left h1 ρ0.le) K.le)
  have ts0 : t < s0 := by
    have h1 := mul_le_of_le_one_right s10.le ρ1.le
    linarith
  -- `R`, `W`, `w`
  have ρR : ρ * R = 1 := by
    have h : (1 - J) * (ρ * R - 1) = 0 := by rw [ts] at A1; linear_combination ρ * hR + A1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 J1).ne')
  have R1 : 1 < R := by
    have R0 : 0 < R := pos_of_mul_pos_right (ρR ▸ one_pos) ρ0.le
    have := mul_lt_mul_of_pos_right ρ1 R0
    linarith
  have Wd0 : 0 < Wd := pos_of_mul_pos_right (a := J) (by rw [hW]; linarith) J0.le
  have w0 : 0 < w := pos_of_mul_pos_right (hw ▸ mul_pos (sub_pos.2 J1) b0) c0.le
  have hf : f = (1 - i) * R + d * s1 := by
    have h : (1 - J) * (f - ((1 - i) * R + d * s1)) = 0 := by linear_combination -es - (1 - i) * hR
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 J1).ne')
  have hk : k = (1 - J) * R - c * s1 := by linear_combination -hR
  have fd : (1 - i) * (1 - c - k) < J * (f - d) := by
    have s11 : s1 < 1 := s1s0.trans s01
    have h : J * (f - d) - (1 - i) * (1 - c - k) = (1 - i) * (R - 1) + (c * (1 - i) - J * d) * (1 - s1) := by rw [hf, hk]; ring
    have h1 := mul_pos (sub_pos.2 i1) (sub_pos.2 R1)
    have h2 := mul_pos (sub_pos.2 cj) (sub_pos.2 s11)
    linarith
  have n0' : 0 < m - b * s1 := sub_pos.2 mb
  have βn : m - b * s1 < a - 1 := by
    have h : c * (a - 1 - (m - b * s1)) = (c * (a - 1 + b - m) - b * (J + c + k - 1)) + b * ((1 - J) * (R - 1)) := by rw [hk]; ring
    have := mul_nonneg b0.le (mul_nonneg (sub_pos.2 J1).le (sub_pos.2 R1).le)
    exact sub_pos.1 (pos_of_mul_pos_right (a := c) (by rw [h]; linarith) c0.le)
  obtain ⟨n, hn⟩ : ∃ n, m - b * s1 = n := ⟨_, rfl⟩
  rw [hn] at n0' βn test
  have nρ0 : 0 ≤ n * ρ := mul_nonneg n0'.le ρ0.le
  -- the views between `u` and `u + W g`
  obtain ⟨u, hu⟩ : ∃ u, u = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) := ⟨_, rfl⟩
  have eu : ∀ z : ℝ³, ⟪z, u⟫ = ⟪z, x 5 - x 3⟫ - b * ⟪z, x 4 - x 3⟫ + m * ⟪z, x 6 - x 3⟫ := fun z => by
    rw [hu]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  have uC : u = a • (x 2 - x 3) := by rw [hu, W.hm]; module
  have eC : ∀ z : ℝ³, ⟪z, u⟫ = a * ⟪z, x 2 - x 3⟫ := fun z => by rw [uC, real_inner_smul_right]
  have U0u : ⟪U 0, u⟫ = (1 + n * ρ) * p0 := by rw [eu, ← hp0, ht, hρ, ← hn, ts]; ring
  have V0u : ⟪V 0, u⟫ = (H - b * s0 + m) * q0 := by rw [eu, eH, es', ← hq0]; ring
  have U1u : 0 < ⟪U 1, u⟫ := eC (U 1) ▸ mul_pos a0 (off' W.a1 2 3)
  have V1u : 0 < ⟪V 1, u⟫ := eC (V 1) ▸ mul_pos a0 (off' W.b1 2 3)
  have U2u : ⟪U 2, u⟫ = 0 := by
    have h : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
    rw [eC, h, mul_zero]
  have V2u : ⟪V 2, u⟫ = 0 := by
    have h : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
    rw [eC, h, mul_zero]
  have U1g : 0 < ⟪U 1, x 6 - x 3⟫ := by
    obtain ⟨p1, hp1⟩ : ∃ y, y = ⟪U 1, x 5 - x 3⟫ := ⟨_, rfl⟩
    have P1 : 0 < p1 := hp1 ▸ off' W.a1 5 3
    obtain ⟨y, hy⟩ : ∃ t, ⟪U 1, x 4 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
    obtain ⟨G, hG⟩ : ∃ t, ⟪U 1, x 6 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
    have l1 : ∀ j : Fin 7, j ∈ ({1, 2, 5} : Finset (Fin 7)) → ⟪U 1, x j - x 3⟫ = p1 := fun j hj => by
      have := on W.a1 j 5 hj
      rw [sh, ← hp1] at this; linarith
    have C4 : a = 1 - b * y + m * G := by
      have e := (ev (U 1)).1
      rw [l1 2 (by decide), ← hp1, hy, hG] at e
      exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
    have B4 : i - d * y + f * G = 1 := by
      have e := (ev (U 1)).2.2
      rw [l1 1 (by decide), ← hp1, hy, hG] at e
      exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
    have eK : b * (1 - i) - d * (a - 1) = (b * f - d * m) * G := by linear_combination -d * C4 - b * B4
    rw [hG]; exact mul_pos (pos_of_mul_pos_right (eK ▸ Kp) L0.le) P1
  have V1g : 0 < ⟪V 1, x 6 - x 3⟫ := off' W.b1 6 3
  -- the face `045`
  obtain ⟨p4, hp4⟩ : ∃ y, y = ⟪U 4, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P4 : 0 < p4 := hp4 ▸ off' W.a4 5 3
  obtain ⟨g4, hg4⟩ : ∃ y, y = ⟪U 4, x 6 - x 3⟫ := ⟨_, rfl⟩
  have eE4 : ⟪U 4, x 4 - x 3⟫ = p4 := by
    have := on W.a4 4 5
    rw [sh, ← hp4] at this; linarith
  have kg4 : k * g4 = (1 - J - c) * p4 := by
    have eA : ⟪U 4, x 0 - x 3⟫ = p4 := by
      have := on W.a4 0 5
      rw [sh, ← hp4] at this; linarith
    have e := (ev (U 4)).2.1
    rw [eA, eE4, ← hp4, ← hg4] at e
    linear_combination -e
  have U4u : ⟪U 4, u⟫ < 0 := by
    have h : k * ⟪U 4, u⟫ = ((1 - b) * k + m * (1 - J - c)) * p4 := by
      rw [eu, eE4, ← hp4, ← hg4]; linear_combination m * kg4
    exact neg_of_mul_neg_right (h ▸ mul_neg_of_neg_of_pos I P4) k0.le
  have g40 : g4 ≤ 0 := by
    have h1 := mul_nonneg (sub_nonneg.2 Jc) P4.le
    exact nonpos_of_mul_nonpos_right (a := k) (by linarith) k0
  -- the face `046`
  obtain ⟨q4, hq4⟩ : ∃ y, y = ⟪V 4, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q4 : 0 < q4 := hq4 ▸ off' W.b4 6 3
  have V4u : ⟪V 4, u⟫ = -(Wd * q4) := by
    have eE : ⟪V 4, x 4 - x 3⟫ = q4 := by
      have := on W.b4 4 6
      rw [sh, ← hq4] at this; linarith
    have eA4 : ⟪V 4, x 0 - x 3⟫ = q4 := by
      have := on W.b4 0 6
      rw [sh, ← hq4] at this; linarith
    have h : J * ⟪V 4, u⟫ = J * -(Wd * q4) := by
      have e := (ev (V 4)).2.1
      rw [eA4, eE, ← hq4] at e
      rw [eu, eE, ← hq4]; linear_combination -e + q4 * hW
    exact mul_left_cancel₀ J0.ne' h
  have U2g : ⟪U 2, x 6 - x 3⟫ < 0 := off W.a2 6 3
  have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
  have V2g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
  have V2p : ⟪V 2, x 5 - x 3⟫ < 0 := off W.b2 5 3
  have near : ∀ κ : ℝ, 0 ≤ κ → κ < Wd → ∀ O : Set ℝ³, IsOpen O → u + κ • (x 6 - x 3) ∈ O → ∃ w ∈ O, HasOutline x w ![0, 5, 2, 6] := by
    intro κ κ0 κW O oO uO
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 / (1 + |H|) := ⟨_, rfl⟩
    have τ0 : 0 < τ := hτ ▸ by positivity
    have τH : 0 < 1 + τ * H := by
      have h : τ * (1 + |H|) = 1 := by rw [hτ]; field_simp
      have := mul_le_mul_of_nonneg_left (neg_abs_le H) τ0.le
      linarith
    obtain ⟨v, hv⟩ : ∃ v, v = (x 6 - x 3) + τ • (x 5 - x 3) := ⟨_, rfl⟩
    have ev' : ∀ z : ℝ³, ⟪z, v⟫ = ⟪z, x 6 - x 3⟫ + τ * ⟪z, x 5 - x 3⟫ := fun z => by rw [hv, inner_add_right, real_inner_smul_right]
    have at' : ∀ z : ℝ³, ⟪z, u + κ • (x 6 - x 3)⟫ = ⟪z, u⟫ + κ * ⟪z, x 6 - x 3⟫ := fun z => by rw [inner_add_right, real_inner_smul_right]
    obtain ⟨y, hy⟩ : ∃ y, y = u + κ • (x 6 - x 3) := ⟨_, rfl⟩
    rw [← hy] at at' uO
    obtain ⟨w', wO, hw'⟩ := exists_view ![U 0, U 1, -U 2, -U 4, V 0, V 1, -V 2, -V 4] y v (fun j => by
      fin_cases j
      · left; change 0 < ⟪U 0, y⟫
        rw [at', U0u, hρ]; exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) P0) (mul_nonneg κ0 (mul_pos ρ0 P0).le)
      · left; change 0 < ⟪U 1, y⟫
        rw [at']; exact add_pos_of_pos_of_nonneg U1u (mul_nonneg κ0 U1g.le)
      · change 0 < ⟪-U 2, y⟫ ∨ ⟪-U 2, y⟫ = 0 ∧ 0 < ⟪-U 2, v⟫
        rw [inner_neg_left, inner_neg_left, at', U2u, ev', U2p, zero_add]
        rcases lt_or_eq_of_le κ0 with h | h
        · left; exact neg_pos.2 (mul_neg_of_pos_of_neg h U2g)
        · right; exact ⟨by rw [← h, zero_mul, neg_zero], by linarith⟩
      · left; change 0 < ⟪-U 4, y⟫
        rw [inner_neg_left, at', ← hg4]; exact neg_pos.2 (add_neg_of_neg_of_nonpos U4u (mul_nonpos_of_nonneg_of_nonpos κ0 g40))
      · change 0 < ⟪V 0, y⟫ ∨ ⟪V 0, y⟫ = 0 ∧ 0 < ⟪V 0, v⟫
        have e : ⟪V 0, y⟫ = (H - b * s0 + m + κ) * q0 := by rw [at', V0u, ← hq0]; ring
        rcases lt_or_eq_of_le (show 0 ≤ H - b * s0 + m + κ by linarith) with h | h
        · left; rw [e]; exact mul_pos h Q0
        · right
          rw [e, ← h, zero_mul, ev', eH, ← hq0]
          exact ⟨rfl, by linear_combination mul_pos τH Q0⟩
      · left; change 0 < ⟪V 1, y⟫
        rw [at']; exact add_pos_of_pos_of_nonneg V1u (mul_nonneg κ0 V1g.le)
      · right; change ⟪-V 2, y⟫ = 0 ∧ 0 < ⟪-V 2, v⟫
        simp only [inner_neg_left, at', V2u, ev', V2g, mul_neg, neg_zero, mul_zero, add_zero, zero_add]
        exact ⟨trivial, neg_pos.2 (mul_neg_of_pos_of_neg τ0 V2p)⟩
      · left; change 0 < ⟪-V 4, y⟫
        rw [inner_neg_left, at', V4u, ← hq4]
        have := mul_pos (sub_pos.2 κW) Q4
        linear_combination this) oO uO
    have h0 : 0 < ⟪U 0, w'⟫ := hw' 0
    have h1 : 0 < ⟪U 1, w'⟫ := hw' 1
    have h2 : 0 < ⟪-U 2, w'⟫ := hw' 2
    have h4 : 0 < ⟪-U 4, w'⟫ := hw' 3
    have g0 : 0 < ⟪V 0, w'⟫ := hw' 4
    have g1 : 0 < ⟪V 1, w'⟫ := hw' 5
    have g2 : 0 < ⟪-V 2, w'⟫ := hw' 6
    have g4' : 0 < ⟪-V 4, w'⟫ := hw' 7
    rw [inner_neg_left, neg_pos] at h2 h4 g2 g4'
    have w'0 : w' ≠ 0 := fun e => by rw [e, inner_zero_right] at h0; exact lt_irrefl _ h0
    refine ⟨w', wO, outline_of W w'0 _ ![0, 1, 6, 5] ![4, 2, 7, 9] (fun j => ?_) (fun j => ?_) (by decide)⟩
    · fin_cases j
      exacts [h0, h1, g1, g0]
    · fin_cases j
      exacts [h4, h2, g2, g4']
  -- the rows at the two ends
  have at0 : u + (0 : ℝ) • (x 6 - x 3) = u := by rw [zero_smul, add_zero]
  obtain ⟨q06, q26, -⟩ := quad_rows W (turn_one W le_rfl (by rw [hu, zero_smul, add_zero])) wall hL
    (fun O oO uO => near 0 le_rfl Wd0 O oO (at0.symm ▸ uO))
  obtain ⟨y, hy⟩ : ∃ y, y = u + Wd • (x 6 - x 3) := ⟨_, rfl⟩
  obtain ⟨-, -, q50⟩ := quad_rows W (u := y) (turn_one W Wd0.le (by rw [hy, hu])) wall hL (fun O oO yO => by
    have c : Continuous fun κ : ℝ => u + κ • (x 6 - x 3) := by fun_prop
    have h : Wd ∈ closure (Set.Ioo (0 : ℝ) Wd) := by
      rw [closure_Ioo Wd0.ne]; exact Set.right_mem_Icc.2 Wd0.le
    obtain ⟨κ, κO, κ0, κW⟩ := mem_closure_iff.1 h _ (oO.preimage c) (show u + Wd • (x 6 - x 3) ∈ O from hy ▸ yO)
    exact near κ κ0.le κW O oO κO)
  have row := StoppedWall.row_apices W (es ▸ mul_pos s10 (add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1)))) km Jc b1 fd hL
  -- the coordinates along the edge `36`
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  obtain ⟨X, hX⟩ : ∃ X, ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, ⟪x 2 - x 3, x 6 - x 3⟫ = Z * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨S, hS⟩ : ∃ S, ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨-, hXS, -, Z0, s1S, -, -⟩ := ApexEdgeHeights.heights W ⟨e1, e2, es, s10, mb, v1, Kp⟩ hL hX hZ hS
  obtain ⟨G, hG⟩ : ∃ G, ⟪x 6 - x 3, x 6 - x 3⟫ = G := ⟨_, rfl⟩
  rw [hG] at G0 hX hZ hS
  have bS : b * s1 ≤ b * S := mul_le_mul_of_nonneg_left s1S b0.le
  -- the products with `u`
  obtain ⟨P, hP⟩ : ∃ P, ⟪u, x 5 - x 3⟫ = P := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, ⟪u, x 4 - x 3⟫ = E := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t', ⟪u, x 6 - x 3⟫ = t' := ⟨_, rfl⟩
  have tX : t' = (X - b * S + m) * G := by
    rw [← ht', real_inner_comm, eu, real_inner_comm (x 5 - x 3), real_inner_comm (x 4 - x 3), hX, hS, hG]; ring
  have t0 : 0 < t' := by
    rw [← ht', uC, real_inner_smul_left, hZ]; exact mul_pos a0 (mul_pos Z0 G0)
  have ue : ∀ q : Fin 7, ⟪u, x q - x 3⟫ = ⟪x q - x 3, u⟫ := fun q => real_inner_comm _ _
  have uA : ⟪u, x 0 - x 3⟫ = J * P + c * E + k * t' := by
    rw [ue, real_inner_comm, ← hP, ← hE, ← ht', (ev u).2.1]
  have uB : ⟪u, x 1 - x 3⟫ = i * P - d * E + f * t' := by
    rw [ue, real_inner_comm, ← hP, ← hE, ← ht', (ev u).2.2]
  have uC' : a * ⟪u, x 2 - x 3⟫ = P - b * E + m * t' := by
    have h : ⟪u, u⟫ = a * ⟪u, x 2 - x 3⟫ := eC u
    rw [← h, eu, hP, hE, ht']
  have rB : ⟪u, x 1 - x 3⟫ - P ≤ 0 := by
    have h : x 1 - x 5 = (x 1 - x 3) - (x 5 - x 3) := (sub_sub_sub_cancel_right _ _ _).symm
    have h' : x 3 - x 2 = -(x 2 - x 3) := by abel
    have eq : a * ⟪x 1 - x 5, x 3 - x 2⟫ = -(⟪u, x 1 - x 3⟫ - P) := by
      rw [h', inner_neg_right, mul_neg, ← real_inner_smul_right, ← uC, real_inner_comm, h, inner_sub_right, hP]
    have := mul_nonneg a0.le row
    linarith
  -- `Y`, `Z'`: the products of `u` with `-(R g - p)` and `-(y - b s1 g)`
  obtain ⟨Y, hY⟩ : ∃ Y, P - R * t' = Y := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z', b * s1 * t' - b * E = Z' := ⟨_, rfl⟩
  have eP : P = Y + R * t' := by linear_combination hY
  have eE : b * E = b * s1 * t' - Z' := by linear_combination -hZ'
  have r1 : d * Z' ≤ b * (1 - i) * Y := by
    have h : b * (⟪u, x 1 - x 3⟫ - P) = d * Z' - b * (1 - i) * Y := by
      rw [uB, eP, hf]; linear_combination (-d) * eE
    have := mul_nonpos_of_nonneg_of_nonpos b0.le rB
    linarith
  have r2 : b * J * Y + b * (R - 1) * t' ≤ c * Z' := by
    have h : b * ⟪u, x 6 - x 0⟫ = c * Z' - (b * J * Y + b * (R - 1) * t') := by
      have e : x 6 - x 0 = (x 6 - x 3) - (x 0 - x 3) := (sub_sub_sub_cancel_right _ _ _).symm
      rw [e, inner_sub_right, ht', uA, eP, hk]; linear_combination (-c) * eE
    have := mul_nonneg b0.le q06
    linarith
  have r3 : Y + Z' ≤ (a - 1 - n - (R - 1)) * t' := by
    have h : a * ⟪u, x 6 - x 2⟫ = (a - 1 - n - (R - 1)) * t' - (Y + Z') := by
      have e : x 6 - x 2 = (x 6 - x 3) - (x 2 - x 3) := (sub_sub_sub_cancel_right _ _ _).symm
      rw [e, inner_sub_right, ht', mul_sub, uC', eP, ← hn]; linear_combination eE
    have := mul_nonneg a0.le q26
    linarith
  have r4 : b * Wd * G * ((1 - J) * (R - X) + c * (S - s1)) ≤ b * (1 - J) * Y + c * Z' := by
    have h : b * ⟪y, x 5 - x 0⟫ = b * (1 - J) * Y + c * Z' - b * Wd * G * ((1 - J) * (R - X) + c * (S - s1)) := by
      have e : x 5 - x 0 = (x 5 - x 3) - (x 0 - x 3) := (sub_sub_sub_cancel_right _ _ _).symm
      have g5 : ⟪x 6 - x 3, x 5 - x 3⟫ = X * G := by rw [real_inner_comm, hX]
      have g0 : ⟪x 6 - x 3, x 0 - x 3⟫ = (J * X + c * S + k) * G := by
        rw [(ev (x 6 - x 3)).2.1, g5, real_inner_comm _ (x 6 - x 3), hS, hG]; ring
      rw [e, hy, inner_add_left, real_inner_smul_left, inner_sub_right u (x 5 - x 3) (x 0 - x 3), inner_sub_right (x 6 - x 3) (x 5 - x 3) (x 0 - x 3), hP, uA, g5, g0, eP, hk]; linear_combination (-c) * eE
    have := mul_nonneg b0.le q50
    linarith
  -- the end
  have r0 : 0 < R - 1 := sub_pos.2 R1
  have Z'0 : 0 < Z' := by
    have h1 := mul_le_mul_of_nonneg_left r1 J0.le
    have h2 := mul_le_mul_of_nonneg_left r2 (sub_pos.2 i1).le
    have h3 := mul_pos (mul_pos (mul_pos b0 (sub_pos.2 i1)) r0) t0
    have h4 : 0 < (c * (1 - i) - J * d) * Z' := by linear_combination h1 + h2 + h3
    exact pos_of_mul_pos_right h4 (sub_pos.2 cj).le
  have Y0 : 0 < Y := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos d0 Z'0) r1) (mul_pos b0 (sub_pos.2 i1)).le
  have r5 : Wd * G * (w * (R - X) + b * (S - s1)) ≤ w * Y + Z' := by
    refine le_of_mul_le_mul_left ?_ c0
    have e : c * (Wd * G * (w * (R - X) + b * (S - s1))) = b * Wd * G * ((1 - J) * (R - X) + c * (S - s1)) := by linear_combination (Wd * G * (R - X)) * hw
    have e' : c * (w * Y + Z') = b * (1 - J) * Y + c * Z' := by linear_combination Y * hw
    rw [e, e']; exact r4
  have β0 : 0 < a - 1 := n0'.trans βn
  have T0 : 0 < a - 1 - n - (R - 1) := pos_of_mul_pos_left (lt_of_lt_of_le (add_pos Y0 Z'0) r3) t0.le
  have βX : (a - 1) * X ≤ n := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, X - b * S + m = τ := ⟨_, rfl⟩
  have βτ : (a - 1) * τ ≤ a * n := by
    have h1 := mul_le_mul_of_nonneg_left (show τ ≤ X + n by linarith) β0.le
    linear_combination h1 + βX
  have key : w * Wd * (R - X) ≤ max 1 w * ((a - 1 - n - (R - 1)) * τ) := by
    refine le_of_mul_le_mul_right ?_ G0
    have h1 := mul_nonneg (mul_nonneg Wd0.le G0.le) (mul_nonneg b0.le (sub_nonneg.2 s1S))
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 w) Y0.le
    have h3 := mul_le_mul_of_nonneg_right (le_max_left 1 w) Z'0.le
    have h4 := mul_le_mul_of_nonneg_left r3 (show 0 ≤ max 1 w from zero_le_one.trans (le_max_left 1 w))
    rw [tX, hτ] at h4
    linear_combination r5 + h1 + h2 + h3 + h4
  have h1 := mul_le_mul_of_nonneg_left key β0.le
  have h2 := mul_le_mul_of_nonneg_left βτ (mul_nonneg (show 0 ≤ max 1 w from zero_le_one.trans (le_max_left 1 w)) T0.le)
  have h3 := mul_le_mul_of_nonneg_left (show (a - 1) * R - n ≤ (a - 1) * (R - X) by linarith) (mul_nonneg w0.le Wd0.le)
  exact absurd test (not_lt.2 (by linear_combination h1 + h2 + h3))

theorem _root_.MinimalityExtra.bipyramidWithARingRowAgainstAQuadrilateralIsLocallyRupert :
    BipyramidWithARingRowAgainstAQuadrilateralIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 R Wd w a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 mb v1 I wide low wall K km cj b1' Jc hR hW hw test A
  have W : Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solid_row (W.map A) e1 e2 es s10 mb v1 I wide low wall K km cj b1' Jc hR hW hw test

/-! ### An example -/

/-- A solid with `b = 1`, `b (1 - i) < d (a - 1)` and `c (1 - i) = J d`. -/
noncomputable def exX : Fin 7 → ℝ³ := ![!₂[3 / 4, 1, 3 / 4], !₂[5 / 8, -(1 / 2), 5 / 4], !₂[2 / 5, -(2 / 5), 3 / 10], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def exU : Fin 5 → ℝ³ := ![!₂[52, 1, 16], !₂[28, -51, -12], !₂[0, -3, -4], !₂[0, 0, -1], !₂[1, 1, -1]]

noncomputable def exV : Fin 5 → ℝ³ := ![!₂[-4, 11, 32], !₂[-36, -43, 4], !₂[-1, -1, 0], !₂[-1, 0, 0], !₂[-1, 1, 1]]

theorem ex_face {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ} (h : ∀ j, (j ∈ t → ⟪n, exX j⟫ = v) ∧ (j ∉ t → ⟪n, exX j⟫ < v)) : IsOuterNormal exX t n :=
  fun i hi j => ⟨fun hj => by rw [(h j).1 hj, (h i).1 hi], fun hj => by rw [(h i).1 hi]; exact (h j).2 hj⟩

theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (exX j)) := by
  refine bipyramidWithTheRingAgainstAQuadrilateralIsLocallyRupert exX exU exV (5 / 2) 1 (3 / 4) (5 / 8) (1 / 2) (5 / 4) (3 / 4) 1 (3 / 4) (-(1 / 8)) (11 / 32) (1 / 16)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A
  · refine ex_face (v := 52) fun j => ?_
    fin_cases j <;> simp [exX, exU, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ex_face (v := 28) fun j => ?_
    fin_cases j <;> simp [exX, exU, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ex_face (v := 0) fun j => ?_
    fin_cases j <;> simp [exX, exU, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ex_face (v := 0) fun j => ?_
    fin_cases j <;> simp [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ex_face (v := 1) fun j => ?_
    fin_cases j <;> simp [exX, exU, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ex_face (v := 32) fun j => ?_
    fin_cases j <;> simp [exX, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ex_face (v := 4) fun j => ?_
    fin_cases j <;> simp [exX, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ex_face (v := 0) fun j => ?_
    fin_cases j <;> simp [exX, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ex_face (v := 0) fun j => ?_
    fin_cases j <;> simp [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ex_face (v := 1) fun j => ?_
    fin_cases j <;> simp [exX, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · ext q
    fin_cases q <;> simp [exX]; norm_num
  · ext q
    fin_cases q <;> simp [exX]
  · ext q
    fin_cases q <;> simp [exX]

/-- A solid for the second theorem. -/
noncomputable def rowX : Fin 7 → ℝ³ := ![!₂[1 / 2, 3 / 2, 1 / 2], !₂[1 / 4, -(15 / 16), 9 / 8], !₂[1 / 4, -(19 / 16), 3 / 16], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def rowU : Fin 5 → ℝ³ := ![!₂[23, 2, 17], !₂[99, -60, 16], !₂[0, -3, -19], !₂[0, 0, -1], !₂[1, 1, -2]]

noncomputable def rowV : Fin 5 → ℝ³ := ![!₂[3, 2, 9], !₂[-233, -60, 16], !₂[-19, -4, 0], !₂[-1, 0, 0], !₂[-2, 1, 1]]

private theorem rowX_face {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ} (h : ∀ j, (j ∈ t → ⟪n, rowX j⟫ = v) ∧ (j ∉ t → ⟪n, rowX j⟫ < v)) : IsOuterNormal rowX t n :=
  fun i hi j => ⟨fun hj => by rw [(h j).1 hj, (h i).1 hi], fun hj => by rw [(h i).1 hi]; exact (h j).2 hj⟩

private theorem row_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (rowX j)) := by
  refine bipyramidWithARingRowAgainstAQuadrilateralIsLocallyRupert rowX rowU rowV 4 (19 / 4) (3 / 4) (1 / 4) (15 / 16) (9 / 8) (1 / 2) (3 / 2) (1 / 2) (1 / 3) (2 / 9) (2 / 17) (23 / 17) 6 (19 / 12)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [max_eq_right (by norm_num)]; norm_num) A
  · refine rowX_face (v := 23) fun j => ?_
    fin_cases j <;> simp [rowX, rowU, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine rowX_face (v := 99) fun j => ?_
    fin_cases j <;> simp [rowX, rowU, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine rowX_face (v := 0) fun j => ?_
    fin_cases j <;> simp [rowX, rowU, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine rowX_face (v := 0) fun j => ?_
    fin_cases j <;> simp [rowX, rowU, PiLp.inner_apply, Fin.sum_univ_three]
  · refine rowX_face (v := 1) fun j => ?_
    fin_cases j <;> simp [rowX, rowU, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine rowX_face (v := 9) fun j => ?_
    fin_cases j <;> simp [rowX, rowV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine rowX_face (v := 16) fun j => ?_
    fin_cases j <;> simp [rowX, rowV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine rowX_face (v := 0) fun j => ?_
    fin_cases j <;> simp [rowX, rowV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine rowX_face (v := 0) fun j => ?_
    fin_cases j <;> simp [rowX, rowV, PiLp.inner_apply, Fin.sum_univ_three]
  · refine rowX_face (v := 1) fun j => ?_
    fin_cases j <;> simp [rowX, rowV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · ext q
    fin_cases q <;> simp [rowX] <;> norm_num
  · ext q
    fin_cases q <;> simp [rowX]
  · ext q
    fin_cases q <;> simp [rowX]

end RingAgainstQuadrilateral

end MinimalityExtra
