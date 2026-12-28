module

public import MinimalityExtra.StoppedWall

/-!
# A bipyramid over a pentagon: the heights at the edges `34` and `36`

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`, and `C` is the vector from `3` to `2`.

The first fact of `StoppedWall.heights` under fewer inequalities: neither `1 < b` nor `1 ≤ J + c` is used.

- `Numbers`: the inequalities between the letters that the heights use.
- `setup`: the solid numbered for `HeightsInTheViewsInAFacePlane`.
- `heights`: the heights of `4`, `5`, `2` along the edge `36`, and the angle at `3`.
- `lower_than`: `2` is below `6` along the edge `23`, and below `5`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset

namespace MinimalityExtra

namespace ApexEdgeHeights

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring)
open PlaneThroughTwoEdges (Bip)
open AnglesOfABipyramid (bip_of)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 : ℝ}

/-- `H`, `s0` belong to the face `016`, `s1` to the face `015`. -/
structure Numbers (a b m i d f J c k H s0 s1 : ℝ) : Prop where
  e1 : J * H + c * s0 + k = 1
  e2 : i * H - d * s0 + f = 1
  es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  s10 : 0 < s1
  mb : b * s1 < m
  v1 : 1 - f - i * (a - m) < (i * b - d) * s1
  K : 0 < b * (1 - i) - d * (a - 1)

theorem setup (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) (hL : ¬ IsLocallyRupert (univ.image x)) :
    ∃ (y : Fin 7 → ℝ³) (α σ : ℝ), y = x ∘ ![2, 3, 4, 0, 1, 6, 5] ∧ FourWalls.Early y ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1] α (1 - s1) ∧
      Bip y σ 5 6 ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1] ∧ ¬ IsLocallyRupert (univ.image y) ∧ ⟪U 1, y 1 - y 5⟫ < 0 ∧ s1 < s0 ∧
      ∃ q0 : ℝ, 0 < q0 ∧ ⟪V 0, x 5 - x 3⟫ = H * q0 ∧ ⟪V 0, x 4 - x 3⟫ = s0 * q0 ∧ ⟪V 0, x 6 - x 3⟫ = q0 := by
  obtain ⟨e1, e2, es, s10, mb, v1, K⟩ := Lb
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have i1 : i < 1 := iJ.trans J1
  have ev := W.ev
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  -- the numbers of the face `015`
  obtain ⟨p0, hp0⟩ : ∃ y, y = ⟪U 0, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P0 : 0 < p0 := hp0 ▸ off' W.a0 5 3
  obtain ⟨t, ht⟩ : ∃ t, ⟪U 0, x 4 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  obtain ⟨g, hg⟩ : ∃ t, ⟪U 0, x 6 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  have lv : ∀ j : Fin 7, j ∈ ({0, 1, 5} : Finset (Fin 7)) → ⟪U 0, x j - x 3⟫ = p0 := fun j hj => by
    have := on W.a0 j 5 hj
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hp0] at this; linarith
  have A1 : J + c * t + k * g = 1 := by
    have e := (ev (U 0)).2.1
    rw [lv 0 (by decide), ← hp0, ht, hg] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have B1 : i - d * t + f * g = 1 := by
    have e := (ev (U 0)).2.2
    rw [lv 1 (by decide), ← hp0, ht, hg] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have N0 : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
  have eg : g * (c * f + d * k) = c * (1 - i) + d * (1 - J) := by linear_combination d * A1 + c * B1
  have et : t * (c * f + d * k) = (1 - J) * f - (1 - i) * k := by linear_combination f * A1 - k * B1
  have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1))
  have g0 : 0 < g := pos_of_mul_pos_left (b := c * f + d * k) (eg ▸ D0) N0.le
  have ts : t = s1 * g := by
    refine mul_right_cancel₀ N0.ne' ?_
    linear_combination et - es - s1 * eg
  -- the faces `016`, `126`
  obtain ⟨q0, hq0⟩ : ∃ y, y = ⟪V 0, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q0 : 0 < q0 := hq0 ▸ off' W.b0 6 3
  obtain ⟨H', hH⟩ : ∃ t, ⟪V 0, x 5 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  obtain ⟨s', hs'⟩ : ∃ t, ⟪V 0, x 4 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  have lw : ∀ j : Fin 7, j ∈ ({0, 1, 6} : Finset (Fin 7)) → ⟪V 0, x j - x 3⟫ = q0 := fun j hj => by
    have := on W.b0 j 6 hj
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq0] at this; linarith
  have A2 : J * H' + c * s' + k = 1 := by
    have e := (ev (V 0)).2.1
    rw [lw 0 (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have B2 : i * H' - d * s' + f = 1 := by
    have e := (ev (V 0)).2.2
    rw [lw 1 (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have J0 : 0 < J := i0.trans iJ
  have es0 : s' = s0 := by
    have h : (s' - s0) * (J * d + c * i) = 0 := by linear_combination i * A2 - i * e1 - J * B2 + J * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (add_pos (mul_pos J0 d0) (mul_pos c0 i0)).ne')
  obtain ⟨q1, hq1⟩ : ∃ y, y = ⟪V 1, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q1 : 0 < q1 := hq1 ▸ off' W.b1 6 3
  obtain ⟨N, hN⟩ : ∃ t, ⟪V 1, x 5 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  obtain ⟨v, hv⟩ : ∃ t, ⟪V 1, x 4 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  have lz : ∀ j : Fin 7, j ∈ ({1, 2, 6} : Finset (Fin 7)) → ⟪V 1, x j - x 3⟫ = q1 := fun j hj => by
    have := on W.b1 j 6 hj
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq1] at this; linarith
  have C3 : N = a + b * v - m := by
    have e := (ev (V 1)).1
    rw [lz 2 (by decide), ← hq1, hv, hN] at e
    exact mul_right_cancel₀ Q1.ne' (by linear_combination e)
  have B3 : i * N - d * v + f = 1 := by
    have e := (ev (V 1)).2.2
    rw [lz 1 (by decide), ← hq1, hv, hN] at e
    exact mul_right_cancel₀ Q1.ne' (by linear_combination -e)
  have vs : v < s1 := by
    have e : (i * b - d) * v = 1 - f - i * (a - m) := by rw [C3] at B3; linear_combination B3
    exact lt_of_mul_lt_mul_left (e ▸ v1) (sub_pos.2 di).le
  -- the numbering of `HeightsInTheViewsInAFacePlane`
  obtain ⟨y, hy⟩ : ∃ y : Fin 7 → ℝ³, y = x ∘ ![2, 3, 4, 0, 1, 6, 5] := ⟨_, rfl⟩
  have img : univ.image y = univ.image x := by
    have h : univ.image (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) = univ := by decide
    rw [hy, ← Finset.image_image, h]
  have perm : ∀ {t t' : Finset (Fin 7)} {n}, IsOuterNormal x t n → t'.image (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) = t → IsOuterNormal y t' n := by
    intro t t' n h e j hj l
    have inj : Function.Injective (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) := by decide
    have mem : ∀ l, (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) l ∈ t ↔ l ∈ t' := fun l => by rw [← e]; exact inj.mem_finset_image
    have := h _ ((mem j).2 hj) ((![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) l)
    simp only [mem] at this
    rw [hy]; exact this
  have y0 : y 0 = x 2 := by rw [hy]; rfl
  have y1 : y 1 = x 3 := by rw [hy]; rfl
  have y2 : y 2 = x 4 := by rw [hy]; rfl
  have y3 : y 3 = x 0 := by rw [hy]; rfl
  have y4 : y 4 = x 1 := by rw [hy]; rfl
  have y5 : y 5 = x 6 := by rw [hy]; rfl
  have y6 : y 6 = x 5 := by rw [hy]; rfl
  have c0' : IsOuterNormal y {0, 1, 5} (V 2) := perm W.b2 (by decide)
  have c1 : IsOuterNormal y {1, 2, 5} (V 3) := perm W.b3 (by decide)
  have c2 : IsOuterNormal y {2, 3, 5} (V 4) := perm W.b4 (by decide)
  have c3 : IsOuterNormal y {3, 4, 5} (V 0) := perm W.b0 (by decide)
  have c4 : IsOuterNormal y {0, 4, 5} (V 1) := perm W.b1 (by decide)
  have d0' : IsOuterNormal y {0, 1, 6} (U 2) := perm W.a2 (by decide)
  have d1 : IsOuterNormal y {1, 2, 6} (U 3) := perm W.a3 (by decide)
  have d2 : IsOuterNormal y {2, 3, 6} (U 4) := perm W.a4 (by decide)
  have d3 : IsOuterNormal y {3, 4, 6} (U 0) := perm W.a0 (by decide)
  have d4 : IsOuterNormal y {0, 4, 6} (U 1) := perm W.a1 (by decide)
  have h3 : 0 < det3 (y 2 - y 1) (y 5 - y 1) (y 6 - y 1) * det3 (y 3 - y 1) (y 5 - y 1) (y 6 - y 1) := by
    have e : det3 (x 0 - x 3) (x 6 - x 3) (x 5 - x 3) = c * det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) := by
      rw [W.hA]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e' : det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by simp only [det3]; ring
    rw [y1, y2, y3, y5, y6, e, e']
    have := mul_pos c0 (mul_self_pos.2 Δ)
    linarith
  have h4 : det3 (y 2 - y 1) (y 5 - y 1) (y 6 - y 1) * det3 (y 4 - y 1) (y 5 - y 1) (y 6 - y 1) < 0 := by
    have e : det3 (x 1 - x 3) (x 6 - x 3) (x 5 - x 3) = -d * det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) := by
      rw [W.hB]; simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e' : det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by simp only [det3]; ring
    rw [y1, y2, y4, y5, y6, e, e']
    have := mul_pos d0 (mul_self_pos.2 Δ)
    linarith
  have vw : ∀ (n : ℝ³) (r : ℝ), ⟪n, r • (y 5 - y 1) - (y 2 - y 1)⟫ = r * ⟪n, x 6 - x 3⟫ - ⟪n, x 4 - x 3⟫ := fun n r => by
    rw [y1, y2, y5, inner_sub_right, real_inner_smul_right]
  have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  have V3e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
  have s10' : s1 < s0 := by
    have g1 : g < 1 := by
      have h1 : ⟪U 0, x 6 - x 5⟫ < 0 := off W.a0 6 5
      rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), hg, ← hp0] at h1
      exact lt_of_mul_lt_mul_right (a := p0) (by linarith) P0.le
    have e : (i * c + J * d) * (s0 - s1) * g = (J - i) * (1 - g) := by
      linear_combination (-J * g) * e2 + (i * g) * e1 + J * B1 - i * A1 + (i * c + J * d) * ts
    have h1 : 0 < (i * c + J * d) * (s0 - s1) * g := e ▸ mul_pos (sub_pos.2 iJ) (sub_pos.2 g1)
    have h2 := pos_of_mul_pos_left h1 g0.le
    exact sub_pos.1 (pos_of_mul_pos_right h2 (add_pos (mul_pos i0 c0) (mul_pos J0 d0)).le)
  have hu3 : ⟪V 0, s1 • (y 5 - y 1) - (y 2 - y 1)⟫ < 0 := by
    rw [vw, ← hq0, hs', es0, ← sub_mul]
    exact mul_neg_of_neg_of_pos (sub_neg.2 s10') Q0
  have hv3 : ⟪U 0, s1 • (y 5 - y 1) - (y 2 - y 1)⟫ = 0 := by rw [vw, hg, ht, ts]; ring
  have hu4 : 0 < ⟪V 1, s1 • (y 5 - y 1) - (y 2 - y 1)⟫ := by
    rw [vw, ← hq1, hv, ← sub_mul]
    exact mul_pos (sub_pos.2 vs) Q1
  have hv0 : 0 < ⟪U 2, s1 • (y 5 - y 1) - (y 2 - y 1)⟫ := by
    have U2g : ⟪U 2, x 6 - x 3⟫ < 0 := off W.a2 6 3
    have U2m : b * ⟪U 2, x 4 - x 3⟫ = m * ⟪U 2, x 6 - x 3⟫ := by
      have e := (ev (U 2)).1
      have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
      have U2C : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
      rw [U2p, U2C] at e; linarith
    rw [vw]
    have h1 := mul_pos_of_neg_of_neg (sub_neg.2 mb) U2g
    have e : b * (s1 * ⟪U 2, x 6 - x 3⟫ - ⟪U 2, x 4 - x 3⟫) = (b * s1 - m) * ⟪U 2, x 6 - x 3⟫ := by linear_combination -U2m
    exact pos_of_mul_pos_right (e ▸ h1) b0.le
  have v3n : ⟪U 0, y 1 - y 5⟫ < 0 := by
    rw [y1, y5, ← neg_sub, inner_neg_right, hg]
    exact neg_neg_of_pos (mul_pos g0 P0)
  have v4n : ⟪U 1, y 1 - y 5⟫ < 0 := by
    obtain ⟨p1, hp1⟩ : ∃ y, y = ⟪U 1, x 5 - x 3⟫ := ⟨_, rfl⟩
    have P1 : 0 < p1 := hp1 ▸ off' W.a1 5 3
    obtain ⟨s2, hs2⟩ : ∃ t, ⟪U 1, x 4 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
    obtain ⟨g1, hg1⟩ : ∃ t, ⟪U 1, x 6 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
    have l1 : ∀ j : Fin 7, j ∈ ({1, 2, 5} : Finset (Fin 7)) → ⟪U 1, x j - x 3⟫ = p1 := fun j hj => by
      have := on W.a1 j 5 hj
      rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hp1] at this; linarith
    have C4 : a = 1 - b * s2 + m * g1 := by
      have e := (ev (U 1)).1
      rw [l1 2 (by decide), ← hp1, hs2, hg1] at e
      exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
    have B4 : i - d * s2 + f * g1 = 1 := by
      have e := (ev (U 1)).2.2
      rw [l1 1 (by decide), ← hp1, hs2, hg1] at e
      exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
    have eK : b * (1 - i) - d * (a - 1) = (b * f - d * m) * g1 := by linear_combination -d * C4 - b * B4
    have g10 : 0 < g1 := pos_of_mul_pos_right (eK ▸ K) L0.le
    rw [y1, y5, ← neg_sub, inner_neg_right, hg1]
    exact neg_neg_of_pos (mul_pos g10 P1)
  obtain ⟨α, E⟩ := HeightsInAFacePlane.early_of (x := y) (U := ![V 2, V 3, V 4, V 0, V 1]) (V := ![U 2, U 3, U 4, U 0, U 1]) (r := s1) c0' c1 c2 c3 c4 d0' d1 d2 d3 d4 h3 h4 s10
    (by rw [← HeightsInAFacePlane.view_eq]; exact hv3) (by rw [← HeightsInAFacePlane.view_eq]; exact hu3) (by rw [← HeightsInAFacePlane.view_eq]; exact hu4) (by rw [← HeightsInAFacePlane.view_eq]; exact hv0) v3n
  obtain ⟨σ, B⟩ : ∃ s, Bip y s 5 6 ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1] := bip_of c0' c1 c2 c3 c4 d0' d1 d2 d3 d4
  have hLy : ¬ IsLocallyRupert (univ.image y) := img.symm ▸ hL
  have HH : H' = H := by
    have h : J * (H' - H) = 0 := by rw [es0] at A2; linear_combination A2 - e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left J0.ne')
  exact ⟨y, α, σ, hy, E, B, hLy, v4n, s10', q0, Q0, HH ▸ hH, es0 ▸ hs', hq0.symm⟩

/-- **The heights.** `X`, `Z`, `S` are the coordinates of `5`, `2`, `4` along the edge `36`. -/
theorem heights (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) (hL : ¬ IsLocallyRupert (univ.image x)) {X Z S : ℝ}
    (hX : ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫) (hZ : ⟪x 2 - x 3, x 6 - x 3⟫ = Z * ⟪x 6 - x 3, x 6 - x 3⟫) (hS : ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫) :
    0 ≤ X ∧ (a - 1) * X ≤ m - b * S ∧ X ≤ Z ∧ 0 < Z ∧ s1 ≤ S ∧ S ≤ s0 ∧ ⟪x 4 - x 3, x 5 - x 3⟫ ≤ S * ⟪x 5 - x 3, x 6 - x 3⟫ := by
  obtain ⟨y, α, σ, hy, E, B, hLy, v4n, -, q0, Q0, -, hs', hq0⟩ := setup W Lb hL
  have a0 := W.pos.1
  have Δ := W.pos.2.2.2.2.2.2.2
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  have y0 : y 0 = x 2 := by rw [hy]; rfl
  have y1 : y 1 = x 3 := by rw [hy]; rfl
  have y2 : y 2 = x 4 := by rw [hy]; rfl
  have y5 : y 5 = x 6 := by rw [hy]; rfl
  have y6 : y 6 = x 5 := by rw [hy]; rfl
  have vS : TwoWalls.view y (1 - S) = S • (x 6 - x 3) - (x 4 - x 3) := by
    rw [← HeightsInAFacePlane.view_eq, y1, y2, y5]
  have ht' : ⟪TwoWalls.view y (1 - S), y 1 - y 5⟫ = 0 := by
    rw [vS, y1, y5, ← neg_sub (x 6), inner_neg_right, inner_sub_left, real_inner_smul_left, hS, sub_self, neg_zero]
  obtain ⟨-, F⟩ := E.foot B hLy ht'
  have v0t := HeightsInAFacePlane.visible E B hLy v4n ht'
  obtain ⟨at', h6⟩ := F v0t
  obtain ⟨z0, zx⟩ := HeightsInAFacePlane.heights B hLy E.v3n v4n (HeightsInAFacePlane.acute B ht' (lt_of_le_of_lt (E.foot B hLy ht').1 E.hb))
  have x0 := HeightsInAFacePlane.nonneg_6 E B hLy ht' h6
  rw [y0, y1, y5] at z0
  rw [y0, y5, y1, y6] at zx
  rw [y6, y1, y5] at x0
  rw [y6, y5, vS] at h6
  have s1S : s1 ≤ S := by linarith [E.before B hLy ht']
  have Ss : S ≤ s0 := by
    have h : ⟪V 0, TwoWalls.view y α⟫ = 0 := E.u3a
    have hα : TwoWalls.view y α = (1 - α) • (x 6 - x 3) - (x 4 - x 3) := by
      rw [← y1, ← y2, ← y5, HeightsInAFacePlane.view_eq, sub_sub_cancel]
    rw [hα, inner_sub_right, real_inner_smul_right, hq0, hs', ← sub_mul] at h
    have := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right Q0.ne')
    linarith
  have zx' : X ≤ Z := by
    have e : x 2 - x 5 = (x 2 - x 3) - (x 5 - x 3) := by abel
    rw [e, inner_sub_left, hZ, hX] at zx
    exact le_of_mul_le_mul_right (by linarith) G0
  have aZ : a * Z = X + m - b * S := by
    have h := (W.ev (x 6 - x 3)).1
    rw [real_inner_comm, hX, real_inner_comm (x 2 - x 3), hZ, real_inner_comm (x 4 - x 3), hS] at h
    exact mul_right_cancel₀ G0.ne' (by linear_combination -h)
  have X0 : 0 ≤ X := by
    rw [hX] at x0
    exact nonneg_of_mul_nonneg_left x0 G0
  refine ⟨X0, by linarith [mul_le_mul_of_nonneg_left zx' a0.le], zx', ?_, s1S, Ss, ?_⟩
  · rw [hZ] at z0
    exact pos_of_mul_pos_left z0 G0.le
  · have e : x 5 - x 6 = (x 5 - x 3) - (x 6 - x 3) := by abel
    have h0 : ⟪S • (x 6 - x 3) - (x 4 - x 3), x 6 - x 3⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, hS, sub_self]
    rw [e, inner_sub_right, h0, sub_zero, inner_sub_left, real_inner_smul_left, real_inner_comm (x 5 - x 3) (x 6 - x 3)] at h6
    linarith

/-- **The two rows at `2`.** In the letters of the brief `C = x 2 - x 3`: then `C·C ≤ C·g` and `C·C ≤ C·p`. -/
theorem lower_than (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) (hL : ¬ IsLocallyRupert (univ.image x))
    (Im : 1 - c - k + J * m < J * b) (Uc : 0 < k * (b - 1) + m * (J + c - 1)) (fr : b * (J + c + k - 1) < c * (a - 1 + b - m)) (S38 : b * s0 ≤ H + m) :
    0 ≤ ⟪x 2 - x 3, (x 6 - x 3) - (x 2 - x 3)⟫ ∧ 0 ≤ ⟪x 2 - x 3, (x 5 - x 3) - (x 2 - x 3)⟫ := by
  obtain ⟨y, α, σ, hy, E, B, hLy, v4n, -, q0, Q0, hH, hs', hq0⟩ := setup W Lb hL
  obtain ⟨a0, b0, m0, k0, i0, -, -, Δ⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have ev := W.ev
  have y0 : y 0 = x 2 := by rw [hy]; rfl
  have y1 : y 1 = x 3 := by rw [hy]; rfl
  have y2 : y 2 = x 4 := by rw [hy]; rfl
  have y5 : y 5 = x 6 := by rw [hy]; rfl
  have y6 : y 6 = x 5 := by rw [hy]; rfl
  have y3 : y 3 = x 0 := by rw [hy]; rfl
  have vC : ⟪V 0, x 2 - x 3⟫ * a = (H - b * s0 + m) * q0 := by
    have e := (ev (V 0)).1
    rw [hs', hH, hq0] at e
    linear_combination -e
  have V0C : 0 ≤ ⟪V 0, x 2 - x 3⟫ :=
    nonneg_of_mul_nonneg_left (vC ▸ mul_nonneg (by linarith : 0 ≤ H - b * s0 + m) Q0.le) a0
  have V4C : ⟪V 4, x 2 - x 3⟫ < 0 := by
    obtain ⟨q, hq⟩ : ∃ y, y = ⟪V 4, x 6 - x 3⟫ := ⟨_, rfl⟩
    have q0' : 0 < q := hq ▸ off' W.b4 6 3
    have eE : ⟪V 4, x 4 - x 3⟫ = q := by
      have := on W.b4 4 6
      rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
    have eA' : ⟪V 4, x 0 - x 3⟫ = q := by
      have := on W.b4 0 6
      rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
    have e1 := (ev (V 4)).1
    have e2 := (ev (V 4)).2.1
    rw [eE, ← hq] at e1
    rw [eA', eE, ← hq] at e2
    have key : J * a * ⟪V 4, x 2 - x 3⟫ = -((J * b - (1 - c - k + J * m)) * q) := by linear_combination -J * e1 - e2
    have h1 := mul_pos (sub_pos.2 Im) q0'
    exact neg_of_mul_neg_right (a := J * a) (by linarith) (mul_pos J0 a0).le
  have U4C : ⟪U 4, x 2 - x 3⟫ < 0 := by
    obtain ⟨q, hq⟩ : ∃ y, y = ⟪U 4, x 5 - x 3⟫ := ⟨_, rfl⟩
    have q0' : 0 < q := hq ▸ off' W.a4 5 3
    have eE : ⟪U 4, x 4 - x 3⟫ = q := by
      have := on W.a4 4 5
      rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
    have eA' : ⟪U 4, x 0 - x 3⟫ = q := by
      have := on W.a4 0 5
      rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq] at this; linarith
    have e1 := (ev (U 4)).1
    have e2 := (ev (U 4)).2.1
    rw [eE, ← hq] at e1
    rw [eA', eE, ← hq] at e2
    have key : k * a * ⟪U 4, x 2 - x 3⟫ = -((k * (b - 1) + m * (J + c - 1)) * q) := by linear_combination -k * e1 - m * e2
    have h1 := mul_pos Uc q0'
    exact neg_of_mul_neg_right (a := k * a) (by linarith) (mul_pos k0 a0).le
  have eC : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
    rw [eq_inv_smul_iff₀ a0.ne']
    conv_rhs => rw [W.hm]
    module
  have o : 0 < det3 (y 1 - y 0) (y 5 - y 0) (y 6 - y 0) * det3 (y 3 - y 0) (y 5 - y 0) (y 6 - y 0) := by
    have s : ∀ u v : ℝ³, u - v = (u - x 3) - (v - x 3) := fun u v => (sub_sub_sub_cancel_right _ _ _).symm
    have d1 : det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) = b / a * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
      have e : x 3 - x 2 = -(x 2 - x 3) := by abel
      rw [e, s (x 6) (x 2), s (x 5) (x 2), eC]
      simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    have d2 : det3 (x 0 - x 2) (x 6 - x 2) (x 5 - x 2) = (c * (a - 1 + b - m) - b * (J + c + k - 1)) / a * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
      rw [s (x 0) (x 2), s (x 6) (x 2), s (x 5) (x 2), W.hA, eC]
      simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    rw [y0, y1, y3, y5, y6, d1, d2]
    have h1 := mul_pos (div_pos b0 a0) (div_pos (sub_pos.2 fr) a0)
    have := mul_pos h1 (mul_self_pos.2 Δ)
    linarith
  have sd : FourWalls.side y 0 = x 2 - x 3 := by rw [FourWalls.side, zero_smul, add_zero, y0, y1]
  have C : FourWalls.Cell y ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1] (FourWalls.side y 0) := by
    rw [sd]
    exact .inl ⟨V4C, U4C, V0C, o⟩
  have R := E.row_side B v4n le_rfl C hLy
  rw [sd, y0, y5, y6] at R
  have s : ∀ u : ℝ³, u - x 2 = (u - x 3) - (x 2 - x 3) := fun u => (sub_sub_sub_cancel_right _ _ _).symm
  rwa [s (x 6), s (x 5)] at R

/-- The inequalities of `heights` and `lower_than` can hold together. -/
example : Numbers (7/4) (9/8) (3/4) (1/4) (1/8) (7/8) (3/8) (5/8) (1/2) (9/13) (5/13) (11/35) ∧ (1 - 5/8 - 1/2 + 3/8 * (3/4) : ℝ) < 3/8 * (9/8) ∧
    (0 : ℝ) < 1/2 * (9/8 - 1) + 3/4 * (3/8 + 5/8 - 1) ∧ (9/8 * (3/8 + 5/8 + 1/2 - 1) : ℝ) < 5/8 * (7/4 - 1 + 9/8 - 3/4) ∧ (9/8 * (5/13) : ℝ) ≤ 9/13 + 3/4 :=
  ⟨by constructor <;> norm_num, by norm_num⟩

end ApexEdgeHeights

end MinimalityExtra
